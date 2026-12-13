import AmeRecord.HsdMds

namespace AmeRecord

/-!
# Exact Rational (`ℚ`), Real Quadratic (`ℚ(√m)`), & Certified `LDL^T` SDP Refutation Engine (`AmeRecord.RationalSdp`)

Zero-dependency Lean 4.16.0 formalization (zero Mathlib, zero `sorry`, zero custom `axiom`,
zero `native_decide`) of:
1. `OrderedFieldSpec F`: abstract totally ordered field with derived monotonicity, sum positivity,
   and strict quadratic-form positivity lemmas.
2. `RawRat` / `RatQ`: fast GCD-normalized rational arithmetic (`Nat.gcd`) with a self-certifying
   equivalence guard, lifting cleanly to an exact `OrderedFieldSpec RatQ` (`ℚ`).
3. `RawQuad` / `QuadQ m`: exact arithmetic in `ℚ(√m)` with Dedekind's elementary proof that
   non-square `m` yields `m * b^2 ≠ a^2`, proving `OrderedFieldSpec (QuadQ m)` for every non-square `m`,
   plus a general order-homomorphism `evalQuad` into ANY ordered field containing `√m ≥ 0`.
4. `checkLdltBlock`: exact `Z = L * diag(D) * L^T` factorization checker with `L` unit lower-triangular
   and `D_i > 0`, formally proving BOTH `v^T Z v > 0` (`∀ v ≠ 0`) and `⟨Z, X⟩ ≥ 0` for all Gram PSD `X`.
5. `terwilliger_weak_duality_infeasible`, `farkas_nullspace_sdp_infeasible`,
   `conic_dual_infeasible`, and `rains_shadow_infeasible`: exact Type B nonexistence theorems
   deriving `False` with zero floating-point arithmetic.
-/

/-! ## 1. Abstract Totally Ordered Field & Sum/Quadratic-Form Positivity -/

structure OrderedFieldSpec (F : Type) extends FieldSpec F where
  nonneg : F → Prop
  nonneg_zero : nonneg zero
  nonneg_one : nonneg one
  nonneg_add : ∀ a b, nonneg a → nonneg b → nonneg (add a b)
  nonneg_mul : ∀ a b, nonneg a → nonneg b → nonneg (mul a b)
  nonneg_antisymm : ∀ a, nonneg a → nonneg (neg a) → a = zero
  nonneg_total : ∀ a, nonneg a ∨ nonneg (neg a)

namespace OrderedFieldSpec

variable {F : Type} (OF : OrderedFieldSpec F)

def le (a b : F) : Prop := OF.nonneg (OF.sub b a)
def lt (a b : F) : Prop := OF.le a b ∧ a ≠ b
def pos (a : F) : Prop := OF.lt OF.zero a

theorem sub_self (a : F) : OF.sub a a = OF.zero := OF.add_right_neg a

theorem add_right_comm (a b c : F) : OF.add (OF.add a b) c = OF.add (OF.add a c) b := by
  rw [OF.add_assoc, OF.add_comm b c, ← OF.add_assoc]

theorem mul_right_comm (a b c : F) : OF.mul (OF.mul a b) c = OF.mul (OF.mul a c) b := by
  rw [OF.mul_assoc, OF.mul_comm b c, ← OF.mul_assoc]

def ofNat : Nat → F
  | 0 => OF.zero
  | n + 1 => OF.add (ofNat n) OF.one

theorem ofNat_add (a b : Nat) : OF.ofNat (a + b) = OF.add (OF.ofNat a) (OF.ofNat b) := by
  induction b with
  | zero => simp only [Nat.add_zero, ofNat, OF.add_zero]
  | succ b' ih =>
    rw [Nat.add_succ]
    simp only [ofNat]
    rw [ih, OF.add_assoc]

theorem ofNat_mul (a b : Nat) : OF.ofNat (a * b) = OF.mul (OF.ofNat a) (OF.ofNat b) := by
  induction b with
  | zero => simp only [Nat.mul_zero, ofNat, OF.mul_zero]
  | succ b' ih =>
    rw [Nat.mul_succ, OF.ofNat_add]
    simp only [ofNat]
    rw [OF.left_distrib, OF.mul_one, ih]

theorem ofNat_nonneg (n : Nat) : OF.nonneg (OF.ofNat n) := by
  induction n with
  | zero => exact OF.nonneg_zero
  | succ n' ih => exact OF.nonneg_add _ _ ih OF.nonneg_one

theorem nonneg_iff_le_zero (a : F) : OF.nonneg a ↔ OF.le OF.zero a := by
  simp only [le, CommRingSpec.sub, OF.neg_zero, OF.add_zero]

theorem pos_iff (a : F) : OF.pos a ↔ OF.nonneg a ∧ a ≠ OF.zero := by
  simp only [pos, lt, le, CommRingSpec.sub, OF.neg_zero, OF.add_zero]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩

theorem ofNat_pos {n : Nat} (hn : n ≥ 1) : OF.pos (OF.ofNat n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [OF.pos_iff]
  refine ⟨OF.ofNat_nonneg (k + 1), ?_⟩
  intro h0
  have h1 : OF.nonneg (OF.neg OF.one) := by
    have hnn := OF.ofNat_nonneg k
    have hneg : OF.neg OF.one = OF.ofNat k := by
      have h := congrArg (OF.add (OF.neg OF.one)) h0
      simp only [ofNat] at h
      rw [OF.add_comm (OF.ofNat k) OF.one, ← OF.add_assoc, OF.add_left_neg, OF.zero_add,
          OF.add_zero] at h
      exact h.symm
    rw [hneg]; exact hnn
  exact OF.zero_ne_one (OF.nonneg_antisymm OF.one OF.nonneg_one h1).symm

theorem lt_iff_pos_sub (a b : F) : OF.lt a b ↔ OF.pos (OF.sub b a) := by
  rw [OF.pos_iff]
  constructor
  · intro ⟨hle, hne⟩
    refine ⟨hle, fun h0 => hne ?_⟩
    have h := congrArg (fun x => OF.add x a) h0
    dsimp only [CommRingSpec.sub] at h
    rw [OF.add_assoc, OF.add_left_neg, OF.add_zero, OF.zero_add] at h
    exact h.symm
  · intro ⟨hnn, hne⟩
    refine ⟨hnn, fun heq => hne ?_⟩
    subst heq; exact OF.add_right_neg a

theorem le_refl (a : F) : OF.le a a := by
  simp only [le, CommRingSpec.sub, OF.add_right_neg]
  exact OF.nonneg_zero

theorem le_trans {a b c : F} (hab : OF.le a b) (hbc : OF.le b c) : OF.le a c := by
  dsimp only [le, CommRingSpec.sub] at hab hbc ⊢
  have hsum := OF.nonneg_add _ _ hbc hab
  have heq : OF.add (OF.add c (OF.neg b)) (OF.add b (OF.neg a)) = OF.add c (OF.neg a) := by
    rw [OF.add_assoc c (OF.neg b) (OF.add b (OF.neg a)),
        ← OF.add_assoc (OF.neg b) b (OF.neg a),
        OF.add_left_neg, OF.zero_add]
  rw [heq] at hsum; exact hsum

theorem le_antisymm {a b : F} (hab : OF.le a b) (hba : OF.le b a) : a = b := by
  dsimp only [le, CommRingSpec.sub] at hab hba
  have hneg : OF.neg (OF.add b (OF.neg a)) = OF.add a (OF.neg b) := by
    rw [OF.neg_add, OF.neg_neg, OF.add_comm]
  rw [← hneg] at hba
  have h0 := OF.nonneg_antisymm _ hab hba
  have h1 := congrArg (fun x => OF.add x a) h0
  dsimp only at h1
  rw [OF.add_assoc, OF.add_left_neg, OF.add_zero, OF.zero_add] at h1
  exact h1.symm

theorem le_total (a b : F) : OF.le a b ∨ OF.le b a := by
  cases OF.nonneg_total (OF.sub b a) with
  | inl h => exact Or.inl h
  | inr h =>
    right
    dsimp only [le, CommRingSpec.sub] at h ⊢
    rw [OF.neg_add, OF.neg_neg, OF.add_comm] at h
    exact h

theorem lt_not_le {a b : F} (hlt : OF.lt a b) (hle : OF.le b a) : False :=
  hlt.2 (OF.le_antisymm hlt.1 hle)

theorem lt_trans {a b c : F} (hab : OF.lt a b) (hbc : OF.lt b c) : OF.lt a c :=
  ⟨OF.le_trans hab.1 hbc.1, fun hac => hab.2 (OF.le_antisymm hab.1 (hac ▸ hbc.1))⟩

theorem le_of_lt {a b : F} (hab : OF.lt a b) : OF.le a b := hab.1

theorem neg_nonneg_of_le_zero {a : F} (ha : OF.le a OF.zero) : OF.nonneg (OF.neg a) := by
  dsimp only [le, CommRingSpec.sub] at ha
  rwa [OF.zero_add] at ha

theorem neg_le_neg_of_le {a b : F} (hab : OF.le a b) : OF.le (OF.neg b) (OF.neg a) := by
  dsimp only [le, CommRingSpec.sub] at hab ⊢
  rwa [OF.neg_neg, OF.add_comm]

theorem neg_pos_of_lt_zero {a : F} (ha : OF.lt a OF.zero) : OF.pos (OF.neg a) := by
  rw [OF.lt_iff_pos_sub] at ha
  dsimp only [CommRingSpec.sub] at ha
  rwa [OF.zero_add] at ha

theorem lt_zero_of_neg_pos {a : F} (ha : OF.pos (OF.neg a)) : OF.lt a OF.zero := by
  rw [OF.lt_iff_pos_sub]
  dsimp only [CommRingSpec.sub]
  rwa [OF.zero_add]

theorem add_le_add {a b c d : F} (hab : OF.le a b) (hcd : OF.le c d) :
    OF.le (OF.add a c) (OF.add b d) := by
  dsimp only [le, CommRingSpec.sub] at hab hcd ⊢
  have hsum := OF.nonneg_add _ _ hab hcd
  have heq : OF.add (OF.add b (OF.neg a)) (OF.add d (OF.neg c)) =
             OF.add (OF.add b d) (OF.neg (OF.add a c)) := by
    rw [OF.neg_add, OF.add_assoc b (OF.neg a) (OF.add d (OF.neg c)),
        ← OF.add_assoc (OF.neg a) d (OF.neg c), OF.add_comm (OF.neg a) d,
        OF.add_assoc d (OF.neg a) (OF.neg c), ← OF.add_assoc b d _]
  rwa [heq] at hsum

theorem mul_le_mul_of_nonneg_right {a b c : F} (hab : OF.le a b) (hc : OF.nonneg c) :
    OF.le (OF.mul a c) (OF.mul b c) := by
  dsimp only [le, CommRingSpec.sub] at hab ⊢
  have hmul := OF.nonneg_mul _ _ hab hc
  rwa [OF.right_distrib, OF.neg_mul] at hmul

theorem mul_le_mul_of_nonneg_left {a b c : F} (hc : OF.nonneg c) (hab : OF.le a b) :
    OF.le (OF.mul c a) (OF.mul c b) := by
  rw [OF.mul_comm c a, OF.mul_comm c b]
  exact OF.mul_le_mul_of_nonneg_right hab hc

theorem mul_le_mul_of_nonneg {a b c d : F} (ha : OF.nonneg a) (hc : OF.nonneg c)
    (hab : OF.le a b) (hcd : OF.le c d) : OF.le (OF.mul a c) (OF.mul b d) := by
  have hb : OF.nonneg b := by
    rw [OF.nonneg_iff_le_zero] at ha ⊢; exact OF.le_trans ha hab
  exact OF.le_trans (OF.mul_le_mul_of_nonneg_right hab hc) (OF.mul_le_mul_of_nonneg_left hb hcd)

theorem sq_nonneg (a : F) : OF.nonneg (OF.mul a a) := by
  cases OF.nonneg_total a with
  | inl ha => exact OF.nonneg_mul a a ha ha
  | inr hna =>
    have hmul := OF.nonneg_mul _ _ hna hna
    rw [OF.neg_mul, OF.mul_neg, OF.neg_neg] at hmul
    exact hmul

theorem pos_mul_pos {a b : F} (ha : OF.pos a) (hb : OF.pos b) : OF.pos (OF.mul a b) := by
  rw [OF.pos_iff] at ha hb ⊢
  refine ⟨OF.nonneg_mul a b ha.1 hb.1, ?_⟩
  intro h0
  have h1 := congrArg (fun x => OF.mul x (OF.inv b)) h0
  dsimp only at h1
  rw [OF.mul_assoc, OF.mul_inv_cancel b hb.2, OF.mul_one, OF.zero_mul] at h1
  exact ha.2 h1

theorem add_pos_nonneg {a b : F} (ha : OF.pos a) (hb : OF.nonneg b) : OF.pos (OF.add a b) := by
  rw [OF.pos_iff] at ha ⊢
  refine ⟨OF.nonneg_add a b ha.1 hb, ?_⟩
  intro h0
  have hneg : OF.neg a = b := by
    have h := congrArg (OF.add (OF.neg a)) h0
    rw [← OF.add_assoc, OF.add_left_neg, OF.zero_add, OF.add_zero] at h
    exact h.symm
  rw [← hneg] at hb
  exact ha.2 (OF.nonneg_antisymm a ha.1 hb)

theorem pos_of_mul_pos_of_pos {a b : F} (hab : OF.pos (OF.mul a b)) (hb : OF.pos b) : OF.pos a := by
  rw [OF.pos_iff] at hab hb ⊢
  cases OF.nonneg_total a with
  | inl ha =>
    refine ⟨ha, fun ha0 => hab.2 (by rw [ha0, OF.zero_mul])⟩
  | inr hna =>
    exfalso
    have hnb : OF.nonneg (OF.mul (OF.neg a) b) := OF.nonneg_mul _ _ hna hb.1
    rw [OF.neg_mul] at hnb
    exact hab.2 (OF.nonneg_antisymm _ hab.1 hnb)

theorem le_of_mul_le_mul_right {a b c : F} (h : OF.le (OF.mul a c) (OF.mul b c)) (hc : OF.pos c) :
    OF.le a b := by
  dsimp only [le, CommRingSpec.sub] at h ⊢
  have hc' : OF.pos (OF.inv c) := by
    apply OF.pos_of_mul_pos_of_pos (b := c)
    · rw [OF.mul_comm, OF.mul_inv_cancel c (OF.pos_iff c |>.mp hc).2, OF.pos_iff]
      exact ⟨OF.nonneg_one, OF.zero_ne_one.symm⟩
    · exact hc
  rw [← OF.neg_mul, ← OF.right_distrib] at h
  have hmul := OF.nonneg_mul _ _ h (OF.pos_iff _ |>.mp hc').1
  rw [OF.mul_assoc, OF.mul_inv_cancel c (OF.pos_iff c |>.mp hc).2, OF.mul_one] at hmul
  exact hmul

theorem sq_le_sq_of_nonneg {a b : F} (ha : OF.nonneg a) (hab : OF.le a b) :
    OF.le (OF.mul a a) (OF.mul b b) :=
  OF.mul_le_mul_of_nonneg ha ha hab hab

theorem le_of_sq_le_sq_of_nonneg {a b : F} (ha : OF.nonneg a) (hb : OF.nonneg b)
    (hsq : OF.le (OF.mul a a) (OF.mul b b)) : OF.le a b := by
  cases OF.le_total a b with
  | inl h => exact h
  | inr hba =>
    have hdiff : OF.nonneg (OF.mul (OF.sub b a) (OF.add b a)) := by
      have heq : OF.mul (OF.sub b a) (OF.add b a) = OF.sub (OF.mul b b) (OF.mul a a) := by
        dsimp only [CommRingSpec.sub]
        rw [OF.right_distrib, OF.left_distrib, OF.neg_mul a (OF.add b a), OF.left_distrib,
            OF.neg_add, OF.mul_comm a b, OF.add_assoc,
            ← OF.add_assoc (OF.mul b a) (OF.neg (OF.mul b a)) _,
            OF.add_right_neg, OF.zero_add]
      rw [heq]; exact hsq
    have hsum_nn : OF.nonneg (OF.add a b) := OF.nonneg_add a b ha hb
    by_cases hsum0 : OF.add a b = OF.zero
    · have hb0 : b = OF.zero := by
        have hnb : OF.neg b = a := by
          have h := congrArg (fun x => OF.add x (OF.neg b)) hsum0
          dsimp only at h
          rw [OF.add_assoc, OF.add_right_neg, OF.add_zero, OF.zero_add] at h
          exact h.symm
        exact OF.nonneg_antisymm b hb (hnb ▸ ha)
      have ha0 : a = OF.zero := by
        rw [hb0, OF.add_zero] at hsum0; exact hsum0
      rw [ha0, hb0]; exact OF.le_refl OF.zero
    · have hsum_nz : OF.add b a ≠ OF.zero := by rw [OF.add_comm]; exact hsum0
      have hba_eq : OF.sub a b = OF.neg (OF.sub b a) := by
        dsimp only [CommRingSpec.sub]; rw [OF.neg_add, OF.neg_neg, OF.add_comm]
      have hprod_le : OF.nonneg (OF.neg (OF.mul (OF.sub b a) (OF.add b a))) := by
        rw [← OF.neg_mul, ← hba_eq]
        exact OF.nonneg_mul _ _ hba (by rw [OF.add_comm]; exact hsum_nn)
      have heq0 := OF.nonneg_antisymm _ hdiff hprod_le
      have hsub0 : OF.sub b a = OF.zero := by
        have hinv := OF.mul_inv_cancel (OF.add b a) hsum_nz
        have h1 := congrArg (fun x => OF.mul x (OF.inv (OF.add b a))) heq0
        dsimp only at h1
        rw [OF.mul_assoc, hinv, OF.mul_one, OF.zero_mul] at h1
        exact h1
      have hle_ab : OF.le a b := by rw [le, hsub0]; exact OF.nonneg_zero
      have heq_ab : a = b := OF.le_antisymm hle_ab hba
      rw [heq_ab]; exact OF.le_refl b

theorem lt_of_sq_lt_sq_of_nonneg {a b : F} (ha : OF.nonneg a) (hb : OF.nonneg b)
    (hsq : OF.lt (OF.mul a a) (OF.mul b b)) : OF.lt a b := by
  refine ⟨OF.le_of_sq_le_sq_of_nonneg ha hb hsq.1, ?_⟩
  intro heq; subst heq; exact hsq.2 rfl

theorem finSum_nonneg (n : Nat) (f : Fin n → F) (hf : ∀ i : Fin n, OF.nonneg (f i)) :
    OF.nonneg (OF.finSum n f) := by
  induction n with
  | zero => exact OF.nonneg_zero
  | succ n' ih =>
    simp only [CommRingSpec.finSum]
    exact OF.nonneg_add _ _ (ih _ (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (hf ⟨n', Nat.lt_succ_self n'⟩)

theorem finSum_pos_of_mem {n : Nat} (f : Fin n → F) (hf : ∀ i : Fin n, OF.nonneg (f i))
    (i0 : Fin n) (hpos : OF.pos (f i0)) :
    OF.pos (OF.finSum n f) := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n' ih =>
    simp only [CommRingSpec.finSum]
    by_cases htop : i0.val = n'
    · have heq : i0 = ⟨n', Nat.lt_succ_self n'⟩ := Fin.ext htop
      rw [← heq, OF.add_comm]
      exact OF.add_pos_nonneg hpos (OF.finSum_nonneg n' _ (fun i => hf _))
    · have hlt : i0.val < n' := by have := i0.isLt; omega
      have hih := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _) ⟨i0.val, hlt⟩
        (by
          have heq : (⟨i0.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n' + 1)) = i0 := Fin.ext rfl
          change OF.pos (f ⟨i0.val, Nat.lt_succ_of_lt hlt⟩)
          rw [heq]; exact hpos)
      exact OF.add_pos_nonneg hih (hf ⟨n', Nat.lt_succ_self n'⟩)

theorem finSum_le_finSum (n : Nat) (f g : Fin n → F) (hfg : ∀ i : Fin n, OF.le (f i) (g i)) :
    OF.le (OF.finSum n f) (OF.finSum n g) := by
  induction n with
  | zero => exact OF.le_refl OF.zero
  | succ n' ih =>
    simp only [CommRingSpec.finSum]
    exact OF.add_le_add (ih _ _ (fun i => hfg _)) (hfg ⟨n', Nat.lt_succ_self n'⟩)

theorem lt_zero_contr_nonneg {a : F} (hlt : OF.lt a OF.zero) (hnn : OF.nonneg a) : False := by
  rw [OF.nonneg_iff_le_zero] at hnn
  exact OF.lt_not_le hlt hnn

end OrderedFieldSpec

/-! ## 2. Fast GCD-Normalized Exact Rational Arithmetic (`RawRat` & `RatQ`) -/

structure RawRat where
  num : Int
  denPred : Nat
  deriving Repr, DecidableEq

namespace RawRat

def denNat (q : RawRat) : Nat := q.denPred + 1
def denInt (q : RawRat) : Int := (q.denPred : Int) + 1

theorem denInt_pos (q : RawRat) : 0 < q.denInt := by
  dsimp only [denInt]; omega

theorem denInt_ne_zero (q : RawRat) : q.denInt ≠ 0 :=
  Int.ne_of_gt (denInt_pos q)

def zero : RawRat := ⟨0, 0⟩
def one : RawRat := ⟨1, 0⟩

def eqv (a b : RawRat) : Prop := a.num * b.denInt = b.num * a.denInt

theorem eqv_refl (a : RawRat) : eqv a a := rfl
theorem eqv_symm {a b : RawRat} (h : eqv a b) : eqv b a := h.symm
theorem eqv_trans {a b c : RawRat} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  dsimp only [eqv] at hab hbc ⊢
  apply Int.eq_of_mul_eq_mul_right b.denInt_ne_zero
  calc (a.num * c.denInt) * b.denInt
    _ = (a.num * b.denInt) * c.denInt := by rw [Int.mul_assoc, Int.mul_comm c.denInt b.denInt, ← Int.mul_assoc]
    _ = (b.num * a.denInt) * c.denInt := by rw [hab]
    _ = (b.num * c.denInt) * a.denInt := by rw [Int.mul_assoc, Int.mul_comm a.denInt c.denInt, ← Int.mul_assoc]
    _ = (c.num * b.denInt) * a.denInt := by rw [hbc]
    _ = (c.num * a.denInt) * b.denInt := by rw [Int.mul_assoc, Int.mul_comm b.denInt a.denInt, ← Int.mul_assoc]

theorem eqv_equiv : Equivalence eqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

def eqBool (a b : RawRat) : Bool :=
  a.num * b.denInt == b.num * a.denInt

theorem eqBool_sound {a b : RawRat} (h : eqBool a b = true) : eqv a b :=
  beq_iff_eq.mp h

def nonnegBool (a : RawRat) : Bool := decide (0 ≤ a.num)
def posBool (a : RawRat) : Bool := decide (0 < a.num)

def norm (q : RawRat) : RawRat :=
  if q.num == 0 then zero
  else
    let d := q.denPred + 1
    let g := Nat.gcd q.num.natAbs d
    if g ≤ 1 then q
    else
      let d' := d / g
      if d' ≥ 1 then
        let q' : RawRat := ⟨q.num / Int.ofNat g, d' - 1⟩
        if eqBool q' q then q' else q
      else q

theorem norm_eqv (q : RawRat) : eqv (norm q) q := by
  unfold norm
  by_cases hz : q.num = 0
  · rw [if_pos (beq_iff_eq.mpr hz)]
    simp only [eqv, zero, hz, Int.zero_mul, Int.mul_zero]
  · rw [if_neg (by rw [beq_false_of_ne hz]; exact fun h => Bool.noConfusion h)]
    by_cases hg : Nat.gcd q.num.natAbs (q.denPred + 1) ≤ 1
    · rw [if_pos hg]; exact eqv_refl q
    · rw [if_neg hg]
      by_cases hd' : (q.denPred + 1) / Nat.gcd q.num.natAbs (q.denPred + 1) ≥ 1
      · rw [if_pos hd']
        by_cases hok : eqBool ⟨q.num / Int.ofNat (Nat.gcd q.num.natAbs (q.denPred + 1)),
            (q.denPred + 1) / Nat.gcd q.num.natAbs (q.denPred + 1) - 1⟩ q = true
        · rw [if_pos hok]; exact eqBool_sound hok
        · have hokf : eqBool ⟨q.num / Int.ofNat (Nat.gcd q.num.natAbs (q.denPred + 1)),
              (q.denPred + 1) / Nat.gcd q.num.natAbs (q.denPred + 1) - 1⟩ q = false :=
            Bool.eq_false_iff.mpr hok
          rw [if_neg (by rw [hokf]; exact fun h => Bool.noConfusion h)]
          exact eqv_refl q
      · rw [if_neg hd']; exact eqv_refl q

def ofInt (n : Int) : RawRat := ⟨n, 0⟩
def neg (a : RawRat) : RawRat := ⟨-a.num, a.denPred⟩

def add (a b : RawRat) : RawRat :=
  let num := a.num * b.denInt + b.num * a.denInt
  let den := a.denNat * b.denNat
  (RawRat.mk num (den - 1)).norm

def sub (a b : RawRat) : RawRat := add a (neg b)

def mul (a b : RawRat) : RawRat :=
  let num := a.num * b.num
  let den := a.denNat * b.denNat
  (RawRat.mk num (den - 1)).norm

def inv (a : RawRat) : RawRat :=
  if a.num == 0 then zero
  else if 0 < a.num then ⟨a.denInt, a.num.natAbs - 1⟩
  else ⟨-a.denInt, a.num.natAbs - 1⟩

private theorem prod_denInt (n : Int) (a b : RawRat) :
    (RawRat.mk n (a.denNat * b.denNat - 1)).denInt = a.denInt * b.denInt := by
  dsimp only [denInt, denNat]
  have h1 : 1 ≤ (a.denPred + 1) * (b.denPred + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hcast : (((a.denPred + 1) * (b.denPred + 1) - 1 : Nat) : Int) + 1 =
               (((a.denPred + 1) * (b.denPred + 1) - 1 + 1 : Nat) : Int) := rfl
  have hmul : (((a.denPred + 1) * (b.denPred + 1) : Nat) : Int) =
              ((a.denPred + 1 : Nat) : Int) * ((b.denPred + 1 : Nat) : Int) :=
    Int.natCast_mul _ _
  have hc1 : ((a.denPred + 1 : Nat) : Int) = (a.denPred : Int) + 1 := rfl
  have hc2 : ((b.denPred + 1 : Nat) : Int) = (b.denPred : Int) + 1 := rfl
  change (((a.denPred + 1) * (b.denPred + 1) - 1 : Nat) : Int) + 1 =
         ((a.denPred : Int) + 1) * ((b.denPred : Int) + 1)
  rw [hcast, Nat.sub_add_cancel h1, hmul, hc1, hc2]

private theorem imul_ac (x y z : Int) : x * y * z = x * z * y := by
  rw [Int.mul_assoc, Int.mul_comm y z, ← Int.mul_assoc]

private theorem imul4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

theorem add_eqv_raw (a b : RawRat) :
    eqv (add a b) ⟨a.num * b.denInt + b.num * a.denInt, a.denNat * b.denNat - 1⟩ :=
  norm_eqv _

theorem mul_eqv_raw (a b : RawRat) :
    eqv (mul a b) ⟨a.num * b.num, a.denNat * b.denNat - 1⟩ :=
  norm_eqv _

theorem add_resp {a a' b b' : RawRat} (ha : eqv a a') (hb : eqv b b') :
    eqv (add a b) (add a' b') := by
  apply eqv_trans (add_eqv_raw a b)
  apply flip eqv_trans (eqv_symm (add_eqv_raw a' b'))
  dsimp only [eqv] at ha hb ⊢
  rw [prod_denInt, prod_denInt, Int.add_mul, Int.add_mul]
  congr 1
  · calc (a.num * b.denInt) * (a'.denInt * b'.denInt)
      _ = (a.num * a'.denInt) * (b.denInt * b'.denInt) := imul4 _ _ _ _
      _ = (a'.num * a.denInt) * (b.denInt * b'.denInt) := by rw [ha]
      _ = (a'.num * a.denInt) * (b'.denInt * b.denInt) := by rw [Int.mul_comm b.denInt b'.denInt]
      _ = (a'.num * b'.denInt) * (a.denInt * b.denInt) := imul4 _ _ _ _
  · calc (b.num * a.denInt) * (a'.denInt * b'.denInt)
      _ = (b.num * b'.denInt) * (a.denInt * a'.denInt) := by
        rw [Int.mul_comm a'.denInt b'.denInt]; exact imul4 b.num a.denInt b'.denInt a'.denInt
      _ = (b'.num * b.denInt) * (a.denInt * a'.denInt) := by rw [hb]
      _ = (b'.num * a'.denInt) * (a.denInt * b.denInt) := by
        rw [Int.mul_comm a.denInt a'.denInt, imul4 b'.num b.denInt a'.denInt a.denInt,
            Int.mul_comm b.denInt a.denInt]

theorem neg_resp {a a' : RawRat} (ha : eqv a a') : eqv (neg a) (neg a') := by
  dsimp only [eqv, neg] at ha ⊢
  have hd1 : ({ num := -a'.num, denPred := a'.denPred } : RawRat).denInt = a'.denInt := rfl
  have hd2 : ({ num := -a.num, denPred := a.denPred } : RawRat).denInt = a.denInt := rfl
  rw [hd1, hd2, Int.neg_mul, Int.neg_mul]
  exact congrArg (-·) ha

theorem mul_resp {a a' b b' : RawRat} (ha : eqv a a') (hb : eqv b b') :
    eqv (mul a b) (mul a' b') := by
  apply eqv_trans (mul_eqv_raw a b)
  apply flip eqv_trans (eqv_symm (mul_eqv_raw a' b'))
  dsimp only [eqv] at ha hb ⊢
  rw [prod_denInt, prod_denInt]
  calc (a.num * b.num) * (a'.denInt * b'.denInt)
    _ = (a.num * a'.denInt) * (b.num * b'.denInt) := imul4 _ _ _ _
    _ = (a'.num * a.denInt) * (b'.num * b.denInt) := by rw [ha, hb]
    _ = (a'.num * b'.num) * (a.denInt * b.denInt) := imul4 _ _ _ _

theorem inv_eqv_mul_one {a : RawRat} (hne : ¬ eqv a zero) : eqv (mul a (inv a)) one := by
  have hnz : a.num ≠ 0 := by
    intro h0; apply hne
    dsimp only [eqv, zero]; rw [h0, Int.zero_mul, Int.zero_mul]
  have hna : 1 ≤ a.num.natAbs := Int.natAbs_pos.mpr hnz
  apply eqv_trans (mul_eqv_raw a (inv a))
  dsimp only [eqv, inv, one]
  rw [prod_denInt]
  rw [if_neg (by rw [beq_false_of_ne hnz]; exact fun h => Bool.noConfusion h)]
  have h1 : (⟨1, 0⟩ : RawRat).denInt = 1 := rfl
  by_cases hpos : 0 < a.num
  · rw [if_pos hpos]
    have hden : ((⟨a.denInt, a.num.natAbs - 1⟩ : RawRat).denInt) = a.num := by
      dsimp only [denInt]
      have hcast : ((a.num.natAbs - 1 : Nat) : Int) + 1 = ((a.num.natAbs - 1 + 1 : Nat) : Int) := rfl
      rw [hcast, Nat.sub_add_cancel hna]; omega
    rw [h1, hden, Int.mul_one, Int.one_mul, Int.mul_comm]
  · rw [if_neg hpos]
    have hden : ((⟨-a.denInt, a.num.natAbs - 1⟩ : RawRat).denInt) = -a.num := by
      dsimp only [denInt]
      have hcast : ((a.num.natAbs - 1 : Nat) : Int) + 1 = ((a.num.natAbs - 1 + 1 : Nat) : Int) := rfl
      rw [hcast, Nat.sub_add_cancel hna]; omega
    rw [h1, hden, Int.mul_one, Int.one_mul, Int.mul_comm a.num (-a.denInt),
        Int.neg_mul, Int.mul_neg]

private theorem int_pos_of_mul_pos_left {x y : Int} (hxy : 0 < x * y) (hy : 0 < y) : 0 < x := by
  by_cases hx : 0 < x
  · exact hx
  · exfalso
    have hle : x ≤ 0 := by omega
    have hnp : x * y ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hy)
    omega

private theorem int_nonneg_of_mul_nonneg_left {x y : Int} (hxy : 0 ≤ x * y) (hy : 0 < y) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · exfalso
    have hlt : x < 0 := by omega
    have hng : x * y < 0 := Int.mul_neg_of_neg_of_pos hlt hy
    omega

theorem inv_resp {a a' : RawRat} (ha : eqv a a') : eqv (inv a) (inv a') := by
  have hda := a.denInt_pos
  have hda' := a'.denInt_pos
  dsimp only [eqv] at ha
  unfold inv
  by_cases h0 : a.num = 0
  · have h0' : a'.num = 0 := by
      rw [h0, Int.zero_mul] at ha
      exact (Int.mul_eq_zero.mp ha.symm).resolve_right (Int.ne_of_gt hda)
    rw [if_pos (beq_iff_eq.mpr h0), if_pos (beq_iff_eq.mpr h0')]; exact eqv_refl zero
  · have h0' : a'.num ≠ 0 := by
      intro h0'; rw [h0', Int.zero_mul] at ha
      exact h0 ((Int.mul_eq_zero.mp ha).resolve_right (Int.ne_of_gt hda'))
    have hna : 1 ≤ a.num.natAbs := Int.natAbs_pos.mpr h0
    have hna' : 1 ≤ a'.num.natAbs := Int.natAbs_pos.mpr h0'
    have hb0 : (a.num == 0) = false := beq_false_of_ne h0
    have hb0' : (a'.num == 0) = false := beq_false_of_ne h0'
    by_cases hp : 0 < a.num
    · have hp' : 0 < a'.num := by
        have hmul : 0 < a.num * a'.denInt := Int.mul_pos hp hda'
        rw [ha] at hmul
        exact int_pos_of_mul_pos_left hmul hda
      have hia : inv a = ⟨a.denInt, a.num.natAbs - 1⟩ := by
        dsimp only [inv]; rw [if_neg (by rw [hb0]; exact fun h => Bool.noConfusion h), if_pos hp]
      have hia' : inv a' = ⟨a'.denInt, a'.num.natAbs - 1⟩ := by
        dsimp only [inv]; rw [if_neg (by rw [hb0']; exact fun h => Bool.noConfusion h), if_pos hp']
      change eqv (inv a) (inv a')
      rw [hia, hia']
      dsimp only [eqv, denInt] at ha ⊢
      have h1 : ((a'.num.natAbs - 1 : Nat) : Int) + 1 = a'.num := by
        have hc : ((a'.num.natAbs - 1 : Nat) : Int) + 1 = ((a'.num.natAbs - 1 + 1 : Nat) : Int) := rfl
        rw [hc, Nat.sub_add_cancel hna']; omega
      have h2 : ((a.num.natAbs - 1 : Nat) : Int) + 1 = a.num := by
        have hc : ((a.num.natAbs - 1 : Nat) : Int) + 1 = ((a.num.natAbs - 1 + 1 : Nat) : Int) := rfl
        rw [hc, Nat.sub_add_cancel hna]; omega
      rw [h1, h2, Int.mul_comm _ a'.num, Int.mul_comm _ a.num]; exact ha.symm
    · have hp' : ¬ (0 < a'.num) := by
        intro hpos'
        have hmul : 0 < a'.num * a.denInt := Int.mul_pos hpos' hda
        rw [← ha] at hmul
        exact hp (int_pos_of_mul_pos_left hmul hda')
      have hia : inv a = ⟨-a.denInt, a.num.natAbs - 1⟩ := by
        dsimp only [inv]; rw [if_neg (by rw [hb0]; exact fun h => Bool.noConfusion h), if_neg hp]
      have hia' : inv a' = ⟨-a'.denInt, a'.num.natAbs - 1⟩ := by
        dsimp only [inv]; rw [if_neg (by rw [hb0']; exact fun h => Bool.noConfusion h), if_neg hp']
      change eqv (inv a) (inv a')
      rw [hia, hia']
      dsimp only [eqv, denInt] at ha ⊢
      have h1 : ((a'.num.natAbs - 1 : Nat) : Int) + 1 = -a'.num := by
        have hc : ((a'.num.natAbs - 1 : Nat) : Int) + 1 = ((a'.num.natAbs - 1 + 1 : Nat) : Int) := rfl
        rw [hc, Nat.sub_add_cancel hna']; omega
      have h2 : ((a.num.natAbs - 1 : Nat) : Int) + 1 = -a.num := by
        have hc : ((a.num.natAbs - 1 : Nat) : Int) + 1 = ((a.num.natAbs - 1 + 1 : Nat) : Int) := rfl
        rw [hc, Nat.sub_add_cancel hna]; omega
      rw [h1, h2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm _ a'.num, Int.mul_comm _ a.num]
      exact ha.symm

theorem nonneg_resp {a a' : RawRat} (ha : eqv a a') : (0 ≤ a.num) ↔ (0 ≤ a'.num) := by
  have hda := a.denInt_pos
  have hda' := a'.denInt_pos
  dsimp only [eqv] at ha
  constructor <;> intro h
  · have hmul : 0 ≤ a.num * a'.denInt := Int.mul_nonneg h (Int.le_of_lt hda')
    rw [ha] at hmul
    exact int_nonneg_of_mul_nonneg_left hmul hda
  · have hmul : 0 ≤ a'.num * a.denInt := Int.mul_nonneg h (Int.le_of_lt hda)
    rw [← ha] at hmul
    exact int_nonneg_of_mul_nonneg_left hmul hda'

end RawRat

def RatSetoid : Setoid RawRat where
  r := RawRat.eqv
  iseqv := RawRat.eqv_equiv

abbrev RatQ : Type := Quotient RatSetoid

namespace RatQ

def mk (r : RawRat) : RatQ := Quotient.mk RatSetoid r

theorem eq_iff_eqv (a b : RawRat) : mk a = mk b ↔ RawRat.eqv a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem eq_of_eqBool {a b : RawRat} (h : RawRat.eqBool a b = true) : mk a = mk b :=
  Quotient.sound (RawRat.eqBool_sound h)

def zero : RatQ := mk RawRat.zero
def one : RatQ := mk RawRat.one
def ofInt (n : Int) : RatQ := mk (RawRat.ofInt n)

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => mk (RawRat.neg a)) (fun _ _ h => Quotient.sound (RawRat.neg_resp h))

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => mk (RawRat.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawRat.add_resp ha hb))

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => mk (RawRat.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawRat.mul_resp ha hb))

def inv : RatQ → RatQ :=
  Quotient.lift (fun a => mk (RawRat.inv a)) (fun _ _ h => Quotient.sound (RawRat.inv_resp h))

def nonneg : RatQ → Prop :=
  Quotient.lift (fun a => 0 ≤ a.num) (fun _ _ h => propext (RawRat.nonneg_resp h))

theorem mk_nonneg (a : RawRat) : nonneg (mk a) ↔ 0 ≤ a.num := Iff.rfl
theorem mk_neg (a : RawRat) : mk (RawRat.neg a) = neg (mk a) := rfl
theorem mk_add (a b : RawRat) : mk (RawRat.add a b) = add (mk a) (mk b) := rfl
theorem mk_sub (a b : RawRat) : mk (RawRat.sub a b) = add (mk a) (neg (mk b)) := rfl
theorem mk_mul (a b : RawRat) : mk (RawRat.mul a b) = mul (mk a) (mk b) := rfl
theorem mk_inv (a : RawRat) : mk (RawRat.inv a) = inv (mk a) := rfl
theorem mk_norm (q : RawRat) : mk q.norm = mk q := Quotient.sound (RawRat.norm_eqv q)

private theorem add_raw_eq (a b : RawRat) :
    add (mk a) (mk b) = mk ⟨a.num * b.denInt + b.num * a.denInt, a.denNat * b.denNat - 1⟩ :=
  Quotient.sound (RawRat.add_eqv_raw a b)

private theorem mul_raw_eq (a b : RawRat) :
    mul (mk a) (mk b) = mk ⟨a.num * b.num, a.denNat * b.denNat - 1⟩ :=
  Quotient.sound (RawRat.mul_eqv_raw a b)

private theorem q_add_assoc (x y z : RatQ) : add (add x y) z = add x (add y z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
  apply Quotient.sound
  apply RawRat.eqv_trans (RawRat.add_resp (RawRat.add_eqv_raw a b) (RawRat.eqv_refl c))
  apply flip RawRat.eqv_trans (RawRat.eqv_symm (RawRat.add_resp (RawRat.eqv_refl a) (RawRat.add_eqv_raw b c)))
  apply RawRat.eqv_trans (RawRat.add_eqv_raw _ c)
  apply flip RawRat.eqv_trans (RawRat.eqv_symm (RawRat.add_eqv_raw a _))
  have hden1 : (RawRat.mk (a.num * b.denInt + b.num * a.denInt) (a.denNat * b.denNat - 1)).denInt =
               a.denInt * b.denInt := RawRat.prod_denInt _ a b
  have hden2 : (RawRat.mk (b.num * c.denInt + c.num * b.denInt) (b.denNat * c.denNat - 1)).denInt =
               b.denInt * c.denInt := RawRat.prod_denInt _ b c
  dsimp only [RawRat.eqv]
  rw [RawRat.prod_denInt _ ⟨a.num * b.denInt + b.num * a.denInt, a.denNat * b.denNat - 1⟩ c,
      RawRat.prod_denInt _ a ⟨b.num * c.denInt + c.num * b.denInt, b.denNat * c.denNat - 1⟩]
  rw [hden1, hden2, Int.mul_assoc a.denInt b.denInt c.denInt]
  congr 1
  rw [Int.add_mul, Int.add_mul, Int.add_assoc]
  congr 1
  · exact Int.mul_assoc a.num b.denInt c.denInt
  · congr 1
    · rw [Int.mul_assoc b.num a.denInt c.denInt, Int.mul_comm a.denInt c.denInt,
          ← Int.mul_assoc b.num c.denInt a.denInt]
    · rw [Int.mul_comm a.denInt b.denInt, ← Int.mul_assoc c.num b.denInt a.denInt]

private theorem q_add_comm (x y : RatQ) : add x y = add y x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  apply RawRat.eqv_trans (RawRat.add_eqv_raw a b)
  apply flip RawRat.eqv_trans (RawRat.eqv_symm (RawRat.add_eqv_raw b a))
  dsimp only [RawRat.eqv]
  rw [RawRat.prod_denInt, RawRat.prod_denInt]
  rw [Int.add_comm (a.num * b.denInt) (b.num * a.denInt), Int.mul_comm a.denInt b.denInt]

private theorem q_zero_add (x : RatQ) : add zero x = x := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  apply RawRat.eqv_trans (RawRat.add_eqv_raw RawRat.zero a)
  dsimp only [RawRat.eqv, RawRat.zero]
  rw [RawRat.prod_denInt]
  have hz : ({ num := 0, denPred := 0 } : RawRat).denInt = 1 := rfl
  rw [hz, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]

private theorem q_add_left_neg (x : RatQ) : add (neg x) x = zero := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  apply RawRat.eqv_trans (RawRat.add_eqv_raw (RawRat.neg a) a)
  dsimp only [RawRat.eqv, RawRat.neg, RawRat.zero]
  rw [RawRat.prod_denInt]
  have hda : ({ num := -a.num, denPred := a.denPred } : RawRat).denInt = a.denInt := rfl
  have hdz : ({ num := 0, denPred := 0 } : RawRat).denInt = 1 := rfl
  rw [hda, hdz, Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]

private theorem q_mul_assoc (x y z : RatQ) : mul (mul x y) z = mul x (mul y z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
  apply Quotient.sound
  apply RawRat.eqv_trans (RawRat.mul_resp (RawRat.mul_eqv_raw a b) (RawRat.eqv_refl c))
  apply flip RawRat.eqv_trans (RawRat.eqv_symm (RawRat.mul_resp (RawRat.eqv_refl a) (RawRat.mul_eqv_raw b c)))
  apply RawRat.eqv_trans (RawRat.mul_eqv_raw _ c)
  apply flip RawRat.eqv_trans (RawRat.eqv_symm (RawRat.mul_eqv_raw a _))
  dsimp only [RawRat.eqv]
  rw [RawRat.prod_denInt, RawRat.prod_denInt, RawRat.prod_denInt, RawRat.prod_denInt]
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.denInt b.denInt c.denInt]

private theorem q_mul_comm (x y : RatQ) : mul x y = mul y x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  apply RawRat.eqv_trans (RawRat.mul_eqv_raw a b)
  apply flip RawRat.eqv_trans (RawRat.eqv_symm (RawRat.mul_eqv_raw b a))
  dsimp only [RawRat.eqv]
  rw [RawRat.prod_denInt, RawRat.prod_denInt]
  rw [Int.mul_comm a.num b.num, Int.mul_comm a.denInt b.denInt]

private theorem q_one_mul (x : RatQ) : mul one x = x := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  apply RawRat.eqv_trans (RawRat.mul_eqv_raw RawRat.one a)
  dsimp only [RawRat.eqv, RawRat.one]
  rw [RawRat.prod_denInt]
  have hd1 : ({ num := 1, denPred := 0 } : RawRat).denInt = 1 := rfl
  rw [hd1, Int.one_mul, Int.one_mul]

private theorem q_left_distrib (x y z : RatQ) : mul x (add y z) = add (mul x y) (mul x z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
  apply Quotient.sound
  apply RawRat.eqv_trans (RawRat.mul_resp (RawRat.eqv_refl a) (RawRat.add_eqv_raw b c))
  apply flip RawRat.eqv_trans (RawRat.eqv_symm (RawRat.add_resp (RawRat.mul_eqv_raw a b) (RawRat.mul_eqv_raw a c)))
  apply RawRat.eqv_trans (RawRat.mul_eqv_raw a _)
  apply flip RawRat.eqv_trans (RawRat.eqv_symm (RawRat.add_eqv_raw _ _))
  dsimp only [RawRat.eqv]
  rw [RawRat.prod_denInt, RawRat.prod_denInt, RawRat.prod_denInt, RawRat.prod_denInt]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1
  · calc (a.num * (b.num * c.denInt)) * ((a.denInt * b.denInt) * (a.denInt * c.denInt))
      _ = (a.num * b.num) * c.denInt * ((a.denInt * b.denInt) * (a.denInt * c.denInt)) := by
        rw [Int.mul_assoc a.num b.num c.denInt]
      _ = (a.num * b.num) * ((a.denInt * c.denInt) * (c.denInt * (a.denInt * b.denInt))) := by
        rw [Int.mul_assoc (a.num * b.num) c.denInt _, Int.mul_comm (a.denInt * b.denInt) (a.denInt * c.denInt),
            ← Int.mul_assoc c.denInt (a.denInt * c.denInt) (a.denInt * b.denInt),
            Int.mul_comm c.denInt (a.denInt * c.denInt),
            Int.mul_assoc (a.denInt * c.denInt) c.denInt (a.denInt * b.denInt)]
      _ = ((a.num * b.num) * (a.denInt * c.denInt)) * (a.denInt * (b.denInt * c.denInt)) := by
        rw [← Int.mul_assoc (a.num * b.num) (a.denInt * c.denInt) _,
            Int.mul_comm c.denInt (a.denInt * b.denInt), Int.mul_assoc a.denInt b.denInt c.denInt]
  · calc (a.num * (c.num * b.denInt)) * ((a.denInt * b.denInt) * (a.denInt * c.denInt))
      _ = (a.num * c.num) * b.denInt * ((a.denInt * b.denInt) * (a.denInt * c.denInt)) := by
        rw [Int.mul_assoc a.num c.num b.denInt]
      _ = (a.num * c.num) * ((a.denInt * b.denInt) * (b.denInt * (a.denInt * c.denInt))) := by
        rw [Int.mul_assoc (a.num * c.num) b.denInt _,
            ← Int.mul_assoc b.denInt (a.denInt * b.denInt) (a.denInt * c.denInt),
            Int.mul_comm b.denInt (a.denInt * b.denInt),
            Int.mul_assoc (a.denInt * b.denInt) b.denInt (a.denInt * c.denInt)]
      _ = ((a.num * c.num) * (a.denInt * b.denInt)) * (a.denInt * (b.denInt * c.denInt)) := by
        rw [← Int.mul_assoc (a.num * c.num) (a.denInt * b.denInt) _,
            Int.mul_comm b.denInt (a.denInt * c.denInt), Int.mul_assoc a.denInt c.denInt b.denInt,
            Int.mul_comm c.denInt b.denInt]

def QSpec : OrderedFieldSpec RatQ where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  nonneg := nonneg
  add_assoc := q_add_assoc
  add_comm := q_add_comm
  zero_add := q_zero_add
  add_left_neg := q_add_left_neg
  mul_assoc := q_mul_assoc
  mul_comm := q_mul_comm
  one_mul := q_one_mul
  left_distrib := q_left_distrib
  zero_ne_one := by
    intro h
    have h1 := (eq_iff_eqv _ _).mp h
    dsimp only [RawRat.eqv, RawRat.zero, RawRat.one, RawRat.denInt] at h1
    omega
  mul_inv_cancel := fun x hx => by
    refine Quotient.inductionOn x (fun a ha => ?_) hx
    apply Quotient.sound
    apply RawRat.inv_eqv_mul_one
    intro hz; apply ha; exact Quotient.sound hz
  nonneg_zero := by change 0 ≤ RawRat.zero.num; dsimp only [RawRat.zero]; omega
  nonneg_one := by change 0 ≤ RawRat.one.num; dsimp only [RawRat.one]; omega
  nonneg_add := fun x y hx hy => by
    refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
    change nonneg (add (mk a) (mk b))
    rw [add_raw_eq]; change 0 ≤ (a.num * b.denInt + b.num * a.denInt)
    change 0 ≤ a.num at ha; change 0 ≤ b.num at hb
    exact Int.add_nonneg (Int.mul_nonneg ha (Int.le_of_lt b.denInt_pos))
                         (Int.mul_nonneg hb (Int.le_of_lt a.denInt_pos))
  nonneg_mul := fun x y hx hy => by
    refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
    change nonneg (mul (mk a) (mk b))
    rw [mul_raw_eq]; change 0 ≤ (a.num * b.num)
    change 0 ≤ a.num at ha; change 0 ≤ b.num at hb
    exact Int.mul_nonneg ha hb
  nonneg_antisymm := fun x hx hnx => by
    refine Quotient.inductionOn x (fun a ha hna => ?_) hx hnx
    change 0 ≤ a.num at ha
    change 0 ≤ (-a.num) at hna
    apply Quotient.sound
    change RawRat.eqv a RawRat.zero
    have ha0 : a.num = 0 := by omega
    dsimp only [RawRat.eqv, RawRat.zero]; rw [ha0, Int.zero_mul, Int.zero_mul]
  nonneg_total := fun x => by
    refine Quotient.inductionOn x (fun a => ?_)
    change (0 ≤ a.num) ∨ (0 ≤ (-a.num))
    omega

theorem posBool_sound {a : RawRat} (h : RawRat.posBool a = true) : QSpec.pos (mk a) := by
  have hgt : 0 < a.num := of_decide_eq_true h
  rw [QSpec.pos_iff]
  refine ⟨by change 0 ≤ a.num; omega, ?_⟩
  intro hz
  have h1 := (eq_iff_eqv a RawRat.zero).mp hz
  dsimp only [RawRat.eqv, RawRat.zero] at h1
  have hdz : ({ num := 0, denPred := 0 } : RawRat).denInt = 1 := rfl
  rw [hdz, Int.mul_one, Int.zero_mul] at h1
  omega

theorem nonnegBool_sound {a : RawRat} (h : RawRat.nonnegBool a = true) : QSpec.nonneg (mk a) := by
  change 0 ≤ a.num; exact of_decide_eq_true h

theorem ofNat_eq (n : Nat) : QSpec.ofNat n = mk ⟨Int.ofNat n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    change add (QSpec.ofNat n') one = _
    rw [ih]; dsimp only [one]; rw [add_raw_eq]
    apply Quotient.sound
    change RawRat.eqv _ _
    dsimp only [RawRat.eqv]
    have h1 : ({ num := Int.ofNat n', denPred := 0 } : RawRat).denInt = 1 := rfl
    have h2 : ({ num := 1, denPred := 0 } : RawRat).denInt = 1 := rfl
    have h3 : (⟨Int.ofNat (n' + 1), 0⟩ : RawRat).denInt = 1 := rfl
    have h4 : Int.ofNat (n' + 1) = Int.ofNat n' + 1 := rfl
    have hd : ({ num := Int.ofNat n' * RawRat.one.denInt + RawRat.one.num * ({ num := Int.ofNat n', denPred := 0 } : RawRat).denInt,
                 denPred := ({ num := Int.ofNat n', denPred := 0 } : RawRat).denNat * RawRat.one.denNat - 1 } : RawRat).denInt = 1 := rfl
    have ho1 : RawRat.one.denInt = 1 := rfl
    have ho2 : RawRat.one.num = 1 := rfl
    rw [hd, h1, h3, ho1, ho2, h4]; omega

theorem sq_diff_zero_of_mul_nat {m : Nat} (hm : ∀ (b a : Nat), b ≥ 1 → m * b * b ≠ a * a)
    {x y : RatQ} (hy : y ≠ QSpec.zero) :
    QSpec.sub (QSpec.mul x x) (QSpec.mul (QSpec.ofNat m) (QSpec.mul y y)) ≠ QSpec.zero := by
  intro hsub
  obtain ⟨ax, rfl⟩ := Quotient.exists_rep x
  obtain ⟨ay, rfl⟩ := Quotient.exists_rep y
  have hy_nz : ay.num ≠ 0 := by
    intro h0; apply hy
    apply Quotient.sound; change RawRat.eqv ay RawRat.zero
    dsimp only [RawRat.eqv, RawRat.zero]; rw [h0, Int.zero_mul, Int.zero_mul]
  change add (mul (mk ax) (mk ax)) (neg (mul (QSpec.ofNat m) (mul (mk ay) (mk ay)))) = zero at hsub
  rw [ofNat_eq m, mul_raw_eq ay ay, mul_raw_eq ax ax, mul_raw_eq ⟨Int.ofNat m, 0⟩ _] at hsub
  rw [← mk_neg, add_raw_eq] at hsub
  have heqv := (eq_iff_eqv _ RawRat.zero).mp hsub
  dsimp only [RawRat.eqv, RawRat.zero, RawRat.neg] at heqv
  have hdz : ({ num := 0, denPred := 0 } : RawRat).denInt = 1 := rfl
  have haxd : (⟨ax.num * ax.num, ax.denNat * ax.denNat - 1⟩ : RawRat).denInt = ax.denInt * ax.denInt :=
    RawRat.prod_denInt _ ax ax
  have hy_den : (RawRat.mk (-(Int.ofNat m * (ay.num * ay.num)))
                   (({ num := Int.ofNat m, denPred := 0 } : RawRat).denNat *
                    ({ num := ay.num * ay.num, denPred := ay.denNat * ay.denNat - 1 } : RawRat).denNat - 1)).denInt =
                ay.denInt * ay.denInt := by
    have heq1 := RawRat.prod_denInt (-(Int.ofNat m * (ay.num * ay.num)))
      ⟨Int.ofNat m, 0⟩ ⟨ay.num * ay.num, ay.denNat * ay.denNat - 1⟩
    have hm1 : ({ num := Int.ofNat m, denPred := 0 } : RawRat).denInt = 1 := rfl
    rw [heq1, hm1, Int.one_mul, RawRat.prod_denInt]
  rw [hdz, Int.mul_one, Int.zero_mul, hy_den, haxd] at heqv
  have hmain : (ax.num * ay.denInt) * (ax.num * ay.denInt) =
               Int.ofNat m * (ay.num * ax.denInt) * (ay.num * ax.denInt) := by
    have hlin : ax.num * ax.num * (ay.denInt * ay.denInt) =
                Int.ofNat m * (ay.num * ay.num) * (ax.denInt * ax.denInt) := by
      have hneg := Int.neg_mul (Int.ofNat m * (ay.num * ay.num)) (ax.denInt * ax.denInt)
      omega
    calc (ax.num * ay.denInt) * (ax.num * ay.denInt)
      _ = ax.num * ax.num * (ay.denInt * ay.denInt) := RawRat.imul4 _ _ _ _
      _ = Int.ofNat m * (ay.num * ay.num) * (ax.denInt * ax.denInt) := hlin
      _ = Int.ofNat m * (ay.num * ax.denInt) * (ay.num * ax.denInt) := by
        rw [Int.mul_assoc (Int.ofNat m) (ay.num * ay.num) (ax.denInt * ax.denInt),
            Int.mul_assoc (Int.ofNat m) (ay.num * ax.denInt) (ay.num * ax.denInt)]
        congr 1
        exact RawRat.imul4 ay.num ay.num ax.denInt ax.denInt
  let aNat := (ax.num * ay.denInt).natAbs
  let bNat := (ay.num * ax.denInt).natAbs
  have haxd_pos := ax.denInt_pos
  have hprod_nz : ay.num * ax.denInt ≠ 0 :=
    Int.mul_ne_zero hy_nz (Int.ne_of_gt haxd_pos)
  have hbnz : bNat ≥ 1 := Int.natAbs_pos.mpr hprod_nz
  have heqNat : m * bNat * bNat = aNat * aNat := by
    have h1 : (↑(aNat * aNat) : Int) = (ax.num * ay.denInt) * (ax.num * ay.denInt) :=
      Int.natAbs_mul_self
    have h2 : (↑(m * bNat * bNat) : Int) = Int.ofNat m * (ay.num * ax.denInt) * (ay.num * ax.denInt) := by
      rw [Nat.mul_assoc m bNat bNat, Int.natCast_mul, Int.natAbs_mul_self]
      exact (Int.mul_assoc (Int.ofNat m) (ay.num * ax.denInt) (ay.num * ax.denInt)).symm
    exact Int.ofNat.inj (by rw [← h2] at hmain; change (↑(m * bNat * bNat) : Int) = (↑(aNat * aNat) : Int); rw [← h1] at hmain; exact hmain.symm)
  exact hm bNat aNat hbnz heqNat

end RatQ

/-! ## 3. Exact Real Quadratic Extensions `ℚ(√m)` & General Order Homomorphism -/

def hasNatSq (m : Nat) : Bool :=
  allFinBool (m + 1) (fun k => decide (k * k ≠ m)) == false

theorem no_nat_sq_of_hasNatSq_false {m : Nat} (hm : hasNatSq m = false) :
    ∀ k : Nat, k * k ≠ m := by
  intro k hsq
  have hk_le : k ≤ m := by
    apply Classical.byContradiction; intro hgt
    have hge : m + 1 ≤ k := by omega
    have h1 : (m + 1) * (m + 1) ≤ k * k := Nat.mul_le_mul hge hge
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun hz => by
      subst hz
      have h0 : allFinBool 1 (fun t => decide (t * t ≠ 0)) = false := by rfl
      rw [hasNatSq, h0] at hm; exact Bool.noConfusion hm)
    have hm_le : m ≤ m * m := Nat.le_mul_of_pos_right m hm_pos
    have h2 : m * m < (m + 1) * (m + 1) :=
      Nat.mul_lt_mul_of_lt_of_le' (Nat.lt_succ_self m) (Nat.le_succ m) hm_pos
    omega
  unfold hasNatSq at hm
  cases hb : allFinBool (m + 1) (fun t => decide (t * t ≠ m))
  · rw [hb] at hm; exact Bool.noConfusion hm
  · have htrue := allFinBool_sound hb k (by omega)
    simp only [decide_eq_true_eq] at htrue
    exact htrue hsq

def natSqrtFloor (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ m then k + 1 else natSqrtFloor m k

theorem natSqrtFloor_spec (m k : Nat) :
    natSqrtFloor m k * natSqrtFloor m k ≤ m ∧
    (m < (k + 1) * (k + 1) → m < (natSqrtFloor m k + 1) * (natSqrtFloor m k + 1)) := by
  induction k with
  | zero =>
    unfold natSqrtFloor
    exact ⟨Nat.zero_le m, fun h => h⟩
  | succ k' ih =>
    unfold natSqrtFloor
    by_cases hle : (k' + 1) * (k' + 1) ≤ m
    · rw [if_pos hle]
      exact ⟨hle, fun hlt => hlt⟩
    · rw [if_neg hle]
      refine ⟨ih.1, fun _ => ih.2 (by omega)⟩

theorem dedekind_sqrt_irrational {m : Nat} (hm_pos : m ≥ 1) (hm_nsq : ∀ k : Nat, k * k ≠ m) :
    ∀ (b a : Nat), b ≥ 1 → m * b * b ≠ a * a := by
  let q := natSqrtFloor m m
  have hspec := natSqrtFloor_spec m m
  have hlt1 : q * q < m := Nat.lt_of_le_of_ne hspec.1 (hm_nsq q)
  have hlt2 : m < (q + 1) * (q + 1) := by
    apply hspec.2
    have hm1 : m ≤ m * m := Nat.le_mul_of_pos_right m hm_pos
    have hm2 : m * m < (m + 1) * (m + 1) :=
      Nat.mul_lt_mul_of_lt_of_le' (Nat.lt_succ_self m) (Nat.le_succ m) hm_pos
    exact Nat.lt_of_le_of_lt hm1 hm2
  intro b
  refine Nat.strongRecOn b (fun b ih a hb heq => by
    have hb2_pos : 0 < b * b := Nat.mul_pos hb hb
    have hqb_lt_a : q * b < a := by
      apply Classical.byContradiction; intro hle
      have hale : a ≤ q * b := by omega
      have hsq : a * a ≤ (q * b) * (q * b) := Nat.mul_le_mul hale hale
      have hqb2 : (q * b) * (q * b) = (q * q) * (b * b) := by
        rw [Nat.mul_assoc q b (q * b), Nat.mul_comm b (q * b), Nat.mul_assoc q b b, ← Nat.mul_assoc q q (b * b)]
      have hmul : (q * q) * (b * b) < m * (b * b) := Nat.mul_lt_mul_of_pos_right hlt1 hb2_pos
      rw [Nat.mul_assoc m b b] at heq
      omega
    have ha_lt_q1b : a < (q + 1) * b := by
      apply Classical.byContradiction; intro hge
      have hle : (q + 1) * b ≤ a := by omega
      have hsq : ((q + 1) * b) * ((q + 1) * b) ≤ a * a := Nat.mul_le_mul hle hle
      have hq1b2 : ((q + 1) * b) * ((q + 1) * b) = ((q + 1) * (q + 1)) * (b * b) := by
        rw [Nat.mul_assoc (q + 1) b ((q + 1) * b), Nat.mul_comm b ((q + 1) * b),
            Nat.mul_assoc (q + 1) b b, ← Nat.mul_assoc (q + 1) (q + 1) (b * b)]
      have hmul : m * (b * b) < ((q + 1) * (q + 1)) * (b * b) := Nat.mul_lt_mul_of_pos_right hlt2 hb2_pos
      rw [Nat.mul_assoc m b b] at heq
      omega
    have hqa_lt_mb : q * a < m * b := by
      apply Classical.byContradiction; intro hle
      have hmble : m * b ≤ q * a := by omega
      have hsq : (m * b) * (m * b) ≤ (q * a) * (q * a) := Nat.mul_le_mul hmble hmble
      have hqa2 : (q * a) * (q * a) = (q * q) * (a * a) := by
        rw [Nat.mul_assoc q a (q * a), Nat.mul_comm a (q * a), Nat.mul_assoc q a a, ← Nat.mul_assoc q q (a * a)]
      have hmb2 : (m * b) * (m * b) = m * (m * b * b) := by
        rw [Nat.mul_assoc m b (m * b), Nat.mul_comm b (m * b), Nat.mul_assoc m b b,
            ← Nat.mul_assoc m b b]
      have hmbb_pos : 0 < m * b * b := Nat.mul_pos (Nat.mul_pos hm_pos hb) hb
      have hmul : (q * q) * (m * b * b) < m * (m * b * b) := Nat.mul_lt_mul_of_pos_right hlt1 hmbb_pos
      have hmul' : (q * q) * (a * a) < m * (m * b * b) := by rw [← heq]; exact hmul
      have hh : (q * a) * (q * a) < (m * b) * (m * b) := by rw [hqa2, hmb2]; exact hmul'
      omega
    let b' := a - q * b
    let a' := m * b - q * a
    have hb'_pos : b' ≥ 1 := by omega
    have hb'_lt : b' < b := by
      have : (q + 1) * b = q * b + b := Nat.succ_mul q b
      omega
    have heqZ : Int.ofNat m * Int.ofNat b * Int.ofNat b = Int.ofNat a * Int.ofNat a := by
      change Int.ofNat (m * b * b) = Int.ofNat (a * a); exact congrArg Int.ofNat heq
    have hb'Z : Int.ofNat b' = Int.ofNat a - Int.ofNat q * Int.ofNat b := by
      dsimp only [b']
      change ((a - q * b : Nat) : Int) = (a : Int) - (q : Int) * (b : Int)
      rw [Int.ofNat_sub (Nat.le_of_lt hqb_lt_a)]; rfl
    have ha'Z : Int.ofNat a' = Int.ofNat m * Int.ofNat b - Int.ofNat q * Int.ofNat a := by
      dsimp only [a']
      change ((m * b - q * a : Nat) : Int) = (m : Int) * (b : Int) - (q : Int) * (a : Int)
      rw [Int.ofNat_sub (Nat.le_of_lt hqa_lt_mb)]; rfl
    let mZ : Int := Int.ofNat m
    let qZ : Int := Int.ofNat q
    let aZ : Int := Int.ofNat a
    let bZ : Int := Int.ofNat b
    have hpoly : mZ * (aZ - qZ * bZ) * (aZ - qZ * bZ) -
                 (mZ * bZ - qZ * aZ) * (mZ * bZ - qZ * aZ) =
                 (qZ * qZ - mZ) * (mZ * bZ * bZ - aZ * aZ) := by
      let X := mZ * qZ * aZ * bZ
      have t1 : mZ * (aZ - qZ * bZ) * (aZ - qZ * bZ) =
                mZ * (aZ * aZ) - (X + X) + mZ * (qZ * qZ) * (bZ * bZ) := by
        rw [Int.mul_sub mZ aZ (qZ * bZ), Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have e1 : (mZ * aZ) * aZ = mZ * (aZ * aZ) := Int.mul_assoc _ _ _
        have e2 : (mZ * (qZ * bZ)) * (qZ * bZ) = mZ * (qZ * qZ) * (bZ * bZ) := by
          rw [Int.mul_assoc mZ (qZ * bZ) (qZ * bZ), Int.mul_assoc mZ (qZ * qZ) (bZ * bZ)]
          congr 1
          exact RawRat.imul4 qZ bZ qZ bZ
        have x1 : (mZ * aZ) * (qZ * bZ) = X := by
          dsimp only [X]
          rw [RawRat.imul4 mZ aZ qZ bZ]
          exact (Int.mul_assoc (mZ * qZ) aZ bZ).symm
        have x2 : (mZ * (qZ * bZ)) * aZ = X := by
          dsimp only [X]
          rw [← Int.mul_assoc mZ qZ bZ, Int.mul_assoc (mZ * qZ) bZ aZ, Int.mul_comm bZ aZ, ← Int.mul_assoc (mZ * qZ) aZ bZ]
        rw [e1, e2, x1, x2]; omega
      have t2 : (mZ * bZ - qZ * aZ) * (mZ * bZ - qZ * aZ) =
                mZ * mZ * (bZ * bZ) - (X + X) + (qZ * qZ) * (aZ * aZ) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have e1 : (mZ * bZ) * (mZ * bZ) = mZ * mZ * (bZ * bZ) := by
          rw [Int.mul_assoc mZ bZ (mZ * bZ), Int.mul_comm bZ (mZ * bZ), Int.mul_assoc mZ bZ bZ,
              ← Int.mul_assoc mZ mZ (bZ * bZ)]
        have e2 : (qZ * aZ) * (qZ * aZ) = (qZ * qZ) * (aZ * aZ) := by
          rw [Int.mul_assoc qZ aZ (qZ * aZ), Int.mul_comm aZ (qZ * aZ), Int.mul_assoc qZ aZ aZ,
              ← Int.mul_assoc qZ qZ (aZ * aZ)]
        have x1 : (mZ * bZ) * (qZ * aZ) = X := by
          dsimp only [X]
          rw [Int.mul_assoc mZ bZ (qZ * aZ), Int.mul_comm bZ (qZ * aZ),
              ← Int.mul_assoc mZ (qZ * aZ) bZ, ← Int.mul_assoc mZ qZ aZ]
        have x2 : (qZ * aZ) * (mZ * bZ) = X := by
          rw [Int.mul_comm (qZ * aZ) (mZ * bZ), x1]
        rw [e1, e2, x1, x2]; omega
      have t3 : (qZ * qZ - mZ) * (mZ * bZ * bZ - aZ * aZ) =
                (mZ * (qZ * qZ) * (bZ * bZ) - mZ * mZ * (bZ * bZ)) -
                ((qZ * qZ) * (aZ * aZ) - mZ * (aZ * aZ)) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have f1 : (qZ * qZ) * (mZ * bZ * bZ) = mZ * (qZ * qZ) * (bZ * bZ) := by
          rw [Int.mul_assoc mZ bZ bZ, Int.mul_comm mZ (bZ * bZ), ← Int.mul_assoc (qZ * qZ) (bZ * bZ) mZ,
              Int.mul_comm ((qZ * qZ) * (bZ * bZ)) mZ, ← Int.mul_assoc mZ (qZ * qZ) (bZ * bZ)]
        have f2 : mZ * (mZ * bZ * bZ) = mZ * mZ * (bZ * bZ) := by
          rw [Int.mul_assoc mZ bZ bZ, ← Int.mul_assoc mZ mZ (bZ * bZ)]
        rw [f1, f2]; omega
      rw [t1, t2, t3]; omega
    have hdiff0 : Int.ofNat m * Int.ofNat b' * Int.ofNat b' = Int.ofNat a' * Int.ofNat a' := by
      have hz1 : mZ * bZ * bZ - aZ * aZ = 0 := Int.sub_eq_zero.mpr heqZ
      have h0 : mZ * (aZ - qZ * bZ) * (aZ - qZ * bZ) - (mZ * bZ - qZ * aZ) * (mZ * bZ - qZ * aZ) = 0 := by
        rw [hpoly, hz1, Int.mul_zero]
      rw [hb'Z, ha'Z]
      exact Int.sub_eq_zero.mp h0
    have heq' : m * b' * b' = a' * a' := by
      apply Int.ofNat.inj
      exact hdiff0
    exact ih b' hb'_lt a' hb'_pos heq')

/-! ## 4. Order Homomorphism `RatQ → OF` & `RawQuad`/`QuadQ m` (`ℚ(√m)`) -/

namespace RatQ

section EvalOF

variable {F : Type} (OF : OrderedFieldSpec F)

def ofIntK (n : Int) : F :=
  if 0 ≤ n then OF.ofNat n.natAbs else OF.neg (OF.ofNat n.natAbs)

theorem ofIntK_zero : ofIntK OF 0 = OF.zero := by
  dsimp only [ofIntK]; rw [if_pos (Int.le_refl 0)]; rfl

theorem ofIntK_one : ofIntK OF 1 = OF.one := by
  dsimp only [ofIntK]; rw [if_pos (by omega)]; exact OF.zero_add OF.one

theorem ofIntK_ofNat (k : Nat) : ofIntK OF (Int.ofNat k) = OF.ofNat k := by
  have hk : (0 : Int) ≤ Int.ofNat k := by change (0 : Int) ≤ (k : Int); omega
  dsimp only [ofIntK]; rw [if_pos hk]; rfl

theorem ofIntK_neg (n : Int) : ofIntK OF (-n) = OF.neg (ofIntK OF n) := by
  by_cases hz : n = 0
  · subst hz; simp only [Int.neg_zero, ofIntK_zero, OF.neg_zero]
  · by_cases hp : 0 ≤ n
    · have hlt : ¬ (0 ≤ -n) := by omega
      dsimp only [ofIntK]
      rw [if_pos hp, if_neg hlt, Int.natAbs_neg]
    · have hpos : 0 ≤ -n := by omega
      dsimp only [ofIntK]
      rw [if_pos hpos, if_neg hp, Int.natAbs_neg, OF.neg_neg]

private theorem ofNat_sub_eq {a b : Nat} (h : a ≤ b) :
    OF.ofNat (b - a) = OF.sub (OF.ofNat b) (OF.ofNat a) := by
  have hb : b = a + (b - a) := (Nat.add_sub_of_le h).symm
  have hsum : OF.add (OF.ofNat a) (OF.ofNat (b - a)) = OF.ofNat b := by
    rw [← OF.ofNat_add, ← hb]
  dsimp only [CommRingSpec.sub]
  rw [← hsum, OF.add_comm (OF.ofNat a), OF.add_assoc, OF.add_right_neg, OF.add_zero]

theorem ofIntK_add (a b : Int) : ofIntK OF (a + b) = OF.add (ofIntK OF a) (ofIntK OF b) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a + b := by omega
    dsimp only [ofIntK]; rw [if_pos ha, if_pos hb, if_pos hab]
    have hn : (a + b).natAbs = a.natAbs + b.natAbs := by omega
    rw [hn, OF.ofNat_add]
  · have hbn : 0 ≤ -b := by omega
    by_cases hab : 0 ≤ a + b
    · have hle : b.natAbs ≤ a.natAbs := by omega
      have hn : (a + b).natAbs = a.natAbs - b.natAbs := by omega
      dsimp only [ofIntK]; rw [if_pos hab, if_pos ha, if_neg hb, hn]
      exact ofNat_sub_eq OF hle
    · have hle : a.natAbs ≤ b.natAbs := by omega
      have hn : (a + b).natAbs = b.natAbs - a.natAbs := by omega
      dsimp only [ofIntK]; rw [if_neg hab, if_pos ha, if_neg hb, hn]
      rw [ofNat_sub_eq OF hle]
      dsimp only [CommRingSpec.sub]
      rw [OF.neg_add, OF.neg_neg, OF.add_comm]
  · have han : 0 ≤ -a := by omega
    by_cases hab : 0 ≤ a + b
    · have hle : a.natAbs ≤ b.natAbs := by omega
      have hn : (a + b).natAbs = b.natAbs - a.natAbs := by omega
      dsimp only [ofIntK]; rw [if_pos hab, if_neg ha, if_pos hb, hn]
      rw [ofNat_sub_eq OF hle]
      dsimp only [CommRingSpec.sub]
      rw [OF.add_comm]
    · have hle : b.natAbs ≤ a.natAbs := by omega
      have hn : (a + b).natAbs = a.natAbs - b.natAbs := by omega
      dsimp only [ofIntK]; rw [if_neg hab, if_neg ha, if_pos hb, hn]
      rw [ofNat_sub_eq OF hle]
      dsimp only [CommRingSpec.sub]
      rw [OF.neg_add, OF.neg_neg]
  · have hab : ¬ (0 ≤ a + b) := by omega
    have hn : (a + b).natAbs = a.natAbs + b.natAbs := by omega
    dsimp only [ofIntK]; rw [if_neg hab, if_neg ha, if_neg hb, hn, OF.ofNat_add, OF.neg_add]

theorem ofIntK_mul (a b : Int) : ofIntK OF (a * b) = OF.mul (ofIntK OF a) (ofIntK OF b) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
    dsimp only [ofIntK]; rw [if_pos hab, if_pos ha, if_pos hb, Int.natAbs_mul, OF.ofNat_mul]
  · have hltb : b < 0 := by omega
    by_cases ha0 : a = 0
    · subst ha0; simp only [Int.zero_mul, ofIntK_zero, OF.zero_mul]
    · have hltab : a * b < 0 := Int.mul_neg_of_pos_of_neg (by omega) hltb
      have hnab : ¬ (0 ≤ a * b) := by omega
      dsimp only [ofIntK]; rw [if_neg hnab, if_pos ha, if_neg hb, Int.natAbs_mul, OF.ofNat_mul, OF.mul_neg]
  · have hlta : a < 0 := by omega
    by_cases hb0 : b = 0
    · subst hb0; simp only [Int.mul_zero, ofIntK_zero, OF.mul_zero]
    · have hltab : a * b < 0 := Int.mul_neg_of_neg_of_pos hlta (by omega)
      have hnab : ¬ (0 ≤ a * b) := by omega
      dsimp only [ofIntK]; rw [if_neg hnab, if_neg ha, if_pos hb, Int.natAbs_mul, OF.ofNat_mul, OF.neg_mul]
  · have hlta : a < 0 := by omega
    have hltb : b < 0 := by omega
    have hnn : 0 ≤ a * b := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    dsimp only [ofIntK]; rw [if_pos hnn, if_neg ha, if_neg hb, Int.natAbs_mul, OF.ofNat_mul, OF.neg_mul, OF.mul_neg, OF.neg_neg]

theorem ofIntK_nonneg_iff (n : Int) : OF.nonneg (ofIntK OF n) ↔ 0 ≤ n := by
  constructor
  · intro hnn
    by_cases hn : 0 ≤ n
    · exact hn
    · exfalso
      have hn' : n < 0 := by omega
      have hpos : n.natAbs ≥ 1 := by omega
      dsimp only [ofIntK] at hnn; rw [if_neg hn] at hnn
      have hposK : OF.pos (OF.ofNat n.natAbs) := OF.ofNat_pos hpos
      have hp' := (OF.pos_iff _).mp hposK
      exact hp'.2 (OF.nonneg_antisymm _ hp'.1 hnn)
  · intro h; dsimp only [ofIntK]; rw [if_pos h]; exact OF.ofNat_nonneg _

def evalRawRat (q : RawRat) : F :=
  OF.mul (ofIntK OF q.num) (OF.inv (OF.ofNat q.denNat))

private theorem ofNat_den_ne_zero (q : RawRat) : OF.ofNat q.denNat ≠ OF.zero := by
  have h1 : q.denNat ≥ 1 := by dsimp only [RawRat.denNat]; omega
  exact (OF.pos_iff _ |>.mp (OF.ofNat_pos h1)).2

theorem evalRawRat_resp {a b : RawRat} (h : RawRat.eqv a b) : evalRawRat OF a = evalRawRat OF b := by
  dsimp only [evalRawRat]
  have ha_nz := ofNat_den_ne_zero OF a
  have hb_nz := ofNat_den_ne_zero OF b
  have heq : ofIntK OF (a.num * b.denInt) = ofIntK OF (b.num * a.denInt) := congrArg (ofIntK OF) h
  have hdb : ofIntK OF b.denInt = OF.ofNat b.denNat := ofIntK_ofNat OF b.denNat
  have hda : ofIntK OF a.denInt = OF.ofNat a.denNat := ofIntK_ofNat OF a.denNat
  rw [ofIntK_mul, ofIntK_mul, hda, hdb] at heq
  calc OF.mul (ofIntK OF a.num) (OF.inv (OF.ofNat a.denNat))
    _ = OF.mul (OF.mul (ofIntK OF a.num) (OF.inv (OF.ofNat a.denNat)))
               (OF.mul (OF.ofNat b.denNat) (OF.inv (OF.ofNat b.denNat))) := by
      rw [OF.mul_inv_cancel _ hb_nz, OF.mul_one]
    _ = OF.mul (OF.mul (OF.mul (ofIntK OF a.num) (OF.ofNat b.denNat)) (OF.inv (OF.ofNat a.denNat)))
               (OF.inv (OF.ofNat b.denNat)) := by
      rw [OF.mul_assoc (ofIntK OF a.num) (OF.inv (OF.ofNat a.denNat)) _,
          ← OF.mul_assoc (OF.inv (OF.ofNat a.denNat)) (OF.ofNat b.denNat) (OF.inv (OF.ofNat b.denNat)),
          OF.mul_comm (OF.inv (OF.ofNat a.denNat)) (OF.ofNat b.denNat),
          OF.mul_assoc (OF.ofNat b.denNat) (OF.inv (OF.ofNat a.denNat)) _,
          ← OF.mul_assoc (ofIntK OF a.num) (OF.ofNat b.denNat) _,
          ← OF.mul_assoc]
    _ = OF.mul (OF.mul (OF.mul (ofIntK OF b.num) (OF.ofNat a.denNat)) (OF.inv (OF.ofNat a.denNat)))
               (OF.inv (OF.ofNat b.denNat)) := by rw [heq]
    _ = OF.mul (ofIntK OF b.num) (OF.inv (OF.ofNat b.denNat)) := by
      rw [OF.mul_assoc (ofIntK OF b.num) (OF.ofNat a.denNat) _,
          OF.mul_inv_cancel _ ha_nz, OF.mul_one]

def evalQ : RatQ → F :=
  Quotient.lift (evalRawRat OF) (fun _ _ h => evalRawRat_resp OF h)

theorem evalQ_zero : evalQ OF zero = OF.zero := by
  change evalRawRat OF RawRat.zero = OF.zero
  dsimp only [evalRawRat, RawRat.zero]; rw [ofIntK_zero, OF.zero_mul]

theorem evalQ_one : evalQ OF one = OF.one := by
  change evalRawRat OF RawRat.one = OF.one
  dsimp only [evalRawRat, RawRat.one, RawRat.denNat]
  rw [ofIntK_one, OF.one_mul]
  have h1 : OF.ofNat 1 = OF.one := OF.zero_add OF.one
  rw [h1]
  have h := OF.mul_inv_cancel OF.one OF.zero_ne_one.symm
  rwa [OF.one_mul] at h

theorem evalQ_neg (x : RatQ) : evalQ OF (neg x) = OF.neg (evalQ OF x) := by
  refine Quotient.inductionOn x (fun a => ?_)
  change evalRawRat OF (RawRat.neg a) = OF.neg (evalRawRat OF a)
  dsimp only [evalRawRat, RawRat.neg, RawRat.denNat]
  rw [ofIntK_neg, OF.neg_mul]

theorem evalQ_add (x y : RatQ) : evalQ OF (add x y) = OF.add (evalQ OF x) (evalQ OF y) := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  change evalQ OF (add (mk a) (mk b)) = _
  rw [add_raw_eq]
  change evalRawRat OF ⟨a.num * b.denInt + b.num * a.denInt, a.denNat * b.denNat - 1⟩ =
         OF.add (evalRawRat OF a) (evalRawRat OF b)
  dsimp only [evalRawRat]
  have hden : (⟨a.num * b.denInt + b.num * a.denInt, a.denNat * b.denNat - 1⟩ : RawRat).denNat =
              a.denNat * b.denNat := by
    dsimp only [RawRat.denNat]
    have h1 : 1 ≤ (a.denPred + 1) * (b.denPred + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    exact Nat.sub_add_cancel h1
  have hda := ofNat_den_ne_zero OF a
  have hdb := ofNat_den_ne_zero OF b
  have hdab : OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat) ≠ OF.zero := by
    intro h0
    have := congrArg (OF.mul · (OF.inv (OF.ofNat b.denNat))) h0
    dsimp only at this
    rw [OF.mul_assoc, OF.mul_inv_cancel _ hdb, OF.mul_one, OF.zero_mul] at this
    exact hda this
  have hinv_mul : OF.inv (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat)) =
                  OF.mul (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat)) := by
    have h := OF.mul_inv_cancel (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat)) hdab
    have hR : OF.mul (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat))
                     (OF.mul (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat))) = OF.one := by
      rw [OF.mul_assoc (OF.ofNat a.denNat) (OF.ofNat b.denNat) _,
          ← OF.mul_assoc (OF.ofNat b.denNat) (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat)),
          OF.mul_comm (OF.ofNat b.denNat) (OF.inv (OF.ofNat a.denNat)),
          OF.mul_assoc (OF.inv (OF.ofNat a.denNat)) (OF.ofNat b.denNat) (OF.inv (OF.ofNat b.denNat)),
          OF.mul_inv_cancel _ hdb, OF.mul_one, OF.mul_inv_cancel _ hda]
    have hdiff := calc OF.inv (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat))
      _ = OF.mul (OF.inv (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat))) OF.one := (OF.mul_one _).symm
      _ = OF.mul (OF.inv (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat)))
                 (OF.mul (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat))
                         (OF.mul (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat)))) := by rw [← hR]
      _ = OF.mul (OF.mul (OF.inv (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat)))
                         (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat)))
                 (OF.mul (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat))) := by rw [← OF.mul_assoc]
      _ = OF.mul OF.one (OF.mul (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat))) := by
        rw [OF.mul_comm (OF.inv (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat))), h]
      _ = OF.mul (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat)) := OF.one_mul _
    exact hdiff
  have hda' : ofIntK OF a.denInt = OF.ofNat a.denNat := ofIntK_ofNat OF a.denNat
  have hdb' : ofIntK OF b.denInt = OF.ofNat b.denNat := ofIntK_ofNat OF b.denNat
  rw [hden, OF.ofNat_mul, hinv_mul, ofIntK_add, ofIntK_mul, ofIntK_mul,
      hda', hdb', OF.right_distrib]
  congr 1
  · rw [OF.mul_assoc (ofIntK OF a.num) (OF.ofNat b.denNat) _,
        ← OF.mul_assoc (OF.ofNat b.denNat) (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat)),
        OF.mul_comm (OF.ofNat b.denNat) (OF.inv (OF.ofNat a.denNat)),
        OF.mul_assoc (OF.inv (OF.ofNat a.denNat)) (OF.ofNat b.denNat) _,
        OF.mul_inv_cancel _ hdb, OF.mul_one]
  · rw [OF.mul_assoc (ofIntK OF b.num) (OF.ofNat a.denNat) _,
        ← OF.mul_assoc (OF.ofNat a.denNat) (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat)),
        OF.mul_inv_cancel _ hda, OF.one_mul]

theorem evalQ_mul (x y : RatQ) : evalQ OF (mul x y) = OF.mul (evalQ OF x) (evalQ OF y) := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  change evalQ OF (mul (mk a) (mk b)) = _
  rw [mul_raw_eq]
  change evalRawRat OF ⟨a.num * b.num, a.denNat * b.denNat - 1⟩ =
         OF.mul (evalRawRat OF a) (evalRawRat OF b)
  dsimp only [evalRawRat]
  have hden : (⟨a.num * b.num, a.denNat * b.denNat - 1⟩ : RawRat).denNat = a.denNat * b.denNat := by
    dsimp only [RawRat.denNat]
    have h1 : 1 ≤ (a.denPred + 1) * (b.denPred + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    exact Nat.sub_add_cancel h1
  have hda := ofNat_den_ne_zero OF a
  have hdb := ofNat_den_ne_zero OF b
  have hdab : OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat) ≠ OF.zero := by
    intro h0
    have := congrArg (OF.mul · (OF.inv (OF.ofNat b.denNat))) h0
    dsimp only at this
    rw [OF.mul_assoc, OF.mul_inv_cancel _ hdb, OF.mul_one, OF.zero_mul] at this
    exact hda this
  have hinv_mul : OF.inv (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat)) =
                  OF.mul (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat)) := by
    have h := OF.mul_inv_cancel (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat)) hdab
    have hR : OF.mul (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat))
                     (OF.mul (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat))) = OF.one := by
      rw [OF.mul_assoc (OF.ofNat a.denNat) (OF.ofNat b.denNat) _,
          ← OF.mul_assoc (OF.ofNat b.denNat) (OF.inv (OF.ofNat a.denNat)) _,
          OF.mul_comm (OF.ofNat b.denNat) (OF.inv (OF.ofNat a.denNat)),
          OF.mul_assoc (OF.inv (OF.ofNat a.denNat)) (OF.ofNat b.denNat) _,
          OF.mul_inv_cancel _ hdb, OF.mul_one, OF.mul_inv_cancel _ hda]
    have hdiff := calc OF.inv (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat))
      _ = OF.mul (OF.inv (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat))) OF.one := (OF.mul_one _).symm
      _ = OF.mul (OF.inv (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat)))
                 (OF.mul (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat))
                         (OF.mul (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat)))) := by rw [← hR]
      _ = OF.mul (OF.mul (OF.inv (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat)))
                         (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat)))
                 (OF.mul (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat))) := by rw [← OF.mul_assoc]
      _ = OF.mul OF.one (OF.mul (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat))) := by
        rw [OF.mul_comm (OF.inv (OF.mul (OF.ofNat a.denNat) (OF.ofNat b.denNat))), h]
      _ = OF.mul (OF.inv (OF.ofNat a.denNat)) (OF.inv (OF.ofNat b.denNat)) := OF.one_mul _
    exact hdiff
  rw [hden, OF.ofNat_mul, hinv_mul, ofIntK_mul]
  rw [OF.mul_assoc (ofIntK OF a.num) (ofIntK OF b.num) _,
      ← OF.mul_assoc (ofIntK OF b.num) (OF.inv (OF.ofNat a.denNat)) _,
      OF.mul_comm (ofIntK OF b.num) (OF.inv (OF.ofNat a.denNat)),
      OF.mul_assoc (OF.inv (OF.ofNat a.denNat)) (ofIntK OF b.num) _,
      ← OF.mul_assoc (ofIntK OF a.num) (OF.inv (OF.ofNat a.denNat)) _]

theorem evalQ_ofNat (n : Nat) : evalQ OF (QSpec.ofNat n) = OF.ofNat n := by
  induction n with
  | zero => exact evalQ_zero OF
  | succ n' ih =>
    simp only [OrderedFieldSpec.ofNat]
    change evalQ OF (add (QSpec.ofNat n') one) = _
    rw [evalQ_add, ih, evalQ_one]

theorem evalQ_nonneg_iff (x : RatQ) : OF.nonneg (evalQ OF x) ↔ QSpec.nonneg x := by
  refine Quotient.inductionOn x (fun a => ?_)
  change OF.nonneg (evalRawRat OF a) ↔ 0 ≤ a.num
  dsimp only [evalRawRat]
  have hd_pos : OF.pos (OF.ofNat a.denNat) := OF.ofNat_pos (by dsimp only [RawRat.denNat]; omega)
  have hd_inv_pos : OF.pos (OF.inv (OF.ofNat a.denNat)) := by
    apply OF.pos_of_mul_pos_of_pos (b := OF.ofNat a.denNat)
    · rw [OF.mul_comm, OF.mul_inv_cancel _ (OF.pos_iff _ |>.mp hd_pos).2, OF.pos_iff]
      exact ⟨OF.nonneg_one, OF.zero_ne_one.symm⟩
    · exact hd_pos
  constructor
  · intro hnn
    rw [← ofIntK_nonneg_iff OF]
    by_cases h0 : OF.mul (ofIntK OF a.num) (OF.inv (OF.ofNat a.denNat)) = OF.zero
    · have hmul := congrArg (OF.mul · (OF.ofNat a.denNat)) h0
      dsimp only at hmul
      rw [OF.mul_assoc, OF.mul_comm (OF.inv _), OF.mul_inv_cancel _ (OF.pos_iff _ |>.mp hd_pos).2,
          OF.mul_one, OF.zero_mul] at hmul
      rw [hmul]; exact OF.nonneg_zero
    · exact (OF.pos_iff _ |>.mp (OF.pos_of_mul_pos_of_pos (OF.pos_iff _ |>.mpr ⟨hnn, h0⟩) hd_inv_pos)).1
  · intro h
    rw [← ofIntK_nonneg_iff OF] at h
    exact OF.nonneg_mul _ _ h (OF.pos_iff _ |>.mp hd_inv_pos).1

theorem evalQ_pos_iff (x : RatQ) : OF.pos (evalQ OF x) ↔ QSpec.pos x := by
  rw [OF.pos_iff, QSpec.pos_iff, evalQ_nonneg_iff]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, fun h0 => h2 (by change x = zero at h0; rw [h0, evalQ_zero])⟩
  · intro ⟨h1, h2⟩
    refine ⟨h1, fun h0 => h2 ?_⟩
    cases QSpec.nonneg_total x with
    | inl _ =>
      have hn : QSpec.nonneg (QSpec.neg x) := by
        rw [← evalQ_nonneg_iff OF]; change OF.nonneg (evalQ OF (neg x))
        rw [evalQ_neg, h0, OF.neg_zero]; exact OF.nonneg_zero
      exact QSpec.nonneg_antisymm x h1 hn
    | inr hn => exact QSpec.nonneg_antisymm x h1 hn

theorem evalQ_le_iff (x y : RatQ) : OF.le (evalQ OF x) (evalQ OF y) ↔ QSpec.le x y := by
  dsimp only [OrderedFieldSpec.le, CommRingSpec.sub]
  change OF.nonneg (OF.add (evalQ OF y) (OF.neg (evalQ OF x))) ↔ QSpec.nonneg (QSpec.add y (QSpec.neg x))
  rw [← evalQ_neg OF x, ← evalQ_add OF y (neg x), evalQ_nonneg_iff]; rfl

end EvalOF

end RatQ

structure RawQuad where
  re : RawRat
  im : RawRat
  deriving Repr, DecidableEq

namespace RawQuad

def zero : RawQuad := ⟨RawRat.zero, RawRat.zero⟩
def one : RawQuad := ⟨RawRat.one, RawRat.zero⟩

def eqBool (a b : RawQuad) : Bool :=
  a.re.eqBool b.re && a.im.eqBool b.im

def add (a b : RawQuad) : RawQuad :=
  ⟨RawRat.add a.re b.re, RawRat.add a.im b.im⟩

def neg (a : RawQuad) : RawQuad :=
  ⟨RawRat.neg a.re, RawRat.neg a.im⟩

def sub (a b : RawQuad) : RawQuad :=
  ⟨RawRat.sub a.re b.re, RawRat.sub a.im b.im⟩

def mul (m : Nat) (a b : RawQuad) : RawQuad :=
  let mRat := RawRat.ofInt (Int.ofNat m)
  ⟨RawRat.add (RawRat.mul a.re b.re) (RawRat.mul mRat (RawRat.mul a.im b.im)),
   RawRat.add (RawRat.mul a.re b.im) (RawRat.mul a.im b.re)⟩

def posBool (m : Nat) (a : RawQuad) : Bool :=
  let xr := a.re
  let yr := a.im
  if (xr.num == 0) && (yr.num == 0) then false
  else if decide (0 ≤ xr.num) && decide (0 ≤ yr.num) then true
  else if decide (xr.num ≤ 0) && decide (yr.num ≤ 0) then false
  else if decide (0 < xr.num) && decide (yr.num < 0) then
    decide ((Int.ofNat m) * (yr.num * yr.num) * (xr.denInt * xr.denInt) <
            (xr.num * xr.num) * (yr.denInt * yr.denInt))
  else
    decide ((xr.num * xr.num) * (yr.denInt * yr.denInt) <
            (Int.ofNat m) * (yr.num * yr.num) * (xr.denInt * xr.denInt))

def nonnegBool (m : Nat) (a : RawQuad) : Bool :=
  ((a.re.num == 0) && (a.im.num == 0)) || posBool m a

def evalQuad {F : Type} (OF : OrderedFieldSpec F) (rho : F) (a : RawQuad) : F :=
  OF.add (RatQ.evalQ OF (RatQ.mk a.re))
         (OF.mul (RatQ.evalQ OF (RatQ.mk a.im)) rho)

theorem evalQuad_zero {F : Type} (OF : OrderedFieldSpec F) (rho : F) :
    evalQuad OF rho zero = OF.zero := by
  dsimp only [evalQuad, zero]
  change OF.add (RatQ.evalQ OF RatQ.zero) (OF.mul (RatQ.evalQ OF RatQ.zero) rho) = OF.zero
  rw [RatQ.evalQ_zero, OF.zero_mul, OF.zero_add]

theorem evalQuad_one {F : Type} (OF : OrderedFieldSpec F) (rho : F) :
    evalQuad OF rho one = OF.one := by
  dsimp only [evalQuad, one]
  change OF.add (RatQ.evalQ OF RatQ.one) (OF.mul (RatQ.evalQ OF RatQ.zero) rho) = OF.one
  rw [RatQ.evalQ_one, RatQ.evalQ_zero, OF.zero_mul, OF.add_zero]

theorem evalQuad_eq {F : Type} (OF : OrderedFieldSpec F) (rho : F) {a b : RawQuad}
    (h : eqBool a b = true) : evalQuad OF rho a = evalQuad OF rho b := by
  dsimp only [eqBool] at h
  have h1 := RawRat.eqBool_sound (Bool.and_eq_true _ _ |>.mp h).1
  have h2 := RawRat.eqBool_sound (Bool.and_eq_true _ _ |>.mp h).2
  dsimp only [evalQuad]
  rw [RatQ.eq_iff_eqv a.re b.re |>.mpr h1, RatQ.eq_iff_eqv a.im b.im |>.mpr h2]

theorem evalQuad_add {F : Type} (OF : OrderedFieldSpec F) (rho : F) (a b : RawQuad) :
    evalQuad OF rho (add a b) = OF.add (evalQuad OF rho a) (evalQuad OF rho b) := by
  dsimp only [evalQuad, add]
  rw [RatQ.mk_add, RatQ.mk_add, RatQ.evalQ_add, RatQ.evalQ_add, OF.right_distrib]
  let ar := RatQ.evalQ OF (RatQ.mk a.re)
  let br := RatQ.evalQ OF (RatQ.mk b.re)
  let air := OF.mul (RatQ.evalQ OF (RatQ.mk a.im)) rho
  let bir := OF.mul (RatQ.evalQ OF (RatQ.mk b.im)) rho
  change OF.add (OF.add ar br) (OF.add air bir) = OF.add (OF.add ar air) (OF.add br bir)
  rw [OF.add_assoc ar br (OF.add air bir), ← OF.add_assoc br air bir,
      OF.add_comm br air, OF.add_assoc air br bir, ← OF.add_assoc ar air (OF.add br bir)]

theorem evalQuad_neg {F : Type} (OF : OrderedFieldSpec F) (rho : F) (a : RawQuad) :
    evalQuad OF rho (neg a) = OF.neg (evalQuad OF rho a) := by
  dsimp only [evalQuad, neg]
  rw [RatQ.mk_neg, RatQ.mk_neg, RatQ.evalQ_neg, RatQ.evalQ_neg, OF.neg_mul, OF.neg_add]

theorem evalQuad_mul {F : Type} (OF : OrderedFieldSpec F) {m : Nat} {rho : F}
    (hrho : OF.mul rho rho = OF.ofNat m) (a b : RawQuad) :
    evalQuad OF rho (mul m a b) = OF.mul (evalQuad OF rho a) (evalQuad OF rho b) := by
  dsimp only [evalQuad, mul]
  rw [RatQ.mk_add, RatQ.mk_add, RatQ.mk_mul, RatQ.mk_mul, RatQ.mk_mul, RatQ.mk_mul, RatQ.mk_mul,
      RatQ.evalQ_add, RatQ.evalQ_add, RatQ.evalQ_mul, RatQ.evalQ_mul, RatQ.evalQ_mul,
      RatQ.evalQ_mul, RatQ.evalQ_mul]
  have hmQ : RatQ.evalQ OF (RatQ.mk (RawRat.ofInt (Int.ofNat m))) = OF.ofNat m := by
    have hNat : RatQ.QSpec.ofNat m = RatQ.mk (RawRat.ofInt (Int.ofNat m)) := RatQ.ofNat_eq m
    rw [← hNat]; exact RatQ.evalQ_ofNat OF m
  rw [hmQ]
  let ar := RatQ.evalQ OF (RatQ.mk a.re)
  let ai := RatQ.evalQ OF (RatQ.mk a.im)
  let br := RatQ.evalQ OF (RatQ.mk b.re)
  let bi := RatQ.evalQ OF (RatQ.mk b.im)
  have h1 : OF.mul (OF.add (OF.mul ar bi) (OF.mul ai br)) rho =
            OF.add (OF.mul ar (OF.mul bi rho)) (OF.mul (OF.mul ai rho) br) := by
    rw [OF.right_distrib, OF.mul_assoc ar bi rho,
        OF.mul_assoc ai br rho, OF.mul_comm br rho, ← OF.mul_assoc ai rho br]
  have h2 : OF.mul (OF.ofNat m) (OF.mul ai bi) = OF.mul (OF.mul ai rho) (OF.mul bi rho) := by
    rw [← hrho, OF.mul_assoc ai rho (OF.mul bi rho),
        ← OF.mul_assoc rho bi rho, OF.mul_comm rho bi, OF.mul_assoc bi rho rho,
        ← OF.mul_assoc ai bi (OF.mul rho rho), OF.mul_comm (OF.mul ai bi) (OF.mul rho rho)]
  change OF.add (OF.add (OF.mul ar br) (OF.mul (OF.ofNat m) (OF.mul ai bi)))
                (OF.mul (OF.add (OF.mul ar bi) (OF.mul ai br)) rho) =
         OF.mul (OF.add ar (OF.mul ai rho)) (OF.add br (OF.mul bi rho))
  rw [h1, h2, OF.left_distrib, OF.right_distrib, OF.right_distrib]
  calc OF.add (OF.add (OF.mul ar br) (OF.mul (OF.mul ai rho) (OF.mul bi rho)))
              (OF.add (OF.mul ar (OF.mul bi rho)) (OF.mul (OF.mul ai rho) br))
    _ = OF.add (OF.mul ar br) (OF.add (OF.mul (OF.mul ai rho) (OF.mul bi rho))
          (OF.add (OF.mul (OF.mul ai rho) br) (OF.mul ar (OF.mul bi rho)))) := by
      rw [OF.add_assoc (OF.mul ar br), OF.add_comm (OF.mul ar (OF.mul bi rho))]
    _ = OF.add (OF.mul ar br) (OF.add (OF.mul (OF.mul ai rho) br)
          (OF.add (OF.mul ar (OF.mul bi rho)) (OF.mul (OF.mul ai rho) (OF.mul bi rho)))) := by
      rw [OF.add_comm (OF.mul (OF.mul ai rho) (OF.mul bi rho)), OF.add_assoc (OF.mul (OF.mul ai rho) br)]
    _ = OF.add (OF.add (OF.mul ar br) (OF.mul (OF.mul ai rho) br))
               (OF.add (OF.mul ar (OF.mul bi rho)) (OF.mul (OF.mul ai rho) (OF.mul bi rho))) := by
      rw [← OF.add_assoc]

theorem posBool_sound {F : Type} (OF : OrderedFieldSpec F) {m : Nat} (hm : m ≥ 1) {rho : F}
    (hrho_nn : OF.nonneg rho) (hrho_sq : OF.mul rho rho = OF.ofNat m)
    {a : RawQuad} (hpos : posBool m a = true) :
    OF.pos (evalQuad OF rho a) := by
  have hrho_pos : OF.pos rho := by
    rw [OF.pos_iff]
    refine ⟨hrho_nn, fun h0 => ?_⟩
    rw [h0, OF.mul_zero] at hrho_sq
    exact (OF.pos_iff _ |>.mp (OF.ofNat_pos hm)).2 hrho_sq.symm
  let x := RatQ.evalQ OF (RatQ.mk a.re)
  let y := RatQ.evalQ OF (RatQ.mk a.im)
  have hx_nn_iff : OF.nonneg x ↔ 0 ≤ a.re.num := by
    change OF.nonneg (RatQ.evalQ OF (RatQ.mk a.re)) ↔ _; rw [RatQ.evalQ_nonneg_iff]; rfl
  have hy_nn_iff : OF.nonneg y ↔ 0 ≤ a.im.num := by
    change OF.nonneg (RatQ.evalQ OF (RatQ.mk a.im)) ↔ _; rw [RatQ.evalQ_nonneg_iff]; rfl
  have hx_pos_iff : OF.pos x ↔ 0 < a.re.num := by
    change OF.pos (RatQ.evalQ OF (RatQ.mk a.re)) ↔ _; rw [RatQ.evalQ_pos_iff]
    constructor
    · intro hp; have hp' := (RatQ.QSpec.pos_iff (RatQ.mk a.re)).mp hp
      have hnn : 0 ≤ a.re.num := hp'.1
      have hnz : a.re.num ≠ 0 := fun h0 => hp'.2 (Quotient.sound (by
        change RawRat.eqv a.re RawRat.zero
        dsimp only [RawRat.eqv, RawRat.zero]; rw [h0, Int.zero_mul, Int.zero_mul]))
      omega
    · intro hgt; exact RatQ.posBool_sound (decide_eq_true hgt)
  have hy_pos_iff : OF.pos y ↔ 0 < a.im.num := by
    change OF.pos (RatQ.evalQ OF (RatQ.mk a.im)) ↔ _; rw [RatQ.evalQ_pos_iff]
    constructor
    · intro hp; have hp' := (RatQ.QSpec.pos_iff (RatQ.mk a.im)).mp hp
      have hnn : 0 ≤ a.im.num := hp'.1
      have hnz : a.im.num ≠ 0 := fun h0 => hp'.2 (Quotient.sound (by
        change RawRat.eqv a.im RawRat.zero
        dsimp only [RawRat.eqv, RawRat.zero]; rw [h0, Int.zero_mul, Int.zero_mul]))
      omega
    · intro hgt; exact RatQ.posBool_sound (decide_eq_true hgt)
  unfold posBool at hpos
  dsimp only at hpos
  by_cases hboth0 : (a.re.num == 0 && a.im.num == 0) = true
  · rw [if_pos hboth0] at hpos; contradiction
  · rw [if_neg hboth0] at hpos
    by_cases hnn2 : (decide (0 ≤ a.re.num) && decide (0 ≤ a.im.num)) = true
    · have hxn : 0 ≤ a.re.num := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hnn2).1
      have hyn : 0 ≤ a.im.num := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hnn2).2
      have hnz : a.re.num ≠ 0 ∨ a.im.num ≠ 0 :=
        Classical.byContradiction (fun hcon => by
          have hx0 : a.re.num = 0 := Classical.byContradiction (fun hx => hcon (Or.inl hx))
          have hy0 : a.im.num = 0 := Classical.byContradiction (fun hy => hcon (Or.inr hy))
          apply hboth0
          rw [beq_iff_eq.mpr hx0, beq_iff_eq.mpr hy0]; rfl)
      cases hnz with
      | inl hxn0 =>
        have hxp : OF.pos x := hx_pos_iff.mpr (by omega)
        have hyr : OF.nonneg (OF.mul y rho) := OF.nonneg_mul _ _ (hy_nn_iff.mpr hyn) hrho_nn
        exact OF.add_pos_nonneg hxp hyr
      | inr hyn0 =>
        have hyp : OF.pos (OF.mul y rho) := OF.pos_mul_pos (hy_pos_iff.mpr (by omega)) hrho_pos
        change OF.pos (OF.add x (OF.mul y rho))
        rw [OF.add_comm]
        exact OF.add_pos_nonneg hyp (hx_nn_iff.mpr hxn)
    · rw [if_neg hnn2] at hpos
      by_cases hnp2 : (decide (a.re.num ≤ 0) && decide (a.im.num ≤ 0)) = true
      · rw [if_pos hnp2] at hpos; contradiction
      · rw [if_neg hnp2] at hpos
        by_cases hcase3 : (decide (0 < a.re.num) && decide (a.im.num < 0)) = true
        · rw [if_pos hcase3] at hpos
          have hx_gt : 0 < a.re.num := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcase3).1
          have hy_lt : a.im.num < 0 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcase3).2
          have hltI : (Int.ofNat m) * (a.im.num * a.im.num) * (a.re.denInt * a.re.denInt) <
                      (a.re.num * a.re.num) * (a.im.denInt * a.im.denInt) := of_decide_eq_true hpos
          have hsqQ : RatQ.QSpec.pos (RatQ.add (RatQ.mul (RatQ.mk a.re) (RatQ.mk a.re))
                        (RatQ.neg (RatQ.mul (RatQ.QSpec.ofNat m) (RatQ.mul (RatQ.mk a.im) (RatQ.mk a.im))))) := by
            have hNat : RatQ.QSpec.ofNat m = RatQ.mk (RawRat.ofInt (Int.ofNat m)) := RatQ.ofNat_eq m
            rw [hNat, RatQ.mul_raw_eq a.im a.im, RatQ.mul_raw_eq a.re a.re,
                RatQ.mul_raw_eq (RawRat.ofInt (Int.ofNat m)) _, ← RatQ.mk_neg, RatQ.add_raw_eq]
            apply RatQ.posBool_sound
            apply decide_eq_true
            have hx_d : (RawRat.mk (a.re.num * a.re.num) (a.re.denNat * a.re.denNat - 1)).denInt =
                        a.re.denInt * a.re.denInt :=
              RawRat.prod_denInt _ a.re a.re
            have hy2 : ({ num := a.im.num * a.im.num, denPred := a.im.denNat * a.im.denNat - 1 } : RawRat).denNat =
                       a.im.denNat * a.im.denNat := by
              dsimp only [RawRat.denNat]
              exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a.im.denPred) (Nat.succ_pos a.im.denPred))
            have hy_d : ({ num := (RawRat.ofInt (Int.ofNat m)).num * ({ num := a.im.num * a.im.num, denPred := a.im.denNat * a.im.denNat - 1 } : RawRat).num,
                           denPred := (RawRat.ofInt (Int.ofNat m)).denNat * ({ num := a.im.num * a.im.num, denPred := a.im.denNat * a.im.denNat - 1 } : RawRat).denNat - 1 } : RawRat).neg.denInt =
                        a.im.denInt * a.im.denInt := by
              have hm1 : (RawRat.ofInt (Int.ofNat m)).denNat = 1 := rfl
              dsimp only [RawRat.neg]
              rw [hm1, Nat.one_mul, hy2]
              exact RawRat.prod_denInt _ a.im a.im
            change 0 < (a.re.num * a.re.num * _ + -(Int.ofNat m * (a.im.num * a.im.num)) * _)
            rw [hy_d, hx_d, Int.neg_mul]; omega
          have hsqOF : OF.lt (OF.mul (OF.mul (OF.neg y) rho) (OF.mul (OF.neg y) rho)) (OF.mul x x) := by
            have hl : OF.mul (OF.mul (OF.neg y) rho) (OF.mul (OF.neg y) rho) =
                      OF.mul (OF.ofNat m) (OF.mul y y) := by
              have hny : OF.mul (OF.neg y) rho = OF.neg (OF.mul y rho) := OF.neg_mul y rho
              rw [hny, OF.neg_mul, OF.mul_neg, OF.neg_neg,
                  OF.mul_assoc y rho (OF.mul y rho), ← OF.mul_assoc rho y rho,
                  OF.mul_comm rho y, OF.mul_assoc y rho rho, hrho_sq,
                  ← OF.mul_assoc y y (OF.ofNat m), OF.mul_comm (OF.mul y y) (OF.ofNat m)]
            rw [hl]
            have hQdiff : OF.pos (OF.sub (OF.mul x x) (OF.mul (OF.ofNat m) (OF.mul y y))) := by
              have hP := (RatQ.evalQ_pos_iff OF _).mpr hsqQ
              rw [RatQ.evalQ_add, RatQ.evalQ_neg, RatQ.evalQ_mul, RatQ.evalQ_mul,
                  RatQ.evalQ_mul, RatQ.evalQ_ofNat] at hP
              exact hP
            exact (OF.lt_iff_pos_sub _ _).mpr hQdiff
          have hy_neg_nn : OF.nonneg (OF.neg y) := by
            change OF.nonneg (OF.neg (RatQ.evalQ OF (RatQ.mk a.im)))
            rw [← RatQ.evalQ_neg OF (RatQ.mk a.im), RatQ.evalQ_nonneg_iff, ← RatQ.mk_neg]
            change 0 ≤ (-a.im.num); omega
          have hlt := OF.lt_of_sq_lt_sq_of_nonneg (OF.nonneg_mul _ _ hy_neg_nn hrho_nn) (hx_nn_iff.mpr (by omega)) hsqOF
          rw [OF.lt_iff_pos_sub] at hlt
          dsimp only [CommRingSpec.sub] at hlt
          rwa [OF.neg_mul, OF.neg_neg] at hlt
        · rw [if_neg hcase3] at hpos
          have hx_le : a.re.num ≤ 0 :=
            Classical.byContradiction (fun hlt => by
              have hlt' : 0 < a.re.num := by omega
              have hy_gt_not : ¬ (0 ≤ a.im.num) := fun hy0 =>
                hnn2 (by rw [decide_eq_true (by omega), decide_eq_true hy0]; rfl)
              apply hcase3; rw [decide_eq_true hlt', decide_eq_true (by omega)]; rfl)
          have hy_gt : 0 < a.im.num :=
            Classical.byContradiction (fun hle => by
              apply hnp2; rw [decide_eq_true hx_le, decide_eq_true (by omega)]; rfl)
          have hltI : (a.re.num * a.re.num) * (a.im.denInt * a.im.denInt) <
                      (Int.ofNat m) * (a.im.num * a.im.num) * (a.re.denInt * a.re.denInt) := of_decide_eq_true hpos
          have hsqQ : RatQ.QSpec.pos (RatQ.add (RatQ.mul (RatQ.QSpec.ofNat m) (RatQ.mul (RatQ.mk a.im) (RatQ.mk a.im)))
                        (RatQ.neg (RatQ.mul (RatQ.mk a.re) (RatQ.mk a.re)))) := by
            have hNat : RatQ.QSpec.ofNat m = RatQ.mk (RawRat.ofInt (Int.ofNat m)) := RatQ.ofNat_eq m
            rw [hNat, RatQ.mul_raw_eq a.im a.im, RatQ.mul_raw_eq a.re a.re,
                RatQ.mul_raw_eq (RawRat.ofInt (Int.ofNat m)) _, ← RatQ.mk_neg, RatQ.add_raw_eq]
            apply RatQ.posBool_sound
            apply decide_eq_true
            have hx_d : ({ num := a.re.num * a.re.num, denPred := a.re.denNat * a.re.denNat - 1 } : RawRat).neg.denInt =
                        a.re.denInt * a.re.denInt := by
              dsimp only [RawRat.neg]; exact RawRat.prod_denInt _ a.re a.re
            have hy2 : ({ num := a.im.num * a.im.num, denPred := a.im.denNat * a.im.denNat - 1 } : RawRat).denNat =
                       a.im.denNat * a.im.denNat := by
              dsimp only [RawRat.denNat]
              exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a.im.denPred) (Nat.succ_pos a.im.denPred))
            have hy_d : ({ num := (RawRat.ofInt (Int.ofNat m)).num * ({ num := a.im.num * a.im.num, denPred := a.im.denNat * a.im.denNat - 1 } : RawRat).num,
                           denPred := (RawRat.ofInt (Int.ofNat m)).denNat * ({ num := a.im.num * a.im.num, denPred := a.im.denNat * a.im.denNat - 1 } : RawRat).denNat - 1 } : RawRat).denInt =
                        a.im.denInt * a.im.denInt := by
              have hm1 : (RawRat.ofInt (Int.ofNat m)).denNat = 1 := rfl
              rw [hm1, Nat.one_mul, hy2]
              exact RawRat.prod_denInt _ a.im a.im
            change 0 < (Int.ofNat m * (a.im.num * a.im.num) * _ + -(a.re.num * a.re.num) * _)
            rw [hy_d, hx_d, Int.neg_mul]; omega
          have hsqOF : OF.lt (OF.mul (OF.neg x) (OF.neg x)) (OF.mul (OF.mul y rho) (OF.mul y rho)) := by
            have hr : OF.mul (OF.mul y rho) (OF.mul y rho) = OF.mul (OF.ofNat m) (OF.mul y y) := by
              rw [OF.mul_assoc y rho (OF.mul y rho), ← OF.mul_assoc rho y rho,
                  OF.mul_comm rho y, OF.mul_assoc y rho rho, hrho_sq,
                  ← OF.mul_assoc y y (OF.ofNat m), OF.mul_comm (OF.mul y y) (OF.ofNat m)]
            have hl : OF.mul (OF.neg x) (OF.neg x) = OF.mul x x := by
              rw [OF.neg_mul, OF.mul_neg, OF.neg_neg]
            rw [hl, hr]
            have hQdiff : OF.pos (OF.sub (OF.mul (OF.ofNat m) (OF.mul y y)) (OF.mul x x)) := by
              have hP := (RatQ.evalQ_pos_iff OF _).mpr hsqQ
              rw [RatQ.evalQ_add, RatQ.evalQ_neg, RatQ.evalQ_mul, RatQ.evalQ_mul,
                  RatQ.evalQ_mul, RatQ.evalQ_ofNat] at hP
              exact hP
            exact (OF.lt_iff_pos_sub _ _).mpr hQdiff
          have hx_neg_nn : OF.nonneg (OF.neg x) := by
            change OF.nonneg (OF.neg (RatQ.evalQ OF (RatQ.mk a.re)))
            rw [← RatQ.evalQ_neg OF (RatQ.mk a.re), RatQ.evalQ_nonneg_iff, ← RatQ.mk_neg]
            change 0 ≤ (-a.re.num); omega
          have hlt := OF.lt_of_sq_lt_sq_of_nonneg hx_neg_nn (OF.nonneg_mul _ _ (hy_nn_iff.mpr (by omega)) hrho_nn) hsqOF
          rw [OF.lt_iff_pos_sub] at hlt
          dsimp only [CommRingSpec.sub] at hlt
          rwa [OF.neg_neg, OF.add_comm] at hlt

theorem nonnegBool_sound {F : Type} (OF : OrderedFieldSpec F) {m : Nat} (hm : m ≥ 1) {rho : F}
    (hrho_nn : OF.nonneg rho) (hrho_sq : OF.mul rho rho = OF.ofNat m)
    {a : RawQuad} (hnn : nonnegBool m a = true) :
    OF.nonneg (evalQuad OF rho a) := by
  dsimp only [nonnegBool] at hnn
  cases Bool.or_eq_true _ _ |>.mp hnn with
  | inl h0 =>
    have hx0 : a.re.num = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h0).1
    have hy0 : a.im.num = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h0).2
    have hrx : RatQ.mk a.re = RatQ.zero := Quotient.sound (by
      change RawRat.eqv a.re RawRat.zero
      dsimp only [RawRat.eqv, RawRat.zero]; rw [hx0, Int.zero_mul, Int.zero_mul])
    have hry : RatQ.mk a.im = RatQ.zero := Quotient.sound (by
      change RawRat.eqv a.im RawRat.zero
      dsimp only [RawRat.eqv, RawRat.zero]; rw [hy0, Int.zero_mul, Int.zero_mul])
    dsimp only [evalQuad]
    rw [hrx, hry, RatQ.evalQ_zero, OF.zero_mul, OF.zero_add]
    exact OF.nonneg_zero
  | inr hp => exact (OF.pos_iff _ |>.mp (posBool_sound OF hm hrho_nn hrho_sq hp)).1

theorem evalQuad_sub {F : Type} (OF : OrderedFieldSpec F) (rho : F) (a b : RawQuad) :
    evalQuad OF rho (sub a b) = OF.sub (evalQuad OF rho a) (evalQuad OF rho b) := by
  dsimp only [sub]
  have h : (⟨RawRat.sub a.re b.re, RawRat.sub a.im b.im⟩ : RawQuad) = add a (neg b) := rfl
  rw [h, evalQuad_add, evalQuad_neg]; rfl

def quadSum (m : Nat) : (n : Nat) → (Fin n → RawQuad) → RawQuad
  | 0, _ => zero
  | n' + 1, f => add (quadSum m n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (f ⟨n', Nat.lt_succ_self n'⟩)

theorem evalQuad_quadSum {F : Type} (OF : OrderedFieldSpec F) (m : Nat) (rho : F) :
    ∀ (n : Nat) (f : Fin n → RawQuad),
      evalQuad OF rho (quadSum m n f) = OF.finSum n (fun k => evalQuad OF rho (f k))
  | 0, _ => evalQuad_zero OF rho
  | n' + 1, f => by
    simp only [quadSum, CommRingSpec.finSum]
    rw [evalQuad_add, evalQuad_quadSum OF m rho n' _]

end RawQuad

/-! ## 5. Exact `LDL^T` Positivity & Gram PSD Trace Inequality -/

def matInner {F : Type} (R : CommRingSpec F) {m : Nat} (A B : Mat F m m) : F :=
  R.finSum m (fun i => R.finSum m (fun j => R.mul (A i j) (B i j)))

theorem matInner_zero_left {F : Type} (R : CommRingSpec F) {m : Nat} (B : Mat F m m) :
    matInner R (fun _ _ => R.zero) B = R.zero := by
  dsimp only [matInner]
  calc R.finSum m (fun i => R.finSum m (fun j => R.mul R.zero (B i j)))
    _ = R.finSum m (fun _ => R.zero) := by
      apply R.finSum_ext; intro i
      calc R.finSum m (fun j => R.mul R.zero (B i j))
        _ = R.finSum m (fun _ => R.zero) := R.finSum_ext (fun j => R.zero_mul (B i j))
        _ = R.zero := R.finSum_zero_fn m
    _ = R.zero := R.finSum_zero_fn m

theorem matInner_add_right {F : Type} (R : CommRingSpec F) {m : Nat} (A B C : Mat F m m) :
    matInner R A (fun i j => R.add (B i j) (C i j)) = R.add (matInner R A B) (matInner R A C) := by
  dsimp only [matInner]
  calc R.finSum m (fun i => R.finSum m (fun j => R.mul (A i j) (R.add (B i j) (C i j))))
    _ = R.finSum m (fun i => R.add (R.finSum m (fun j => R.mul (A i j) (B i j)))
                                   (R.finSum m (fun j => R.mul (A i j) (C i j)))) := by
      apply R.finSum_ext; intro i
      rw [← R.finSum_add]
      exact R.finSum_ext (fun j => R.left_distrib _ _ _)
    _ = R.add (R.finSum m (fun i => R.finSum m (fun j => R.mul (A i j) (B i j))))
              (R.finSum m (fun i => R.finSum m (fun j => R.mul (A i j) (C i j)))) :=
      R.finSum_add m _ _

theorem matInner_add_left {F : Type} (R : CommRingSpec F) {m : Nat} (A B C : Mat F m m) :
    matInner R (fun i j => R.add (A i j) (B i j)) C = R.add (matInner R A C) (matInner R B C) := by
  dsimp only [matInner]
  calc R.finSum m (fun i => R.finSum m (fun j => R.mul (R.add (A i j) (B i j)) (C i j)))
    _ = R.finSum m (fun i => R.add (R.finSum m (fun j => R.mul (A i j) (C i j)))
                                   (R.finSum m (fun j => R.mul (B i j) (C i j)))) := by
      apply R.finSum_ext; intro i
      rw [← R.finSum_add]
      exact R.finSum_ext (fun j => R.right_distrib _ _ _)
    _ = R.add (R.finSum m (fun i => R.finSum m (fun j => R.mul (A i j) (C i j))))
              (R.finSum m (fun i => R.finSum m (fun j => R.mul (B i j) (C i j)))) :=
      R.finSum_add m _ _

theorem matInner_smul_right {F : Type} (R : CommRingSpec F) {m : Nat}
    (c : F) (A B : Mat F m m) :
    matInner R A (fun i j => R.mul c (B i j)) = R.mul c (matInner R A B) := by
  dsimp only [matInner]
  rw [R.finSum_mul_left]
  apply R.finSum_ext; intro i
  rw [R.finSum_mul_left]
  apply R.finSum_ext; intro j
  rw [R.mul_comm c (R.mul (A i j) (B i j)), R.mul_assoc (A i j) (B i j) c, R.mul_comm (B i j) c]

theorem matInner_smul_left {F : Type} (R : CommRingSpec F) {m : Nat}
    (c : F) (A B : Mat F m m) :
    matInner R (fun i j => R.mul c (A i j)) B = R.mul c (matInner R A B) := by
  dsimp only [matInner]
  rw [R.finSum_mul_left]
  apply R.finSum_ext; intro i
  rw [R.finSum_mul_left]
  apply R.finSum_ext; intro j
  rw [R.mul_assoc c (A i j) (B i j)]

theorem matInner_finSum_right {F : Type} (R : CommRingSpec F) {m n : Nat}
    (A : Mat F m m) (f : Fin n → Mat F m m) :
    matInner R A (fun i j => R.finSum n (fun k => f k i j)) =
    R.finSum n (fun k => matInner R A (f k)) := by
  induction n with
  | zero =>
    dsimp only [matInner, CommRingSpec.finSum]
    calc R.finSum m (fun i => R.finSum m (fun j => R.mul (A i j) R.zero))
      _ = R.finSum m (fun _ => R.zero) :=
        R.finSum_ext (fun i => (R.finSum_ext (fun j => R.mul_zero (A i j))).trans (R.finSum_zero_fn m))
      _ = R.zero := R.finSum_zero_fn m
  | succ n' ih =>
    simp only [CommRingSpec.finSum]
    rw [matInner_add_right, ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)]

theorem matInner_finSum_left {F : Type} (R : CommRingSpec F) {m n : Nat}
    (f : Fin n → Mat F m m) (B : Mat F m m) :
    matInner R (fun i j => R.finSum n (fun k => f k i j)) B =
    R.finSum n (fun k => matInner R (f k) B) := by
  induction n with
  | zero => exact matInner_zero_left R B
  | succ n' ih =>
    simp only [CommRingSpec.finSum]
    rw [matInner_add_left, ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)]

def quadForm {F : Type} (R : CommRingSpec F) {m : Nat} (Z : Mat F m m) (v : Vec F m) : F :=
  R.finSum m (fun i => R.finSum m (fun j => R.mul (R.mul (v i) (Z i j)) (v j)))

def IsLdltDecomp {F : Type} (R : CommRingSpec F) {m : Nat}
    (Z L : Mat F m m) (D : Vec F m) : Prop :=
  ∀ i j : Fin m, Z i j = R.finSum m (fun k => R.mul (R.mul (L i k) (D k)) (L j k))

def IsUnitLowerTri {F : Type} (R : CommRingSpec F) {m : Nat} (L : Mat F m m) : Prop :=
  (∀ i : Fin m, L i i = R.one) ∧
  (∀ i j : Fin m, i.val < j.val → L i j = R.zero)

def IsGramPsd {F : Type} (R : CommRingSpec F) {m : Nat} (X : Mat F m m) : Prop :=
  ∃ (r : Nat) (U : Mat F r m), ∀ i j : Fin m, X i j = R.finSum r (fun t => R.mul (U t i) (U t j))

theorem ldlt_quadForm_nonneg {F : Type} (OF : OrderedFieldSpec F) {m : Nat}
    {Z L : Mat F m m} {D : Vec F m}
    (hD : ∀ k : Fin m, OF.nonneg (D k))
    (hLDLT : IsLdltDecomp OF.toCommRingSpec Z L D) :
    ∀ v : Vec F m, OF.nonneg (quadForm OF.toCommRingSpec Z v) := by
  intro v
  let w : Vec F m := fun k => OF.finSum m (fun i => OF.mul (L i k) (v i))
  have hsum_eq : quadForm OF.toCommRingSpec Z v =
                 OF.finSum m (fun k => OF.mul (D k) (OF.mul (w k) (w k))) := by
    dsimp only [quadForm]
    calc OF.finSum m (fun i => OF.finSum m (fun j => OF.mul (OF.mul (v i) (Z i j)) (v j)))
      _ = OF.finSum m (fun i => OF.finSum m (fun j => OF.finSum m (fun k =>
            OF.mul (D k) (OF.mul (OF.mul (L i k) (v i)) (OF.mul (L j k) (v j)))))) := by
        apply OF.finSum_ext; intro i; apply OF.finSum_ext; intro j
        rw [hLDLT i j, OF.finSum_mul_left, OF.finSum_mul_right]
        apply OF.finSum_ext; intro k
        calc OF.mul (OF.mul (v i) (OF.mul (OF.mul (L i k) (D k)) (L j k))) (v j)
          _ = OF.mul (OF.mul (OF.mul (v i) (OF.mul (L i k) (D k))) (L j k)) (v j) := by
            rw [← OF.mul_assoc (v i) (OF.mul (L i k) (D k)) (L j k)]
          _ = OF.mul (OF.mul (OF.mul (OF.mul (v i) (L i k)) (D k)) (L j k)) (v j) := by
            rw [← OF.mul_assoc (v i) (L i k) (D k)]
          _ = OF.mul (OF.mul (OF.mul (OF.mul (L i k) (v i)) (D k)) (L j k)) (v j) := by
            rw [OF.mul_comm (v i) (L i k)]
          _ = OF.mul (OF.mul (OF.mul (L i k) (v i)) (D k)) (OF.mul (L j k) (v j)) := by
            rw [OF.mul_assoc (OF.mul (OF.mul (L i k) (v i)) (D k)) (L j k) (v j)]
          _ = OF.mul (OF.mul (D k) (OF.mul (L i k) (v i))) (OF.mul (L j k) (v j)) := by
            rw [OF.mul_comm (OF.mul (L i k) (v i)) (D k)]
          _ = OF.mul (D k) (OF.mul (OF.mul (L i k) (v i)) (OF.mul (L j k) (v j))) := by
            rw [OF.mul_assoc]
      _ = OF.finSum m (fun i => OF.finSum m (fun k => OF.finSum m (fun j =>
            OF.mul (D k) (OF.mul (OF.mul (L i k) (v i)) (OF.mul (L j k) (v j)))))) := by
        apply OF.finSum_ext; intro i; exact OF.finSum_swap m m _
      _ = OF.finSum m (fun k => OF.finSum m (fun i => OF.finSum m (fun j =>
            OF.mul (D k) (OF.mul (OF.mul (L i k) (v i)) (OF.mul (L j k) (v j)))))) :=
        OF.finSum_swap m m _
      _ = OF.finSum m (fun k => OF.mul (D k)
            (OF.finSum m (fun i => OF.finSum m (fun j =>
              OF.mul (OF.mul (L i k) (v i)) (OF.mul (L j k) (v j)))))) := by
        apply OF.finSum_ext; intro k
        rw [OF.finSum_mul_left]
        apply OF.finSum_ext; intro i
        exact (OF.finSum_mul_left m (D k) _).symm
      _ = OF.finSum m (fun k => OF.mul (D k) (OF.mul (w k) (w k))) := by
        apply OF.finSum_ext; intro k; congr 1
        dsimp only [w]
        rw [OF.finSum_mul_right]
        apply OF.finSum_ext; intro i
        exact (OF.finSum_mul_left m (OF.mul (L i k) (v i)) _).symm
  rw [hsum_eq]
  exact OF.finSum_nonneg m _ (fun k => OF.nonneg_mul _ _ (hD k) (OF.sq_nonneg (w k)))

theorem ldlt_gram_inner_nonneg {F : Type} (OF : OrderedFieldSpec F) {m : Nat}
    {Z L : Mat F m m} {D : Vec F m}
    (hD : ∀ k : Fin m, OF.nonneg (D k))
    (hLDLT : IsLdltDecomp OF.toCommRingSpec Z L D)
    {X : Mat F m m} (hX : IsGramPsd OF.toCommRingSpec X) :
    OF.nonneg (matInner OF.toCommRingSpec Z X) := by
  obtain ⟨r, U, hXU⟩ := hX
  have hsum_eq : matInner OF.toCommRingSpec Z X =
                 OF.finSum r (fun t => quadForm OF.toCommRingSpec Z (U t)) := by
    dsimp only [matInner, quadForm]
    calc OF.finSum m (fun i => OF.finSum m (fun j => OF.mul (Z i j) (X i j)))
      _ = OF.finSum m (fun i => OF.finSum m (fun j => OF.finSum r (fun t =>
            OF.mul (OF.mul (U t i) (Z i j)) (U t j)))) := by
        apply OF.finSum_ext; intro i; apply OF.finSum_ext; intro j
        rw [hXU i j, OF.finSum_mul_left]
        apply OF.finSum_ext; intro t
        rw [OF.mul_comm (Z i j) (OF.mul (U t i) (U t j)),
            OF.mul_assoc (U t i) (U t j) (Z i j),
            OF.mul_comm (U t j) (Z i j), ← OF.mul_assoc]
      _ = OF.finSum m (fun i => OF.finSum r (fun t => OF.finSum m (fun j =>
            OF.mul (OF.mul (U t i) (Z i j)) (U t j)))) := by
        apply OF.finSum_ext; intro i; exact OF.finSum_swap m r _
      _ = OF.finSum r (fun t => OF.finSum m (fun i => OF.finSum m (fun j =>
            OF.mul (OF.mul (U t i) (Z i j)) (U t j)))) :=
        OF.finSum_swap m r _
  rw [hsum_eq]
  exact OF.finSum_nonneg r _ (fun t => ldlt_quadForm_nonneg OF hD hLDLT (U t))

/-! ## 6. Verified Dual SDP Checkers & Nonexistence Theorems -/

def rawRatSum : (n : Nat) → (Fin n → RawRat) → RawRat
  | 0, _ => RawRat.zero
  | n' + 1, f =>
    RawRat.add (rawRatSum n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
               (f ⟨n', Nat.lt_succ_self n'⟩)

theorem evalQ_rawRatSum {F : Type} (OF : OrderedFieldSpec F) :
    ∀ (n : Nat) (f : Fin n → RawRat),
      RatQ.evalQ OF (RatQ.mk (rawRatSum n f)) =
      OF.finSum n (fun k => RatQ.evalQ OF (RatQ.mk (f k)))
  | 0, _ => RatQ.evalQ_zero OF
  | n' + 1, f => by
    simp only [rawRatSum, CommRingSpec.finSum]
    rw [RatQ.mk_add, RatQ.evalQ_add, evalQ_rawRatSum OF n' _]

def evalMatQ {F : Type} (OF : OrderedFieldSpec F) {m n : Nat} (A : Mat RawRat m n) : Mat F m n :=
  fun i j => RatQ.evalQ OF (RatQ.mk (A i j))

def evalVecQ {F : Type} (OF : OrderedFieldSpec F) {n : Nat} (v : Vec RawRat n) : Vec F n :=
  fun i => RatQ.evalQ OF (RatQ.mk (v i))

def evalMatQuad {F : Type} (OF : OrderedFieldSpec F) (rho : F) {m n : Nat}
    (A : Mat RawQuad m n) : Mat F m n :=
  fun i j => RawQuad.evalQuad OF rho (A i j)

def evalVecQuad {F : Type} (OF : OrderedFieldSpec F) (rho : F) {n : Nat}
    (v : Vec RawQuad n) : Vec F n :=
  fun i => RawQuad.evalQuad OF rho (v i)

def checkLdltBlockRat (m : Nat) (Z L : Mat RawRat m m) (D : Vec RawRat m) : Bool :=
  allFinBool m (fun i =>
    if hi : i < m then
      RawRat.posBool (D ⟨i, hi⟩) &&
      RawRat.eqBool (L ⟨i, hi⟩ ⟨i, hi⟩) RawRat.one &&
      allFinBool m (fun j =>
        if hj : j < m then
          (if i < j then RawRat.eqBool (L ⟨i, hi⟩ ⟨j, hj⟩) RawRat.zero else true) &&
          let acc := rawRatSum m (fun k => RawRat.mul (RawRat.mul (L ⟨i, hi⟩ k) (D k)) (L ⟨j, hj⟩ k))
          RawRat.eqBool (Z ⟨i, hi⟩ ⟨j, hj⟩) acc
        else true)
    else true)

theorem checkLdltBlockRat_sound {F : Type} (OF : OrderedFieldSpec F) {m : Nat}
    {Z L : Mat RawRat m m} {D : Vec RawRat m}
    (h : checkLdltBlockRat m Z L D = true) :
    (∀ k : Fin m, OF.pos (evalVecQ OF D k)) ∧
    IsUnitLowerTri OF.toCommRingSpec (evalMatQ OF L) ∧
    IsLdltDecomp OF.toCommRingSpec (evalMatQ OF Z) (evalMatQ OF L) (evalVecQ OF D) := by
  dsimp only [checkLdltBlockRat] at h
  have hall := allFinBool_sound h
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro k
    have hk := hall k.val k.isLt
    rw [dif_pos k.isLt] at hk
    have h1 := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hk).1).1
    have hDk : RatQ.QSpec.pos (RatQ.mk (D k)) := RatQ.posBool_sound h1
    exact (RatQ.evalQ_pos_iff OF (RatQ.mk (D k))).mpr hDk
  · intro i
    have hi := hall i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have h1 := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hi).1).2
    have hL : RatQ.mk (L i i) = RatQ.one := RatQ.eq_of_eqBool h1
    dsimp only [evalMatQ]; rw [hL, RatQ.evalQ_one]
  · intro i j hij
    have hi := hall i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have hj_all := allFinBool_sound (Bool.and_eq_true _ _ |>.mp hi).2
    have hj := hj_all j.val j.isLt
    rw [dif_pos j.isLt, if_pos hij] at hj
    have hL : RatQ.mk (L i j) = RatQ.zero := RatQ.eq_of_eqBool (Bool.and_eq_true _ _ |>.mp hj).1
    dsimp only [evalMatQ]; rw [hL, RatQ.evalQ_zero]
  · intro i j
    have hi := hall i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have hj_all := allFinBool_sound (Bool.and_eq_true _ _ |>.mp hi).2
    have hj := hj_all j.val j.isLt
    rw [dif_pos j.isLt] at hj
    have hZ : RatQ.mk (Z i j) =
              RatQ.mk (rawRatSum m (fun k => RawRat.mul (RawRat.mul (L i k) (D k)) (L j k))) :=
      RatQ.eq_of_eqBool (Bool.and_eq_true _ _ |>.mp hj).2
    dsimp only [evalMatQ, evalVecQ]
    rw [hZ, evalQ_rawRatSum]
    apply OF.finSum_ext; intro k
    rw [RatQ.mk_mul, RatQ.mk_mul, RatQ.evalQ_mul, RatQ.evalQ_mul]

theorem checkLdltBlockRat_gram_nonneg {F : Type} (OF : OrderedFieldSpec F) {m : Nat}
    {Z L : Mat RawRat m m} {D : Vec RawRat m}
    (h : checkLdltBlockRat m Z L D = true)
    {X : Mat F m m} (hX : IsGramPsd OF.toCommRingSpec X) :
    OF.nonneg (matInner OF.toCommRingSpec (evalMatQ OF Z) X) := by
  have hs := checkLdltBlockRat_sound OF h
  exact ldlt_gram_inner_nonneg OF (fun k => (OF.pos_iff _ |>.mp (hs.1 k)).1) hs.2.2 hX

def checkLdltBlockQuad (rad dim : Nat) (Z L : Mat RawQuad dim dim) (D : Vec RawQuad dim) : Bool :=
  allFinBool dim (fun i =>
    if hi : i < dim then
      RawQuad.posBool rad (D ⟨i, hi⟩) &&
      RawQuad.eqBool (L ⟨i, hi⟩ ⟨i, hi⟩) RawQuad.one &&
      allFinBool dim (fun j =>
        if hj : j < dim then
          (if i < j then RawQuad.eqBool (L ⟨i, hi⟩ ⟨j, hj⟩) RawQuad.zero else true) &&
          let acc := RawQuad.quadSum rad dim (fun k =>
            RawQuad.mul rad (RawQuad.mul rad (L ⟨i, hi⟩ k) (D k)) (L ⟨j, hj⟩ k))
          RawQuad.eqBool (Z ⟨i, hi⟩ ⟨j, hj⟩) acc
        else true)
    else true)

theorem checkLdltBlockQuad_sound {F : Type} (OF : OrderedFieldSpec F)
    {rad dim : Nat} (hrad : rad ≥ 1) {rho : F}
    (hrho_nn : OF.nonneg rho) (hrho_sq : OF.mul rho rho = OF.ofNat rad)
    {Z L : Mat RawQuad dim dim} {D : Vec RawQuad dim}
    (h : checkLdltBlockQuad rad dim Z L D = true) :
    (∀ k : Fin dim, OF.pos (evalVecQuad OF rho D k)) ∧
    IsUnitLowerTri OF.toCommRingSpec (evalMatQuad OF rho L) ∧
    IsLdltDecomp OF.toCommRingSpec (evalMatQuad OF rho Z) (evalMatQuad OF rho L) (evalVecQuad OF rho D) := by
  dsimp only [checkLdltBlockQuad] at h
  have hall := allFinBool_sound h
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro k
    have hk := hall k.val k.isLt
    rw [dif_pos k.isLt] at hk
    have h1 := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hk).1).1
    exact RawQuad.posBool_sound OF hrad hrho_nn hrho_sq h1
  · intro i
    have hi := hall i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have h1 := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hi).1).2
    dsimp only [evalMatQuad]
    exact (RawQuad.evalQuad_eq OF rho h1).trans (RawQuad.evalQuad_one OF rho)
  · intro i j hij
    have hi := hall i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have hj_all := allFinBool_sound (Bool.and_eq_true _ _ |>.mp hi).2
    have hj := hj_all j.val j.isLt
    rw [dif_pos j.isLt, if_pos hij] at hj
    dsimp only [evalMatQuad]
    exact (RawQuad.evalQuad_eq OF rho (Bool.and_eq_true _ _ |>.mp hj).1).trans (RawQuad.evalQuad_zero OF rho)
  · intro i j
    have hi := hall i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have hj_all := allFinBool_sound (Bool.and_eq_true _ _ |>.mp hi).2
    have hj := hj_all j.val j.isLt
    rw [dif_pos j.isLt] at hj
    have hZ := RawQuad.evalQuad_eq OF rho (Bool.and_eq_true _ _ |>.mp hj).2
    dsimp only [evalMatQuad, evalVecQuad]
    rw [hZ, RawQuad.evalQuad_quadSum]
    apply OF.finSum_ext; intro k
    rw [RawQuad.evalQuad_mul OF hrho_sq, RawQuad.evalQuad_mul OF hrho_sq]

theorem checkLdltBlockQuad_gram_nonneg {F : Type} (OF : OrderedFieldSpec F)
    {rad dim : Nat} (hrad : rad ≥ 1) {rho : F}
    (hrho_nn : OF.nonneg rho) (hrho_sq : OF.mul rho rho = OF.ofNat rad)
    {Z L : Mat RawQuad dim dim} {D : Vec RawQuad dim}
    (h : checkLdltBlockQuad rad dim Z L D = true)
    {X : Mat F dim dim} (hX : IsGramPsd OF.toCommRingSpec X) :
    OF.nonneg (matInner OF.toCommRingSpec (evalMatQuad OF rho Z) X) := by
  have hs := checkLdltBlockQuad_sound OF hrad hrho_nn hrho_sq h
  exact ldlt_gram_inner_nonneg OF (fun k => (OF.pos_iff _ |>.mp (hs.1 k)).1) hs.2.2 hX

/-! ### Abstract Dual SDP & LP Shadow Weak-Duality Refutations -/

def IsTerwilligerPrimal {F : Type} (OF : OrderedFieldSpec F) {nVars nEqs nBlocks : Nat}
    {bDim : Fin nBlocks → Nat}
    (E : Mat F nEqs nVars) (bEq : Vec F nEqs)
    (C : (b : Fin nBlocks) → Mat F (bDim b) (bDim b))
    (Fmat : (b : Fin nBlocks) → Fin nVars → Mat F (bDim b) (bDim b)) : Prop :=
  ∃ (x : Vec F nVars),
    (∀ e : Fin nEqs, OF.finSum nVars (fun v => OF.mul (E e v) (x v)) = bEq e) ∧
    (∀ b : Fin nBlocks,
      IsGramPsd OF.toCommRingSpec (fun i j =>
        OF.add (C b i j) (OF.finSum nVars (fun v => OF.mul (x v) (Fmat b v i j)))))

theorem terwilliger_weak_duality_infeasible {F : Type} (OF : OrderedFieldSpec F)
    {nVars nEqs nBlocks : Nat} {bDim : Fin nBlocks → Nat}
    {E : Mat F nEqs nVars} {bEq : Vec F nEqs}
    {C : (b : Fin nBlocks) → Mat F (bDim b) (bDim b)}
    {Fmat : (b : Fin nBlocks) → Fin nVars → Mat F (bDim b) (bDim b)}
    (hPrimal : IsTerwilligerPrimal OF E bEq C Fmat)
    (lam : Vec F nEqs)
    (Z : (b : Fin nBlocks) → Mat F (bDim b) (bDim b))
    (hBlockNonneg : ∀ b (X : Mat F (bDim b) (bDim b)),
      IsGramPsd OF.toCommRingSpec X → OF.nonneg (matInner OF.toCommRingSpec (Z b) X))
    (hDualEq : ∀ v : Fin nVars,
      OF.finSum nEqs (fun e => OF.mul (E e v) (lam e)) =
      OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (Fmat b v)))
    (hObjNeg : OF.lt
      (OF.add (OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (C b)))
              (OF.finSum nEqs (fun e => OF.mul (lam e) (bEq e))))
      OF.zero) :
    False := by
  obtain ⟨x, hxEq, hxPsd⟩ := hPrimal
  let c0 := OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (C b))
  have hS_nn : OF.nonneg (OF.finSum nBlocks (fun b =>
      matInner OF.toCommRingSpec (Z b) (fun i j =>
        OF.add (C b i j) (OF.finSum nVars (fun v => OF.mul (x v) (Fmat b v i j)))))) :=
    OF.finSum_nonneg nBlocks _ (fun b => hBlockNonneg b _ (hxPsd b))
  have hS_eq : OF.finSum nBlocks (fun b =>
      matInner OF.toCommRingSpec (Z b) (fun i j =>
        OF.add (C b i j) (OF.finSum nVars (fun v => OF.mul (x v) (Fmat b v i j))))) =
      OF.add c0 (OF.finSum nEqs (fun e => OF.mul (lam e) (bEq e))) := by
    calc OF.finSum nBlocks (fun b =>
          matInner OF.toCommRingSpec (Z b) (fun i j =>
            OF.add (C b i j) (OF.finSum nVars (fun v => OF.mul (x v) (Fmat b v i j)))))
      _ = OF.add c0 (OF.finSum nBlocks (fun b =>
            OF.finSum nVars (fun v => OF.mul (x v) (matInner OF.toCommRingSpec (Z b) (Fmat b v))))) := by
        have h1 : ∀ b : Fin nBlocks,
            matInner OF.toCommRingSpec (Z b) (fun i j =>
              OF.add (C b i j) (OF.finSum nVars (fun v => OF.mul (x v) (Fmat b v i j)))) =
            OF.add (matInner OF.toCommRingSpec (Z b) (C b))
                   (OF.finSum nVars (fun v => OF.mul (x v) (matInner OF.toCommRingSpec (Z b) (Fmat b v)))) := by
          intro b
          rw [matInner_add_right, matInner_finSum_right]
          congr 1; apply OF.finSum_ext; intro v
          exact matInner_smul_right OF.toCommRingSpec (x v) (Z b) (Fmat b v)
        rw [OF.finSum_ext h1, OF.finSum_add]
      _ = OF.add c0 (OF.finSum nVars (fun v =>
            OF.mul (x v) (OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (Fmat b v))))) := by
        congr 1; rw [OF.finSum_swap]
        apply OF.finSum_ext; intro v
        exact (OF.finSum_mul_left nBlocks (x v) _).symm
      _ = OF.add c0 (OF.finSum nVars (fun v =>
            OF.finSum nEqs (fun e => OF.mul (x v) (OF.mul (E e v) (lam e))))) := by
        congr 1; apply OF.finSum_ext; intro v
        rw [← hDualEq v, OF.finSum_mul_left]
      _ = OF.add c0 (OF.finSum nEqs (fun e => OF.mul (lam e) (bEq e))) := by
        congr 1; rw [OF.finSum_swap]
        apply OF.finSum_ext; intro e
        rw [← hxEq e, OF.finSum_mul_left]
        apply OF.finSum_ext; intro v
        rw [← OF.mul_assoc (x v) (E e v) (lam e), OF.mul_comm (x v) (E e v),
            OF.mul_comm (OF.mul (E e v) (x v)) (lam e)]
  rw [hS_eq] at hS_nn
  exact OF.lt_zero_contr_nonneg hObjNeg hS_nn

theorem farkas_nullspace_sdp_infeasible {F : Type} (OF : OrderedFieldSpec F)
    {nVars nBlocks : Nat} {bDim : Fin nBlocks → Nat}
    {C : (b : Fin nBlocks) → Mat F (bDim b) (bDim b)}
    {Fmat : (b : Fin nBlocks) → Fin nVars → Mat F (bDim b) (bDim b)}
    (hPrimal : IsTerwilligerPrimal OF (nEqs := 0) (fun e _ => Fin.elim0 e) Fin.elim0 C Fmat)
    (Z : (b : Fin nBlocks) → Mat F (bDim b) (bDim b))
    (hBlockNonneg : ∀ b (X : Mat F (bDim b) (bDim b)),
      IsGramPsd OF.toCommRingSpec X → OF.nonneg (matInner OF.toCommRingSpec (Z b) X))
    (hDualZero : ∀ v : Fin nVars,
      OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (Fmat b v)) = OF.zero)
    (hObjNeg : OF.lt (OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (C b))) OF.zero) :
    False := by
  refine terwilliger_weak_duality_infeasible OF hPrimal Fin.elim0 Z hBlockNonneg
    (fun v => (hDualZero v).symm) ?_
  simpa only [CommRingSpec.finSum, OF.add_zero] using hObjNeg

def IsConicPrimal {F : Type} (OF : OrderedFieldSpec F) {nVars nBlocks : Nat}
    {bDim : Fin nBlocks → Nat}
    (bVec : Vec F nVars)
    (C : (b : Fin nBlocks) → Mat F (bDim b) (bDim b))
    (A : (b : Fin nBlocks) → Fin nVars → Mat F (bDim b) (bDim b)) : Prop :=
  ∃ (X : (b : Fin nBlocks) → Mat F (bDim b) (bDim b)),
    (∀ b : Fin nBlocks, IsGramPsd OF.toCommRingSpec (X b)) ∧
    (∀ v : Fin nVars, OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (A b v) (X b)) = OF.neg (bVec v)) ∧
    OF.le (OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (C b) (X b))) OF.zero

theorem conic_dual_infeasible {F : Type} (OF : OrderedFieldSpec F)
    {nVars nBlocks : Nat} {bDim : Fin nBlocks → Nat}
    {bVec : Vec F nVars}
    {C : (b : Fin nBlocks) → Mat F (bDim b) (bDim b)}
    {A : (b : Fin nBlocks) → Fin nVars → Mat F (bDim b) (bDim b)}
    (hPrimal : IsConicPrimal OF bVec C A)
    (y : Vec F nVars)
    (Z : (b : Fin nBlocks) → Mat F (bDim b) (bDim b))
    (hBlockNonneg : ∀ b (X : Mat F (bDim b) (bDim b)),
      IsGramPsd OF.toCommRingSpec X → OF.nonneg (matInner OF.toCommRingSpec (Z b) X))
    (hSlackEq : ∀ (b : Fin nBlocks) (i j : Fin (bDim b)),
      OF.add (Z b i j) (OF.finSum nVars (fun v => OF.mul (y v) (A b v i j))) = C b i j)
    (hObjNeg : OF.lt (OF.finSum nVars (fun v => OF.mul (bVec v) (y v))) OF.zero) :
    False := by
  obtain ⟨X, hXPsd, hXEq, hXObj⟩ := hPrimal
  have hZX_nn : OF.nonneg (OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (X b))) :=
    OF.finSum_nonneg nBlocks _ (fun b => hBlockNonneg b (X b) (hXPsd b))
  have hSum_eq : OF.add (OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (X b)))
                        (OF.finSum nVars (fun v => OF.mul (y v) (OF.neg (bVec v)))) =
                 OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (C b) (X b)) := by
    calc OF.add (OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (X b)))
                (OF.finSum nVars (fun v => OF.mul (y v) (OF.neg (bVec v))))
      _ = OF.add (OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (X b)))
                 (OF.finSum nBlocks (fun b => OF.finSum nVars (fun v =>
                   OF.mul (y v) (matInner OF.toCommRingSpec (A b v) (X b))))) := by
        congr 1
        rw [OF.finSum_swap]
        apply OF.finSum_ext; intro v
        rw [← hXEq v, OF.finSum_mul_left]
      _ = OF.finSum nBlocks (fun b => OF.add
            (matInner OF.toCommRingSpec (Z b) (X b))
            (matInner OF.toCommRingSpec (fun i j => OF.finSum nVars (fun v => OF.mul (y v) (A b v i j))) (X b))) := by
        rw [← OF.finSum_add]
        apply OF.finSum_ext; intro b; congr 1
        rw [matInner_finSum_left]
        apply OF.finSum_ext; intro v
        exact (matInner_smul_left OF.toCommRingSpec (y v) (A b v) (X b)).symm
      _ = OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (C b) (X b)) := by
        apply OF.finSum_ext; intro b
        rw [← matInner_add_left]
        dsimp only [matInner]
        apply OF.finSum_ext; intro i; apply OF.finSum_ext; intro j
        rw [hSlackEq b i j]
  have hby_eq : OF.finSum nVars (fun v => OF.mul (y v) (OF.neg (bVec v))) =
                OF.neg (OF.finSum nVars (fun v => OF.mul (bVec v) (y v))) := by
    have hneg_sum : ∀ v, OF.mul (y v) (OF.neg (bVec v)) = OF.neg (OF.mul (bVec v) (y v)) := by
      intro v; rw [OF.mul_neg, OF.mul_comm (y v) (bVec v)]
    rw [OF.finSum_ext hneg_sum, OF.finSum_neg]
  have hZX_le : OF.le (OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (X b)))
                      (OF.finSum nVars (fun v => OF.mul (bVec v) (y v))) := by
    have h0 : OF.le (OF.add (OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (X b)))
                            (OF.neg (OF.finSum nVars (fun v => OF.mul (bVec v) (y v)))))
                    OF.zero := by
      rw [← hby_eq, hSum_eq]; exact hXObj
    have hadd := OF.add_le_add h0 (OF.le_refl (OF.finSum nVars (fun v => OF.mul (bVec v) (y v))))
    rw [OF.add_assoc, OF.add_left_neg, OF.add_zero, OF.zero_add] at hadd
    exact hadd
  have hZX_lt : OF.lt (OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (Z b) (X b))) OF.zero :=
    ⟨OF.le_trans hZX_le hObjNeg.1, fun heq => hObjNeg.2 (OF.le_antisymm hObjNeg.1 (by rw [← heq]; exact hZX_le))⟩
  exact OF.lt_zero_contr_nonneg hZX_lt hZX_nn

/-! ### Executable Rational & Quadratic Dual Checkers + LP Shadow Infeasibility -/

def checkConicDualRat (nVars nBlocks : Nat) (bDim : Fin nBlocks → Nat)
    (bVec : Vec RawRat nVars)
    (C : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b))
    (A : (b : Fin nBlocks) → Fin nVars → Mat RawRat (bDim b) (bDim b))
    (y : Vec RawRat nVars)
    (Z L : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b))
    (D : (b : Fin nBlocks) → Vec RawRat (bDim b)) : Bool :=
  allFinBool nBlocks (fun b =>
    if hb : b < nBlocks then
      let bF : Fin nBlocks := ⟨b, hb⟩
      checkLdltBlockRat (bDim bF) (Z bF) (L bF) (D bF) &&
      allFinBool (bDim bF) (fun i =>
        if hi : i < bDim bF then
          allFinBool (bDim bF) (fun j =>
            if hj : j < bDim bF then
              let ay := rawRatSum nVars (fun v => RawRat.mul (y v) (A bF v ⟨i, hi⟩ ⟨j, hj⟩))
              RawRat.eqBool (RawRat.add (Z bF ⟨i, hi⟩ ⟨j, hj⟩) ay) (C bF ⟨i, hi⟩ ⟨j, hj⟩)
            else true)
        else true)
    else true) &&
  RawRat.posBool (RawRat.neg (rawRatSum nVars (fun v => RawRat.mul (bVec v) (y v))))

theorem checkConicDualRat_infeasible {F : Type} (OF : OrderedFieldSpec F)
    {nVars nBlocks : Nat} {bDim : Fin nBlocks → Nat}
    {bVec : Vec RawRat nVars}
    {C : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b)}
    {A : (b : Fin nBlocks) → Fin nVars → Mat RawRat (bDim b) (bDim b)}
    {y : Vec RawRat nVars}
    {Z L : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b)}
    {D : (b : Fin nBlocks) → Vec RawRat (bDim b)}
    (hCert : checkConicDualRat nVars nBlocks bDim bVec C A y Z L D = true)
    (hPrimal : IsConicPrimal OF (evalVecQ OF bVec)
      (fun b => evalMatQ OF (C b)) (fun b v => evalMatQ OF (A b v))) :
    False := by
  dsimp only [checkConicDualRat] at hCert
  have h1 := Bool.and_eq_true _ _ |>.mp hCert
  have hallB := allFinBool_sound h1.1
  have hObjPos : OF.pos (OF.neg (OF.finSum nVars (fun v => OF.mul (evalVecQ OF bVec v) (evalVecQ OF y v)))) := by
    have hP : RatQ.QSpec.pos (RatQ.mk (RawRat.neg (rawRatSum nVars (fun v => RawRat.mul (bVec v) (y v))))) :=
      RatQ.posBool_sound h1.2
    have hPOF := (RatQ.evalQ_pos_iff OF _).mpr hP
    rw [RatQ.mk_neg, RatQ.evalQ_neg, evalQ_rawRatSum] at hPOF
    have hext : (fun k => RatQ.evalQ OF (RatQ.mk (RawRat.mul (bVec k) (y k)))) =
                (fun v => OF.mul (evalVecQ OF bVec v) (evalVecQ OF y v)) := by
      funext v; dsimp only [evalVecQ]; rw [RatQ.mk_mul, RatQ.evalQ_mul]
    rw [hext] at hPOF
    exact hPOF
  have hObjNeg : OF.lt (OF.finSum nVars (fun v => OF.mul (evalVecQ OF bVec v) (evalVecQ OF y v))) OF.zero :=
    OF.lt_zero_of_neg_pos hObjPos
  refine conic_dual_infeasible OF hPrimal (evalVecQ OF y) (fun b => evalMatQ OF (Z b)) ?_ ?_ hObjNeg
  · intro b X hX
    have hb := hallB b.val b.isLt
    rw [dif_pos b.isLt] at hb
    exact checkLdltBlockRat_gram_nonneg OF (Bool.and_eq_true _ _ |>.mp hb).1 hX
  · intro b i j
    have hb := hallB b.val b.isLt
    rw [dif_pos b.isLt] at hb
    have hi := allFinBool_sound (Bool.and_eq_true _ _ |>.mp hb).2 i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have hj := allFinBool_sound hi j.val j.isLt
    rw [dif_pos j.isLt] at hj
    have heqQ := RatQ.eq_of_eqBool hj
    dsimp only [evalMatQ, evalVecQ]
    rw [← heqQ, RatQ.mk_add, RatQ.evalQ_add, evalQ_rawRatSum]
    congr 1; apply OF.finSum_ext; intro v
    rw [RatQ.mk_mul, RatQ.evalQ_mul]

def checkConicDualQuad (rad nVars nBlocks : Nat) (bDim : Fin nBlocks → Nat)
    (bVec : Vec RawQuad nVars)
    (C : (b : Fin nBlocks) → Mat RawQuad (bDim b) (bDim b))
    (A : (b : Fin nBlocks) → Fin nVars → Mat RawQuad (bDim b) (bDim b))
    (y : Vec RawQuad nVars)
    (Z L : (b : Fin nBlocks) → Mat RawQuad (bDim b) (bDim b))
    (D : (b : Fin nBlocks) → Vec RawQuad (bDim b)) : Bool :=
  allFinBool nBlocks (fun b =>
    if hb : b < nBlocks then
      let bF : Fin nBlocks := ⟨b, hb⟩
      checkLdltBlockQuad rad (bDim bF) (Z bF) (L bF) (D bF) &&
      allFinBool (bDim bF) (fun i =>
        if hi : i < bDim bF then
          allFinBool (bDim bF) (fun j =>
            if hj : j < bDim bF then
              let ay := RawQuad.quadSum rad nVars (fun v => RawQuad.mul rad (y v) (A bF v ⟨i, hi⟩ ⟨j, hj⟩))
              RawQuad.eqBool (RawQuad.add (Z bF ⟨i, hi⟩ ⟨j, hj⟩) ay) (C bF ⟨i, hi⟩ ⟨j, hj⟩)
            else true)
        else true)
    else true) &&
  RawQuad.posBool rad (RawQuad.neg (RawQuad.quadSum rad nVars (fun v => RawQuad.mul rad (bVec v) (y v))))

theorem checkConicDualQuad_infeasible {F : Type} (OF : OrderedFieldSpec F)
    {rad : Nat} (hrad : rad ≥ 1) {rho : F}
    (hrho_nn : OF.nonneg rho) (hrho_sq : OF.mul rho rho = OF.ofNat rad)
    {nVars nBlocks : Nat} {bDim : Fin nBlocks → Nat}
    {bVec : Vec RawQuad nVars}
    {C : (b : Fin nBlocks) → Mat RawQuad (bDim b) (bDim b)}
    {A : (b : Fin nBlocks) → Fin nVars → Mat RawQuad (bDim b) (bDim b)}
    {y : Vec RawQuad nVars}
    {Z L : (b : Fin nBlocks) → Mat RawQuad (bDim b) (bDim b)}
    {D : (b : Fin nBlocks) → Vec RawQuad (bDim b)}
    (hCert : checkConicDualQuad rad nVars nBlocks bDim bVec C A y Z L D = true)
    (hPrimal : IsConicPrimal OF (evalVecQuad OF rho bVec)
      (fun b => evalMatQuad OF rho (C b)) (fun b v => evalMatQuad OF rho (A b v))) :
    False := by
  dsimp only [checkConicDualQuad] at hCert
  have h1 := Bool.and_eq_true _ _ |>.mp hCert
  have hallB := allFinBool_sound h1.1
  have hObjPos : OF.pos (OF.neg (OF.finSum nVars (fun v => OF.mul (evalVecQuad OF rho bVec v) (evalVecQuad OF rho y v)))) := by
    have hP := RawQuad.posBool_sound OF hrad hrho_nn hrho_sq h1.2
    rw [RawQuad.evalQuad_neg, RawQuad.evalQuad_quadSum] at hP
    have hext : (fun k => RawQuad.evalQuad OF rho (RawQuad.mul rad (bVec k) (y k))) =
                (fun v => OF.mul (evalVecQuad OF rho bVec v) (evalVecQuad OF rho y v)) := by
      funext v; dsimp only [evalVecQuad]; exact RawQuad.evalQuad_mul OF hrho_sq _ _
    rw [hext] at hP
    exact hP
  have hObjNeg : OF.lt (OF.finSum nVars (fun v => OF.mul (evalVecQuad OF rho bVec v) (evalVecQuad OF rho y v))) OF.zero :=
    OF.lt_zero_of_neg_pos hObjPos
  refine conic_dual_infeasible OF hPrimal (evalVecQuad OF rho y) (fun b => evalMatQuad OF rho (Z b)) ?_ ?_ hObjNeg
  · intro b X hX
    have hb := hallB b.val b.isLt
    rw [dif_pos b.isLt] at hb
    exact checkLdltBlockQuad_gram_nonneg OF hrad hrho_nn hrho_sq (Bool.and_eq_true _ _ |>.mp hb).1 hX
  · intro b i j
    have hb := hallB b.val b.isLt
    rw [dif_pos b.isLt] at hb
    have hi := allFinBool_sound (Bool.and_eq_true _ _ |>.mp hb).2 i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have hj := allFinBool_sound hi j.val j.isLt
    rw [dif_pos j.isLt] at hj
    have heq := RawQuad.evalQuad_eq OF rho hj
    dsimp only [evalMatQuad, evalVecQuad]
    rw [← heq, RawQuad.evalQuad_add, RawQuad.evalQuad_quadSum]
    congr 1; apply OF.finSum_ext; intro v
    exact (RawQuad.evalQuad_mul OF hrho_sq (y v) (A b v i j)).symm

def checkTerwilligerDualRat (nVars nEqs nBlocks : Nat) (bDim : Fin nBlocks → Nat)
    (E : Mat RawRat nEqs nVars) (bEq : Vec RawRat nEqs)
    (C : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b))
    (Fmat : (b : Fin nBlocks) → Fin nVars → Mat RawRat (bDim b) (bDim b))
    (lam : Vec RawRat nEqs)
    (Z L : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b))
    (D : (b : Fin nBlocks) → Vec RawRat (bDim b)) : Bool :=
  let matInnerRat (m : Nat) (A B : Mat RawRat m m) : RawRat :=
    rawRatSum m (fun i => rawRatSum m (fun j => RawRat.mul (A i j) (B i j)))
  allFinBool nBlocks (fun b =>
    if hb : b < nBlocks then
      let bF : Fin nBlocks := ⟨b, hb⟩
      checkLdltBlockRat (bDim bF) (Z bF) (L bF) (D bF)
    else true) &&
  allFinBool nVars (fun v =>
    if hv : v < nVars then
      let vF : Fin nVars := ⟨v, hv⟩
      let lhs := rawRatSum nEqs (fun e => RawRat.mul (E e vF) (lam e))
      let rhs := rawRatSum nBlocks (fun b => matInnerRat (bDim b) (Z b) (Fmat b vF))
      RawRat.eqBool lhs rhs
    else true) &&
  let c0 := rawRatSum nBlocks (fun b => matInnerRat (bDim b) (Z b) (C b))
  let lb := rawRatSum nEqs (fun e => RawRat.mul (lam e) (bEq e))
  RawRat.posBool (RawRat.neg (RawRat.add c0 lb))

theorem checkTerwilligerDualRat_infeasible {F : Type} (OF : OrderedFieldSpec F)
    {nVars nEqs nBlocks : Nat} {bDim : Fin nBlocks → Nat}
    {E : Mat RawRat nEqs nVars} {bEq : Vec RawRat nEqs}
    {C : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b)}
    {Fmat : (b : Fin nBlocks) → Fin nVars → Mat RawRat (bDim b) (bDim b)}
    {lam : Vec RawRat nEqs}
    {Z L : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b)}
    {D : (b : Fin nBlocks) → Vec RawRat (bDim b)}
    (hCert : checkTerwilligerDualRat nVars nEqs nBlocks bDim E bEq C Fmat lam Z L D = true)
    (hPrimal : IsTerwilligerPrimal OF (evalMatQ OF E) (evalVecQ OF bEq)
      (fun b => evalMatQ OF (C b)) (fun b v => evalMatQ OF (Fmat b v))) :
    False := by
  dsimp only [checkTerwilligerDualRat] at hCert
  have h1 := Bool.and_eq_true _ _ |>.mp hCert
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have hallB := allFinBool_sound h2.1
  have hallV := allFinBool_sound h2.2
  have eval_matInnerRat : ∀ (m : Nat) (A B : Mat RawRat m m),
      RatQ.evalQ OF (RatQ.mk (rawRatSum m (fun i => rawRatSum m (fun j => RawRat.mul (A i j) (B i j))))) =
      matInner OF.toCommRingSpec (evalMatQ OF A) (evalMatQ OF B) := by
    intro m A B
    rw [evalQ_rawRatSum]
    dsimp only [matInner, evalMatQ]
    apply OF.finSum_ext; intro i
    rw [evalQ_rawRatSum]
    apply OF.finSum_ext; intro j
    rw [RatQ.mk_mul, RatQ.evalQ_mul]
  have hObjPos : OF.pos (OF.neg (OF.add
      (OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (evalMatQ OF (Z b)) (evalMatQ OF (C b))))
      (OF.finSum nEqs (fun e => OF.mul (evalVecQ OF lam e) (evalVecQ OF bEq e))))) := by
    have hPOF := (RatQ.evalQ_pos_iff OF _).mpr (RatQ.posBool_sound h1.2)
    rw [RatQ.mk_neg, RatQ.evalQ_neg, RatQ.mk_add, RatQ.evalQ_add,
        evalQ_rawRatSum, evalQ_rawRatSum] at hPOF
    have hC : (fun k => RatQ.evalQ OF (RatQ.mk (rawRatSum (bDim k) (fun i =>
                  rawRatSum (bDim k) (fun j => RawRat.mul (Z k i j) (C k i j)))))) =
              (fun b => matInner OF.toCommRingSpec (evalMatQ OF (Z b)) (evalMatQ OF (C b))) := by
      funext b; exact eval_matInnerRat (bDim b) (Z b) (C b)
    have hL : (fun k => RatQ.evalQ OF (RatQ.mk (RawRat.mul (lam k) (bEq k)))) =
              (fun e => OF.mul (evalVecQ OF lam e) (evalVecQ OF bEq e)) := by
      funext e; dsimp only [evalVecQ]; rw [RatQ.mk_mul, RatQ.evalQ_mul]
    rw [hC, hL] at hPOF
    exact hPOF
  refine terwilliger_weak_duality_infeasible OF hPrimal (evalVecQ OF lam) (fun b => evalMatQ OF (Z b))
    ?_ ?_ (OF.lt_zero_of_neg_pos hObjPos)
  · intro b X hX
    have hb := hallB b.val b.isLt
    rw [dif_pos b.isLt] at hb
    exact checkLdltBlockRat_gram_nonneg OF hb hX
  · intro v
    have hv := hallV v.val v.isLt
    rw [dif_pos v.isLt] at hv
    have heq := RatQ.eq_of_eqBool hv
    dsimp only [evalMatQ, evalVecQ]
    have hL : OF.finSum nEqs (fun e => OF.mul (RatQ.evalQ OF (RatQ.mk (E e v))) (RatQ.evalQ OF (RatQ.mk (lam e)))) =
              RatQ.evalQ OF (RatQ.mk (rawRatSum nEqs (fun e => RawRat.mul (E e v) (lam e)))) := by
      rw [evalQ_rawRatSum]
      apply OF.finSum_ext; intro e
      rw [RatQ.mk_mul, RatQ.evalQ_mul]
    have hR : RatQ.evalQ OF (RatQ.mk (rawRatSum nBlocks (fun b => rawRatSum (bDim b) (fun i =>
                  rawRatSum (bDim b) (fun j => RawRat.mul (Z b i j) (Fmat b v i j)))))) =
              OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (evalMatQ OF (Z b)) (evalMatQ OF (Fmat b v))) := by
      rw [evalQ_rawRatSum]
      apply OF.finSum_ext; intro b
      exact eval_matInnerRat (bDim b) (Z b) (Fmat b v)
    rw [hL, heq, hR]

def IsLinearShadowPrimal {F : Type} (OF : OrderedFieldSpec F) {nVars nEqs nShad : Nat}
    (E : Mat F nEqs nVars) (bEq : Vec F nEqs)
    (S : Mat F nShad nVars) (s0 : Vec F nShad) : Prop :=
  ∃ (x : Vec F nVars),
    (∀ v : Fin nVars, OF.nonneg (x v)) ∧
    (∀ e : Fin nEqs, OF.finSum nVars (fun v => OF.mul (E e v) (x v)) = bEq e) ∧
    (∀ s : Fin nShad, OF.nonneg (OF.add (s0 s) (OF.finSum nVars (fun v => OF.mul (S s v) (x v)))))

theorem linear_shadow_infeasible {F : Type} (OF : OrderedFieldSpec F)
    {nVars nEqs nShad : Nat}
    {E : Mat F nEqs nVars} {bEq : Vec F nEqs}
    {S : Mat F nShad nVars} {s0 : Vec F nShad}
    (hPrimal : IsLinearShadowPrimal OF E bEq S s0)
    (lam : Vec F nEqs) (u : Vec F nShad) (z : Vec F nVars)
    (hu : ∀ s : Fin nShad, OF.nonneg (u s))
    (hz : ∀ v : Fin nVars, OF.nonneg (z v))
    (hDualEq : ∀ v : Fin nVars,
      OF.finSum nEqs (fun e => OF.mul (E e v) (lam e)) =
      OF.add (z v) (OF.finSum nShad (fun s => OF.mul (S s v) (u s))))
    (hObjNeg : OF.lt
      (OF.add (OF.finSum nShad (fun s => OF.mul (s0 s) (u s)))
              (OF.finSum nEqs (fun e => OF.mul (lam e) (bEq e))))
      OF.zero) :
    False := by
  obtain ⟨x, hxnn, hxEq, hxShad⟩ := hPrimal
  have hLhs_nn : OF.nonneg (OF.add
      (OF.finSum nShad (fun s => OF.mul (u s) (OF.add (s0 s) (OF.finSum nVars (fun v => OF.mul (S s v) (x v))))))
      (OF.finSum nVars (fun v => OF.mul (z v) (x v)))) :=
    OF.nonneg_add _ _
      (OF.finSum_nonneg nShad _ (fun s => OF.nonneg_mul _ _ (hu s) (hxShad s)))
      (OF.finSum_nonneg nVars _ (fun v => OF.nonneg_mul _ _ (hz v) (hxnn v)))
  have hSum_eq : OF.add
      (OF.finSum nShad (fun s => OF.mul (u s) (OF.add (s0 s) (OF.finSum nVars (fun v => OF.mul (S s v) (x v))))))
      (OF.finSum nVars (fun v => OF.mul (z v) (x v))) =
      OF.add (OF.finSum nShad (fun s => OF.mul (s0 s) (u s)))
             (OF.finSum nEqs (fun e => OF.mul (lam e) (bEq e))) := by
    calc
      OF.add
          (OF.finSum nShad (fun s => OF.mul (u s) (OF.add (s0 s) (OF.finSum nVars (fun v => OF.mul (S s v) (x v))))))
          (OF.finSum nVars (fun v => OF.mul (z v) (x v)))
      _ = OF.add (OF.finSum nShad (fun s => OF.mul (s0 s) (u s)))
                 (OF.add
                   (OF.finSum nShad (fun s => OF.finSum nVars (fun v => OF.mul (x v) (OF.mul (S s v) (u s)))))
                   (OF.finSum nVars (fun v => OF.mul (z v) (x v)))) := by
        have h1 : (fun s => OF.mul (u s) (OF.add (s0 s) (OF.finSum nVars (fun v => OF.mul (S s v) (x v))))) =
                  (fun s => OF.add (OF.mul (s0 s) (u s))
                    (OF.finSum nVars (fun v => OF.mul (x v) (OF.mul (S s v) (u s))))) := by
          funext s
          rw [OF.left_distrib, OF.mul_comm (u s) (s0 s), OF.finSum_mul_left]
          congr 1; apply OF.finSum_ext; intro v
          rw [OF.mul_comm (u s) (OF.mul (S s v) (x v)), OF.mul_assoc (S s v) (x v) (u s),
              OF.mul_comm (S s v) (OF.mul (x v) (u s)), OF.mul_assoc (x v) (u s) (S s v),
              OF.mul_comm (u s) (S s v)]
        rw [h1, OF.finSum_add, OF.add_assoc]
      _ = OF.add (OF.finSum nShad (fun s => OF.mul (s0 s) (u s)))
                 (OF.finSum nVars (fun v =>
                   OF.mul (x v) (OF.add (z v) (OF.finSum nShad (fun s => OF.mul (S s v) (u s)))))) := by
        congr 1
        rw [OF.finSum_swap, OF.add_comm _ (OF.finSum nVars _), ← OF.finSum_add]
        apply OF.finSum_ext; intro v
        rw [OF.left_distrib, OF.mul_comm (x v) (z v), ← OF.finSum_mul_left]
      _ = OF.add (OF.finSum nShad (fun s => OF.mul (s0 s) (u s)))
                 (OF.finSum nEqs (fun e => OF.mul (lam e) (bEq e))) := by
        congr 1
        have h2 : ∀ v : Fin nVars,
            OF.mul (x v) (OF.add (z v) (OF.finSum nShad (fun s => OF.mul (S s v) (u s)))) =
            OF.finSum nEqs (fun e => OF.mul (x v) (OF.mul (E e v) (lam e))) := by
          intro v; rw [← hDualEq v, OF.finSum_mul_left]
        rw [OF.finSum_ext h2, OF.finSum_swap]
        apply OF.finSum_ext; intro e
        rw [← hxEq e, OF.finSum_mul_left]
        apply OF.finSum_ext; intro v
        rw [← OF.mul_assoc (x v) (E e v) (lam e), OF.mul_comm (x v) (E e v),
            OF.mul_comm (OF.mul (E e v) (x v)) (lam e)]
  rw [hSum_eq] at hLhs_nn
  exact OF.lt_zero_contr_nonneg hObjNeg hLhs_nn

def checkLinearShadowRat (nVars nEqs nShad : Nat)
    (E : Mat RawRat nEqs nVars) (bEq : Vec RawRat nEqs)
    (S : Mat RawRat nShad nVars) (s0 : Vec RawRat nShad)
    (lam : Vec RawRat nEqs) (u : Vec RawRat nShad) (z : Vec RawRat nVars) : Bool :=
  allFinBool nShad (fun s => if hs : s < nShad then RawRat.nonnegBool (u ⟨s, hs⟩) else true) &&
  allFinBool nVars (fun v =>
    if hv : v < nVars then
      let vF : Fin nVars := ⟨v, hv⟩
      RawRat.nonnegBool (z vF) &&
      let lhs := rawRatSum nEqs (fun e => RawRat.mul (E e vF) (lam e))
      let rhs := RawRat.add (z vF) (rawRatSum nShad (fun s => RawRat.mul (S s vF) (u s)))
      RawRat.eqBool lhs rhs
    else true) &&
  let obj := RawRat.add (rawRatSum nShad (fun s => RawRat.mul (s0 s) (u s)))
                        (rawRatSum nEqs (fun e => RawRat.mul (lam e) (bEq e)))
  RawRat.posBool (RawRat.neg obj)

theorem checkLinearShadowRat_infeasible {F : Type} (OF : OrderedFieldSpec F)
    {nVars nEqs nShad : Nat}
    {E : Mat RawRat nEqs nVars} {bEq : Vec RawRat nEqs}
    {S : Mat RawRat nShad nVars} {s0 : Vec RawRat nShad}
    {lam : Vec RawRat nEqs} {u : Vec RawRat nShad} {z : Vec RawRat nVars}
    (hCert : checkLinearShadowRat nVars nEqs nShad E bEq S s0 lam u z = true)
    (hPrimal : IsLinearShadowPrimal OF (evalMatQ OF E) (evalVecQ OF bEq) (evalMatQ OF S) (evalVecQ OF s0)) :
    False := by
  dsimp only [checkLinearShadowRat] at hCert
  have h1 := Bool.and_eq_true _ _ |>.mp hCert
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have hallU := allFinBool_sound h2.1
  have hallV := allFinBool_sound h2.2
  have hObjPos : OF.pos (OF.neg (OF.add
      (OF.finSum nShad (fun s => OF.mul (evalVecQ OF s0 s) (evalVecQ OF u s)))
      (OF.finSum nEqs (fun e => OF.mul (evalVecQ OF lam e) (evalVecQ OF bEq e))))) := by
    have hPOF := (RatQ.evalQ_pos_iff OF _).mpr (RatQ.posBool_sound h1.2)
    rw [RatQ.mk_neg, RatQ.evalQ_neg, RatQ.mk_add, RatQ.evalQ_add,
        evalQ_rawRatSum, evalQ_rawRatSum] at hPOF
    have hS : (fun k => RatQ.evalQ OF (RatQ.mk (RawRat.mul (s0 k) (u k)))) =
              (fun s => OF.mul (evalVecQ OF s0 s) (evalVecQ OF u s)) := by
      funext s; dsimp only [evalVecQ]; rw [RatQ.mk_mul, RatQ.evalQ_mul]
    have hL : (fun k => RatQ.evalQ OF (RatQ.mk (RawRat.mul (lam k) (bEq k)))) =
              (fun e => OF.mul (evalVecQ OF lam e) (evalVecQ OF bEq e)) := by
      funext e; dsimp only [evalVecQ]; rw [RatQ.mk_mul, RatQ.evalQ_mul]
    rw [hS, hL] at hPOF
    exact hPOF
  refine linear_shadow_infeasible OF hPrimal (evalVecQ OF lam) (evalVecQ OF u) (evalVecQ OF z)
    ?_ ?_ ?_ (OF.lt_zero_of_neg_pos hObjPos)
  · intro s
    have hs := hallU s.val s.isLt
    rw [dif_pos s.isLt] at hs
    exact (RatQ.evalQ_nonneg_iff OF _).mpr (RatQ.nonnegBool_sound hs)
  · intro v
    have hv := hallV v.val v.isLt
    rw [dif_pos v.isLt] at hv
    exact (RatQ.evalQ_nonneg_iff OF _).mpr (RatQ.nonnegBool_sound (Bool.and_eq_true _ _ |>.mp hv).1)
  · intro v
    have hv := hallV v.val v.isLt
    rw [dif_pos v.isLt] at hv
    have heq := RatQ.eq_of_eqBool (Bool.and_eq_true _ _ |>.mp hv).2
    dsimp only [evalMatQ, evalVecQ]
    have hL : OF.finSum nEqs (fun e => OF.mul (RatQ.evalQ OF (RatQ.mk (E e v))) (RatQ.evalQ OF (RatQ.mk (lam e)))) =
              RatQ.evalQ OF (RatQ.mk (rawRatSum nEqs (fun e => RawRat.mul (E e v) (lam e)))) := by
      rw [evalQ_rawRatSum]
      apply OF.finSum_ext; intro e
      rw [RatQ.mk_mul, RatQ.evalQ_mul]
    have hR : RatQ.evalQ OF (RatQ.mk (RawRat.add (z v) (rawRatSum nShad (fun s => RawRat.mul (S s v) (u s))))) =
              OF.add (RatQ.evalQ OF (RatQ.mk (z v)))
                     (OF.finSum nShad (fun s => OF.mul (RatQ.evalQ OF (RatQ.mk (S s v))) (RatQ.evalQ OF (RatQ.mk (u s))))) := by
      rw [RatQ.mk_add, RatQ.evalQ_add, evalQ_rawRatSum]
      congr 1; apply OF.finSum_ext; intro s
      rw [RatQ.mk_mul, RatQ.evalQ_mul]
    rw [hL, heq, hR]

/-! ## Fast Zero-Short-Circuit & Sparse-Term SDP Dual Checkers -/

private theorem boolAndL {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true _ _ |>.mp h).1

private theorem boolAndR {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

def rawRatAddFast (a b : RawRat) : RawRat :=
  if a.num == 0 then b else if b.num == 0 then a else RawRat.add a b

def rawRatMulFast (a b : RawRat) : RawRat :=
  if a.num == 0 || b.num == 0 then RawRat.zero else RawRat.mul a b

private theorem mk_rawRat_num_zero {a : RawRat} (h : a.num = 0) : RatQ.mk a = RatQ.zero := by
  apply Quotient.sound
  change RawRat.eqv a RawRat.zero
  dsimp only [RawRat.eqv, RawRat.zero]
  rw [h]; simp

theorem mk_rawRatAddFast (a b : RawRat) :
    RatQ.mk (rawRatAddFast a b) = RatQ.add (RatQ.mk a) (RatQ.mk b) := by
  dsimp only [rawRatAddFast]
  by_cases ha : a.num = 0
  · rw [if_pos (beq_iff_eq.mpr ha), mk_rawRat_num_zero ha]
    change RatQ.mk b = RatQ.add (RatQ.mk RawRat.zero) (RatQ.mk b)
    rw [← RatQ.mk_add, RawRat.add]
    symm; apply Quotient.sound
    have hnorm : RawRat.eqv (RawRat.mk (0 * b.denInt + b.num * 1) (1 * b.denNat - 1)).norm
        (RawRat.mk (0 * b.denInt + b.num * 1) (1 * b.denNat - 1)) :=
      RawRat.norm_eqv _
    refine RawRat.eqv_trans hnorm ?_
    dsimp only [RawRat.eqv, RawRat.denInt, RawRat.denNat]
    have hb1 : (((1 * (b.denPred + 1) - 1 : Nat) : Int) + 1) = (b.denPred : Int) + 1 := by omega
    rw [hb1, Int.zero_mul, Int.zero_add, Int.mul_one]
  · rw [if_neg (by rw [beq_false_of_ne ha]; exact Bool.noConfusion)]
    by_cases hb : b.num = 0
    · rw [if_pos (beq_iff_eq.mpr hb), mk_rawRat_num_zero hb]
      change RatQ.mk a = RatQ.add (RatQ.mk a) (RatQ.mk RawRat.zero)
      rw [← RatQ.mk_add, RawRat.add]
      symm; apply Quotient.sound
      have hnorm : RawRat.eqv (RawRat.mk (a.num * 1 + 0 * a.denInt) (a.denNat * 1 - 1)).norm
          (RawRat.mk (a.num * 1 + 0 * a.denInt) (a.denNat * 1 - 1)) :=
        RawRat.norm_eqv _
      refine RawRat.eqv_trans hnorm ?_
      dsimp only [RawRat.eqv, RawRat.denInt, RawRat.denNat]
      have ha1 : (((a.denPred + 1) * 1 - 1 : Nat) : Int) + 1 = (a.denPred : Int) + 1 := by omega
      rw [ha1, Int.zero_mul, Int.add_zero, Int.mul_one]
    · rw [if_neg (by rw [beq_false_of_ne hb]; exact Bool.noConfusion), RatQ.mk_add]

theorem mk_rawRatMulFast (a b : RawRat) :
    RatQ.mk (rawRatMulFast a b) = RatQ.mul (RatQ.mk a) (RatQ.mk b) := by
  dsimp only [rawRatMulFast]
  by_cases ha : a.num = 0
  · have hc : (a.num == 0 || b.num == 0) = true := by rw [beq_iff_eq.mpr ha]; rfl
    rw [if_pos hc, ← RatQ.mk_mul, RawRat.mul]
    apply Quotient.sound
    have hnorm : RawRat.eqv (RawRat.mk (a.num * b.num) (a.denNat * b.denNat - 1)).norm
        (RawRat.mk (a.num * b.num) (a.denNat * b.denNat - 1)) :=
      RawRat.norm_eqv _
    refine RawRat.eqv_trans ?_ (RawRat.eqv_symm hnorm)
    dsimp only [RawRat.eqv, RawRat.zero]
    rw [ha]; simp
  · by_cases hb : b.num = 0
    · have hc : (a.num == 0 || b.num == 0) = true := by
        rw [beq_false_of_ne ha, beq_iff_eq.mpr hb]; rfl
      rw [if_pos hc, ← RatQ.mk_mul, RawRat.mul]
      apply Quotient.sound
      have hnorm : RawRat.eqv (RawRat.mk (a.num * b.num) (a.denNat * b.denNat - 1)).norm
          (RawRat.mk (a.num * b.num) (a.denNat * b.denNat - 1)) :=
        RawRat.norm_eqv _
      refine RawRat.eqv_trans ?_ (RawRat.eqv_symm hnorm)
      dsimp only [RawRat.eqv, RawRat.zero]
      rw [hb]; simp
    · have hc : (a.num == 0 || b.num == 0) = false := by
        rw [beq_false_of_ne ha, beq_false_of_ne hb]; rfl
      rw [if_neg (by rw [hc]; exact Bool.noConfusion), RatQ.mk_mul]

theorem evalQ_rawRatAddFast {F : Type} (OF : OrderedFieldSpec F) (a b : RawRat) :
    RatQ.evalQ OF (RatQ.mk (rawRatAddFast a b)) =
    OF.add (RatQ.evalQ OF (RatQ.mk a)) (RatQ.evalQ OF (RatQ.mk b)) := by
  rw [mk_rawRatAddFast, RatQ.evalQ_add]

theorem evalQ_rawRatMulFast {F : Type} (OF : OrderedFieldSpec F) (a b : RawRat) :
    RatQ.evalQ OF (RatQ.mk (rawRatMulFast a b)) =
    OF.mul (RatQ.evalQ OF (RatQ.mk a)) (RatQ.evalQ OF (RatQ.mk b)) := by
  rw [mk_rawRatMulFast, RatQ.evalQ_mul]

def rawRatSumFast : (n : Nat) → (Fin n → RawRat) → RawRat
  | 0, _ => RawRat.zero
  | n' + 1, f =>
    rawRatAddFast (rawRatSumFast n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                  (f ⟨n', Nat.lt_succ_self n'⟩)

theorem evalQ_rawRatSumFast {F : Type} (OF : OrderedFieldSpec F) :
    ∀ (n : Nat) (f : Fin n → RawRat),
      RatQ.evalQ OF (RatQ.mk (rawRatSumFast n f)) =
      OF.finSum n (fun k => RatQ.evalQ OF (RatQ.mk (f k)))
  | 0, _ => RatQ.evalQ_zero OF
  | n' + 1, f => by
    simp only [rawRatSumFast, CommRingSpec.finSum]
    rw [evalQ_rawRatAddFast, evalQ_rawRatSumFast OF n' _]

def rawRatMatInnerFast (m : Nat) (A B : Mat RawRat m m) : RawRat :=
  rawRatSumFast m (fun i => rawRatSumFast m (fun j => rawRatMulFast (A i j) (B i j)))

theorem evalQ_rawRatMatInnerFast {F : Type} (OF : OrderedFieldSpec F) {m : Nat}
    (A B : Mat RawRat m m) :
    RatQ.evalQ OF (RatQ.mk (rawRatMatInnerFast m A B)) =
    matInner OF.toCommRingSpec (evalMatQ OF A) (evalMatQ OF B) := by
  dsimp only [rawRatMatInnerFast, matInner, evalMatQ]
  rw [evalQ_rawRatSumFast]
  apply OF.finSum_ext; intro i
  rw [evalQ_rawRatSumFast]
  apply OF.finSum_ext; intro j
  exact evalQ_rawRatMulFast OF _ _

def rawQuadAddFast (a b : RawQuad) : RawQuad :=
  ⟨rawRatAddFast a.re b.re, rawRatAddFast a.im b.im⟩

def rawQuadMulFast (rad : Nat) (a b : RawQuad) : RawQuad :=
  let mRat := RawRat.ofInt (Int.ofNat rad)
  ⟨rawRatAddFast (rawRatMulFast a.re b.re) (rawRatMulFast mRat (rawRatMulFast a.im b.im)),
   rawRatAddFast (rawRatMulFast a.re b.im) (rawRatMulFast a.im b.re)⟩

theorem evalQuad_rawQuadAddFast {F : Type} (OF : OrderedFieldSpec F) (rho : F) (a b : RawQuad) :
    RawQuad.evalQuad OF rho (rawQuadAddFast a b) =
    OF.add (RawQuad.evalQuad OF rho a) (RawQuad.evalQuad OF rho b) := by
  dsimp only [RawQuad.evalQuad, rawQuadAddFast]
  rw [mk_rawRatAddFast, mk_rawRatAddFast]
  exact RawQuad.evalQuad_add OF rho a b

theorem evalQuad_rawQuadMulFast {F : Type} (OF : OrderedFieldSpec F) {rad : Nat} {rho : F}
    (hrho : OF.mul rho rho = OF.ofNat rad) (a b : RawQuad) :
    RawQuad.evalQuad OF rho (rawQuadMulFast rad a b) =
    OF.mul (RawQuad.evalQuad OF rho a) (RawQuad.evalQuad OF rho b) := by
  dsimp only [RawQuad.evalQuad, rawQuadMulFast]
  simp only [mk_rawRatAddFast, mk_rawRatMulFast]
  exact RawQuad.evalQuad_mul OF hrho a b

def rawQuadSumFast : (n : Nat) → (Fin n → RawQuad) → RawQuad
  | 0, _ => RawQuad.zero
  | n' + 1, f =>
    rawQuadAddFast (rawQuadSumFast n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                   (f ⟨n', Nat.lt_succ_self n'⟩)

theorem evalQuad_rawQuadSumFast {F : Type} (OF : OrderedFieldSpec F) (rho : F) :
    ∀ (n : Nat) (f : Fin n → RawQuad),
      RawQuad.evalQuad OF rho (rawQuadSumFast n f) =
      OF.finSum n (fun k => RawQuad.evalQuad OF rho (f k))
  | 0, _ => RawQuad.evalQuad_zero OF rho
  | n' + 1, f => by
    simp only [rawQuadSumFast, CommRingSpec.finSum]
    rw [evalQuad_rawQuadAddFast, evalQuad_rawQuadSumFast OF rho n' _]

private theorem finSum_cast_eq {F : Type} (R : CommRingSpec F) :
    ∀ {m n : Nat} (h : m = n) (f : Fin m → F),
      R.finSum m f = R.finSum n (fun k => f ⟨k.val, by omega⟩)
  | _, _, rfl, f => by apply R.finSum_ext; intro k; rfl

private theorem finSum_trunc_add {F : Type} (R : CommRingSpec F) :
    ∀ (a b : Nat) (f : Fin (a + b) → F),
      (∀ k : Fin (a + b), a ≤ k.val → f k = R.zero) →
      R.finSum (a + b) f = R.finSum a (fun i => f ⟨i.val, by omega⟩)
  | _, 0, f, _ => by
    apply R.finSum_ext; intro i; rfl
  | a, b' + 1, f, hzero => by
    change R.add (R.finSum (a + b') (fun i => f ⟨i.val, by omega⟩)) (f ⟨a + b', by omega⟩) = _
    have hge : a ≤ (⟨a + b', by omega⟩ : Fin (a + (b' + 1))).val := Nat.le_add_right a b'
    rw [hzero ⟨a + b', by omega⟩ hge, R.add_comm, R.zero_add]
    exact finSum_trunc_add R a b' (fun i => f ⟨i.val, by omega⟩)
      (fun k hk => hzero ⟨k.val, by omega⟩ hk)

private theorem finSum_trunc_le {F : Type} (R : CommRingSpec F) {m a : Nat}
    (ham : a ≤ m) (f : Fin m → F) (hzero : ∀ k : Fin m, a ≤ k.val → f k = R.zero) :
    R.finSum m f = R.finSum a (fun i => f ⟨i.val, by omega⟩) := by
  have hm : m = a + (m - a) := (Nat.add_sub_of_le ham).symm
  rw [finSum_cast_eq R hm f]
  exact finSum_trunc_add R a (m - a) _ (fun k hk => hzero ⟨k.val, by omega⟩ hk)

def checkLdltBlockRatFast (m : Nat) (Z L : Mat RawRat m m) (D : Vec RawRat m) : Bool :=
  allFinBool m (fun i =>
    if hi : i < m then
      RawRat.posBool (D ⟨i, hi⟩) &&
      RawRat.eqBool (L ⟨i, hi⟩ ⟨i, hi⟩) RawRat.one &&
      allFinBool m (fun j =>
        if hj : j < m then
          if i < j then
            RawRat.eqBool (L ⟨i, hi⟩ ⟨j, hj⟩) RawRat.zero &&
            RawRat.eqBool (Z ⟨i, hi⟩ ⟨j, hj⟩) (Z ⟨j, hj⟩ ⟨i, hi⟩)
          else
            let acc := rawRatSumFast (j + 1) (fun k =>
              let kF : Fin m := ⟨k.val, Nat.lt_of_lt_of_le k.isLt hj⟩
              let lik := L ⟨i, hi⟩ kF
              let ljk := L ⟨j, hj⟩ kF
              if lik.num == 0 || ljk.num == 0 then RawRat.zero
              else rawRatMulFast (rawRatMulFast lik (D kF)) ljk)
            RawRat.eqBool (Z ⟨i, hi⟩ ⟨j, hj⟩) acc
        else true)
    else true)

theorem checkLdltBlockRatFast_gram_nonneg {F : Type} (OF : OrderedFieldSpec F) {m : Nat}
    {Z L : Mat RawRat m m} {D : Vec RawRat m}
    (h : checkLdltBlockRatFast m Z L D = true)
    {X : Mat F m m} (hX : IsGramPsd OF.toCommRingSpec X) :
    OF.nonneg (matInner OF.toCommRingSpec (evalMatQ OF Z) X) := by
  dsimp only [checkLdltBlockRatFast] at h
  have hallI := allFinBool_sound h
  have hDnn : ∀ k : Fin m, OF.nonneg (evalVecQ OF D k) := fun k => by
    have hk := hallI k.val k.isLt
    rw [dif_pos k.isLt] at hk
    have hpos := (RatQ.evalQ_pos_iff OF _).mpr (RatQ.posBool_sound (boolAndL (boolAndL hk)))
    exact (OF.pos_iff _ |>.mp hpos).1
  have hLUpper : ∀ i j : Fin m, i.val < j.val → evalMatQ OF L i j = OF.zero := fun i j hij => by
    have hi := hallI i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have hj := allFinBool_sound (boolAndR hi) j.val j.isLt
    rw [dif_pos j.isLt, if_pos hij] at hj
    have heq := RatQ.eq_of_eqBool (boolAndL hj)
    have hres : evalMatQ OF L i j = RatQ.evalQ OF RatQ.zero := by
      dsimp only [evalMatQ]; rw [heq]; rfl
    rw [hres, RatQ.evalQ_zero]
  have hLowerEq : ∀ i j : Fin m, j.val ≤ i.val →
      evalMatQ OF Z i j =
      OF.finSum m (fun k => OF.mul (OF.mul (evalMatQ OF L i k) (evalVecQ OF D k)) (evalMatQ OF L j k)) := by
    intro i j hji
    have hi := hallI i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have hj := allFinBool_sound (boolAndR hi) j.val j.isLt
    have hij_not : ¬ (i.val < j.val) := by omega
    rw [dif_pos j.isLt, if_neg hij_not] at hj
    have heq := RatQ.eq_of_eqBool hj
    have hZeval := congrArg (RatQ.evalQ OF) heq
    have hZlhs : evalMatQ OF Z i j =
        RatQ.evalQ OF (RatQ.mk (Z ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩)) := rfl
    rw [hZlhs, hZeval, evalQ_rawRatSumFast]
    symm
    rw [finSum_trunc_le OF.toCommRingSpec (a := j.val + 1) j.isLt _ (fun k hk => by
      rw [hLUpper j k hk, OF.mul_zero])]
    apply OF.finSum_ext; intro k
    dsimp only
    let kF : Fin m := ⟨k.val, Nat.lt_of_lt_of_le k.isLt j.isLt⟩
    by_cases hlik : (L i kF).num = 0
    · have hc : ((L i kF).num == 0 || (L j kF).num == 0) = true := by rw [beq_iff_eq.mpr hlik]; rfl
      have hz0 : RatQ.evalQ OF (RatQ.mk RawRat.zero) = OF.zero := RatQ.evalQ_zero OF
      rw [if_pos hc, hz0]
      have h0 : evalMatQ OF L i kF = OF.zero := by
        dsimp only [evalMatQ]; rw [mk_rawRat_num_zero hlik, RatQ.evalQ_zero]
      change OF.mul (OF.mul (evalMatQ OF L i kF) (evalVecQ OF D kF)) (evalMatQ OF L j kF) = OF.zero
      rw [h0, OF.zero_mul, OF.zero_mul]
    · by_cases hljk : (L j kF).num = 0
      · have hc : ((L i kF).num == 0 || (L j kF).num == 0) = true := by
          rw [beq_false_of_ne hlik, beq_iff_eq.mpr hljk]; rfl
        have hz0 : RatQ.evalQ OF (RatQ.mk RawRat.zero) = OF.zero := RatQ.evalQ_zero OF
        rw [if_pos hc, hz0]
        have h0 : evalMatQ OF L j kF = OF.zero := by
          dsimp only [evalMatQ]; rw [mk_rawRat_num_zero hljk, RatQ.evalQ_zero]
        change OF.mul (OF.mul (evalMatQ OF L i kF) (evalVecQ OF D kF)) (evalMatQ OF L j kF) = OF.zero
        rw [h0, OF.mul_zero]
      · have hc : ((L i kF).num == 0 || (L j kF).num == 0) = false := by
          rw [beq_false_of_ne hlik, beq_false_of_ne hljk]; rfl
        rw [if_neg (by rw [hc]; exact Bool.noConfusion)]
        rw [evalQ_rawRatMulFast, evalQ_rawRatMulFast]
        rfl
  have hLdlt : IsLdltDecomp OF.toCommRingSpec (evalMatQ OF Z) (evalMatQ OF L) (evalVecQ OF D) := by
    intro i j
    by_cases hij : i.val < j.val
    · have hi := hallI i.val i.isLt
      rw [dif_pos i.isLt] at hi
      have hj := allFinBool_sound (boolAndR hi) j.val j.isLt
      rw [dif_pos j.isLt, if_pos hij] at hj
      have hZsym : evalMatQ OF Z i j = evalMatQ OF Z j i := by
        dsimp only [evalMatQ]; exact congrArg (RatQ.evalQ OF) (RatQ.eq_of_eqBool (boolAndR hj))
      rw [hZsym, hLowerEq j i (by omega)]
      apply OF.finSum_ext; intro k
      rw [OF.mul_assoc, OF.mul_comm (evalVecQ OF D k) (evalMatQ OF L i k), ← OF.mul_assoc,
          OF.mul_comm (evalMatQ OF L j k) (evalMatQ OF L i k),
          OF.mul_assoc, OF.mul_comm (evalMatQ OF L j k) (evalVecQ OF D k), ← OF.mul_assoc]
    · exact hLowerEq i j (by omega)
  exact ldlt_gram_inner_nonneg OF hDnn hLdlt hX

def checkLdltBlockQuadFast (rad dim : Nat) (Z L : Mat RawQuad dim dim) (D : Vec RawQuad dim) : Bool :=
  allFinBool dim (fun i =>
    if hi : i < dim then
      RawQuad.posBool rad (D ⟨i, hi⟩) &&
      RawQuad.eqBool (L ⟨i, hi⟩ ⟨i, hi⟩) RawQuad.one &&
      allFinBool dim (fun j =>
        if hj : j < dim then
          if i < j then
            RawQuad.eqBool (L ⟨i, hi⟩ ⟨j, hj⟩) RawQuad.zero &&
            RawQuad.eqBool (Z ⟨i, hi⟩ ⟨j, hj⟩) (Z ⟨j, hj⟩ ⟨i, hi⟩)
          else
            let acc := rawQuadSumFast (j + 1) (fun k =>
              let kF : Fin dim := ⟨k.val, Nat.lt_of_lt_of_le k.isLt hj⟩
              let lik := L ⟨i, hi⟩ kF
              let ljk := L ⟨j, hj⟩ kF
              if (lik.re.num == 0 && lik.im.num == 0) || (ljk.re.num == 0 && ljk.im.num == 0) then
                RawQuad.zero
              else rawQuadMulFast rad (rawQuadMulFast rad lik (D kF)) ljk)
            RawQuad.eqBool (Z ⟨i, hi⟩ ⟨j, hj⟩) acc
        else true)
    else true)

private theorem evalQuad_re_im_zero {F : Type} (OF : OrderedFieldSpec F) (rho : F)
    {a : RawQuad} (hre : a.re.num = 0) (him : a.im.num = 0) :
    RawQuad.evalQuad OF rho a = OF.zero := by
  dsimp only [RawQuad.evalQuad]
  rw [mk_rawRat_num_zero hre, mk_rawRat_num_zero him, RatQ.evalQ_zero, OF.zero_mul, OF.zero_add]

theorem checkLdltBlockQuadFast_gram_nonneg {F : Type} (OF : OrderedFieldSpec F)
    {rad dim : Nat} (hrad : rad ≥ 1) {rho : F}
    (hrho_nn : OF.nonneg rho) (hrho_sq : OF.mul rho rho = OF.ofNat rad)
    {Z L : Mat RawQuad dim dim} {D : Vec RawQuad dim}
    (h : checkLdltBlockQuadFast rad dim Z L D = true)
    {X : Mat F dim dim} (hX : IsGramPsd OF.toCommRingSpec X) :
    OF.nonneg (matInner OF.toCommRingSpec (evalMatQuad OF rho Z) X) := by
  dsimp only [checkLdltBlockQuadFast] at h
  have hallI := allFinBool_sound h
  have hDnn : ∀ k : Fin dim, OF.nonneg (evalVecQuad OF rho D k) := fun k => by
    have hk := hallI k.val k.isLt
    rw [dif_pos k.isLt] at hk
    have hpos := RawQuad.posBool_sound OF hrad hrho_nn hrho_sq (boolAndL (boolAndL hk))
    exact (OF.pos_iff _ |>.mp hpos).1
  have hLUpper : ∀ i j : Fin dim, i.val < j.val → evalMatQuad OF rho L i j = OF.zero := fun i j hij => by
    have hi := hallI i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have hj := allFinBool_sound (boolAndR hi) j.val j.isLt
    rw [dif_pos j.isLt, if_pos hij] at hj
    have heq := RawQuad.evalQuad_eq OF rho (boolAndL hj)
    dsimp only [evalMatQuad]; rw [heq, RawQuad.evalQuad_zero]
  have hLowerEq : ∀ i j : Fin dim, j.val ≤ i.val →
      evalMatQuad OF rho Z i j =
      OF.finSum dim (fun k => OF.mul (OF.mul (evalMatQuad OF rho L i k) (evalVecQuad OF rho D k))
                                     (evalMatQuad OF rho L j k)) := by
    intro i j hji
    have hi := hallI i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have hj := allFinBool_sound (boolAndR hi) j.val j.isLt
    have hij_not : ¬ (i.val < j.val) := by omega
    rw [dif_pos j.isLt, if_neg hij_not] at hj
    have hZeval := RawQuad.evalQuad_eq OF rho hj
    have hZlhs : evalMatQuad OF rho Z i j =
        RawQuad.evalQuad OF rho (Z ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩) := rfl
    rw [hZlhs, hZeval, evalQuad_rawQuadSumFast]
    symm
    rw [finSum_trunc_le OF.toCommRingSpec (a := j.val + 1) j.isLt _ (fun k hk => by
      rw [hLUpper j k hk, OF.mul_zero])]
    apply OF.finSum_ext; intro k
    dsimp only
    let kF : Fin dim := ⟨k.val, Nat.lt_of_lt_of_le k.isLt j.isLt⟩
    by_cases hlik : (L i kF).re.num = 0 ∧ (L i kF).im.num = 0
    · have hc : ((L i kF).re.num == 0 && (L i kF).im.num == 0) = true := by
        rw [beq_iff_eq.mpr hlik.1, beq_iff_eq.mpr hlik.2]; rfl
      have hcor : (((L i kF).re.num == 0 && (L i kF).im.num == 0) ||
                   ((L j kF).re.num == 0 && (L j kF).im.num == 0)) = true := by rw [hc]; rfl
      rw [if_pos hcor, RawQuad.evalQuad_zero]
      have h0 : evalMatQuad OF rho L i kF = OF.zero := evalQuad_re_im_zero OF rho hlik.1 hlik.2
      rw [h0, OF.zero_mul, OF.zero_mul]
    · by_cases hljk : (L j kF).re.num = 0 ∧ (L j kF).im.num = 0
      · have hci : ((L i kF).re.num == 0 && (L i kF).im.num == 0) = false := by
          cases h1 : (L i kF).re.num == 0
          · rfl
          · have h2 : (L i kF).im.num ≠ 0 := fun him => hlik ⟨beq_iff_eq.mp h1, him⟩
            rw [beq_false_of_ne h2]; rfl
        have hcj : ((L j kF).re.num == 0 && (L j kF).im.num == 0) = true := by
          rw [beq_iff_eq.mpr hljk.1, beq_iff_eq.mpr hljk.2]; rfl
        have hcor : (((L i kF).re.num == 0 && (L i kF).im.num == 0) ||
                     ((L j kF).re.num == 0 && (L j kF).im.num == 0)) = true := by rw [hci, hcj]; rfl
        rw [if_pos hcor, RawQuad.evalQuad_zero]
        have h0 : evalMatQuad OF rho L j kF = OF.zero := evalQuad_re_im_zero OF rho hljk.1 hljk.2
        rw [h0, OF.mul_zero]
      · have hci : ((L i kF).re.num == 0 && (L i kF).im.num == 0) = false := by
          cases h1 : (L i kF).re.num == 0
          · rfl
          · have h2 : (L i kF).im.num ≠ 0 := fun him => hlik ⟨beq_iff_eq.mp h1, him⟩
            rw [beq_false_of_ne h2]; rfl
        have hcj : ((L j kF).re.num == 0 && (L j kF).im.num == 0) = false := by
          cases h1 : (L j kF).re.num == 0
          · rfl
          · have h2 : (L j kF).im.num ≠ 0 := fun him => hljk ⟨beq_iff_eq.mp h1, him⟩
            rw [beq_false_of_ne h2]; rfl
        have hcor : (((L i kF).re.num == 0 && (L i kF).im.num == 0) ||
                     ((L j kF).re.num == 0 && (L j kF).im.num == 0)) = false := by rw [hci, hcj]; rfl
        rw [if_neg (by rw [hcor]; exact Bool.noConfusion)]
        rw [evalQuad_rawQuadMulFast OF hrho_sq, evalQuad_rawQuadMulFast OF hrho_sq]
        rfl
  have hLdlt : IsLdltDecomp OF.toCommRingSpec (evalMatQuad OF rho Z) (evalMatQuad OF rho L)
      (evalVecQuad OF rho D) := by
    intro i j
    by_cases hij : i.val < j.val
    · have hi := hallI i.val i.isLt
      rw [dif_pos i.isLt] at hi
      have hj := allFinBool_sound (boolAndR hi) j.val j.isLt
      rw [dif_pos j.isLt, if_pos hij] at hj
      have hZsym := RawQuad.evalQuad_eq OF rho (boolAndR hj)
      change evalMatQuad OF rho Z i j = evalMatQuad OF rho Z j i at hZsym
      rw [hZsym, hLowerEq j i (by omega)]
      apply OF.finSum_ext; intro k
      rw [OF.mul_assoc, OF.mul_comm (evalVecQuad OF rho D k) (evalMatQuad OF rho L i k), ← OF.mul_assoc,
          OF.mul_comm (evalMatQuad OF rho L j k) (evalMatQuad OF rho L i k),
          OF.mul_assoc, OF.mul_comm (evalMatQuad OF rho L j k) (evalVecQuad OF rho D k), ← OF.mul_assoc]
    · exact hLowerEq i j (by omega)
  exact ldlt_gram_inner_nonneg OF hDnn hLdlt hX

private def listUpdateAt {α : Type} : Nat → (α → α) → List α → List α
  | _, _, [] => []
  | 0, f, x :: xs => f x :: xs
  | n + 1, f, x :: xs => x :: listUpdateAt n f xs

private theorem listUpdateAt_length {α : Type} :
    ∀ (n : Nat) (f : α → α) (xs : List α), (listUpdateAt n f xs).length = xs.length
  | n, _, [] => by cases n <;> rfl
  | 0, _, _ :: _ => rfl
  | n + 1, f, _ :: xs => by dsimp only [listUpdateAt]; simp [listUpdateAt_length n f xs]

private theorem listUpdateAt_getD {α : Type} (da : α) :
    ∀ (n i : Nat) (f : α → α) (xs : List α),
      (listUpdateAt n f xs).getD i da =
        if _ : i = n ∧ n < xs.length then f (xs.getD n da) else xs.getD i da
  | n, _, _, [] => by
    cases n <;> dsimp only [listUpdateAt] <;> rw [dif_neg (by intro h; simp at h)]
  | 0, 0, _, _ :: _ => by
    dsimp only [listUpdateAt]
    rw [dif_pos (by simp)]; rfl
  | 0, i + 1, _, _ :: _ => by
    dsimp only [listUpdateAt]
    rw [dif_neg (by intro h; omega)]; rfl
  | n + 1, 0, _, _ :: _ => by
    dsimp only [listUpdateAt]
    rw [dif_neg (by intro h; omega)]; rfl
  | n + 1, i + 1, f, x :: xs => by
    dsimp only [listUpdateAt]
    have hstep : (x :: listUpdateAt n f xs).getD (i + 1) da = (listUpdateAt n f xs).getD i da := rfl
    rw [hstep, listUpdateAt_getD da n i f xs]
    by_cases h : i = n ∧ n < xs.length
    · rw [dif_pos h, dif_pos (by simp; omega)]; rfl
    · rw [dif_neg h, dif_neg (by simp; omega)]; rfl

private def addMatCell {α : Type} (addFn : α → α → α) (rows : List (List α))
    (r c : Nat) (val : α) : List (List α) :=
  listUpdateAt r (fun row => listUpdateAt c (fun cur => addFn cur val) row) rows

private def matRowAux {α : Type} (m n : Nat) (M : Mat α m n) (r : Nat) : Nat → Nat → List α
  | 0, _ => []
  | cf + 1, c =>
    if hc : c < n then
      if hr : r < m then M ⟨r, hr⟩ ⟨c, hc⟩ :: matRowAux m n M r cf (c + 1) else []
    else []

private def matToRowsAux {α : Type} (m n : Nat) (M : Mat α m n) : Nat → Nat → List (List α)
  | 0, _ => []
  | fuel + 1, r =>
    if r < m then matRowAux m n M r n 0 :: matToRowsAux m n M fuel (r + 1) else []

private theorem matRowAux_len_getD {α : Type} (m n : Nat) (M : Mat α m n) (da : α)
    (r : Nat) (hr : r < m) :
    ∀ (cf c : Nat), c + cf ≤ n →
      (matRowAux m n M r cf c).length = cf ∧
      ∀ j, j < cf → ∀ hj : c + j < n, (matRowAux m n M r cf c).getD j da = M ⟨r, hr⟩ ⟨c + j, hj⟩
  | 0, _, _ => ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | cf' + 1, c, hle => by
    have hc : c < n := by omega
    have hrec := matRowAux_len_getD m n M da r hr cf' (c + 1) (by omega)
    constructor
    · unfold matRowAux
      rw [dif_pos hc, dif_pos hr, List.length_cons, hrec.1]
    · intro j hj hjn
      unfold matRowAux
      rw [dif_pos hc, dif_pos hr]
      cases j with
      | zero => rfl
      | succ j' =>
        have hstep : (M ⟨r, hr⟩ ⟨c, hc⟩ :: matRowAux m n M r cf' (c + 1)).getD (j' + 1) da =
            (matRowAux m n M r cf' (c + 1)).getD j' da := rfl
        have hidx : c + 1 + j' < n := by omega
        have hfin : (⟨c + 1 + j', hidx⟩ : Fin n) = ⟨c + (j' + 1), hjn⟩ := Fin.ext (by dsimp only; omega)
        rw [hstep, hrec.2 j' (Nat.lt_of_succ_lt_succ hj) hidx, hfin]

private theorem matToRowsAux_spec {α : Type} (m n : Nat) (M : Mat α m n) (da : α) :
    ∀ (fuel r : Nat), r + fuel ≤ m →
      (matToRowsAux m n M fuel r).length = fuel ∧
      (∀ i, i < fuel → ∀ hi : r + i < m, ((matToRowsAux m n M fuel r).getD i []).length = n ∧
        ∀ j (hj : j < n), ((matToRowsAux m n M fuel r).getD i []).getD j da = M ⟨r + i, hi⟩ ⟨j, hj⟩)
  | 0, _, _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | fuel + 1, r, hle => by
    have hr : r < m := by omega
    have hrec := matToRowsAux_spec m n M da fuel (r + 1) (by omega)
    have hrow := matRowAux_len_getD m n M da r hr n 0 (by omega)
    constructor
    · unfold matToRowsAux
      rw [if_pos hr, List.length_cons, hrec.1]
    · intro i hi hri
      unfold matToRowsAux
      rw [if_pos hr]
      cases i with
      | zero =>
        refine ⟨hrow.1, fun j hj => ?_⟩
        have h0 := hrow.2 j hj (by omega)
        have hf1 : (⟨r + 0, hri⟩ : Fin m) = ⟨r, hr⟩ := Fin.ext (by dsimp only; omega)
        have hf2 : (⟨0 + j, by omega⟩ : Fin n) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
        have hstep : (matRowAux m n M r n 0 :: matToRowsAux m n M fuel (r + 1)).getD 0 [] =
            matRowAux m n M r n 0 := rfl
        rw [hstep, h0, hf1, hf2]
      | succ i' =>
        have hri' : r + 1 + i' < m := by omega
        have hstep : ((matRowAux m n M r n 0 :: matToRowsAux m n M fuel (r + 1)).getD (i' + 1) []) =
            (matToRowsAux m n M fuel (r + 1)).getD i' [] := rfl
        have hsub := hrec.2 i' (Nat.lt_of_succ_lt_succ hi) hri'
        have hf1 : (⟨r + 1 + i', hri'⟩ : Fin m) = ⟨r + (i' + 1), hri⟩ := Fin.ext (by dsimp only; omega)
        rw [hstep]
        refine ⟨hsub.1, fun j hj => ?_⟩
        rw [hsub.2 j hj, hf1]

def sparseMatRat (nVars dim : Nat) :
    List (Nat × Nat × Nat × RawRat) → Fin nVars → Mat RawRat dim dim
  | [], _, _, _ => RawRat.zero
  | (v', r, c, coeff) :: ts, v, i, j =>
    let rest := sparseMatRat nVars dim ts v i j
    if v' == v.val && r == i.val && c == j.val then RawRat.add coeff rest else rest

private def foldSparseAyRat (nVars : Nat) (y : Vec RawRat nVars)
    (rows : List (List RawRat)) : List (Nat × Nat × Nat × RawRat) → List (List RawRat)
  | [] => rows
  | (v, r, c, coeff) :: ts =>
    if hv : v < nVars then
      foldSparseAyRat nVars y (addMatCell rawRatAddFast rows r c (rawRatMulFast (y ⟨v, hv⟩) coeff)) ts
    else rows

private theorem addMatCellRat_spec {F : Type} (OF : OrderedFieldSpec F) (dim : Nat)
    (rows : List (List RawRat)) (hLen : rows.length = dim)
    (hRowLen : ∀ r, r < dim → (rows.getD r []).length = dim)
    (r c : Nat) (hr : r < dim) (hc : c < dim) (val : RawRat) :
    let rows' := addMatCell rawRatAddFast rows r c val
    rows'.length = dim ∧
    (∀ r', r' < dim → (rows'.getD r' []).length = dim) ∧
    (∀ i j : Fin dim,
      RatQ.evalQ OF (RatQ.mk ((rows'.getD i.val []).getD j.val RawRat.zero)) =
      if i.val = r ∧ j.val = c then
        OF.add (RatQ.evalQ OF (RatQ.mk ((rows.getD i.val []).getD j.val RawRat.zero)))
               (RatQ.evalQ OF (RatQ.mk val))
      else
        RatQ.evalQ OF (RatQ.mk ((rows.getD i.val []).getD j.val RawRat.zero))) := by
  intro rows'
  have hLen' : rows'.length = dim := by
    dsimp only [rows', addMatCell]; rw [listUpdateAt_length, hLen]
  have hRowLen' : ∀ r', r' < dim → (rows'.getD r' []).length = dim := fun r' hr' => by
    dsimp only [rows', addMatCell]
    rw [listUpdateAt_getD [] r r']
    by_cases hEq : r' = r
    · rw [dif_pos ⟨hEq, hLen.symm ▸ hr⟩, listUpdateAt_length]; exact hRowLen r hr
    · rw [dif_neg (by intro h; exact hEq h.1)]; exact hRowLen r' hr'
  refine ⟨hLen', hRowLen', fun i j => ?_⟩
  dsimp only [rows', addMatCell]
  rw [listUpdateAt_getD [] r i.val]
  by_cases hi : i.val = r
  · rw [dif_pos ⟨hi, hLen.symm ▸ hr⟩]
    rw [listUpdateAt_getD RawRat.zero c j.val]
    by_cases hj : j.val = c
    · rw [dif_pos ⟨hj, (hRowLen r hr).symm ▸ hc⟩]
      rw [if_pos ⟨hi, hj⟩, evalQ_rawRatAddFast]
      simp [hi, hj]
    · rw [dif_neg (by intro h; exact hj h.1)]
      rw [if_neg (by intro h; exact hj h.2)]
      simp [hi]
  · rw [dif_neg (by intro h; exact hi h.1)]
    rw [if_neg (by intro h; exact hi h.1)]

private theorem foldSparseAyRat_sound {F : Type} (OF : OrderedFieldSpec F) (nVars dim : Nat)
    (y : Vec RawRat nVars) :
    ∀ (ts : List (Nat × Nat × Nat × RawRat)) (rows : List (List RawRat)),
      rows.length = dim →
      (∀ r, r < dim → (rows.getD r []).length = dim) →
      ts.all (fun t => decide (t.1 < nVars ∧ t.2.1 < dim ∧ t.2.2.1 < dim)) = true →
      let res := foldSparseAyRat nVars y rows ts
      res.length = dim ∧
      (∀ r, r < dim → (res.getD r []).length = dim) ∧
      (∀ i j : Fin dim,
        RatQ.evalQ OF (RatQ.mk ((res.getD i.val []).getD j.val RawRat.zero)) =
        OF.add (RatQ.evalQ OF (RatQ.mk ((rows.getD i.val []).getD j.val RawRat.zero)))
               (OF.finSum nVars (fun v =>
                 OF.mul (evalVecQ OF y v) (RatQ.evalQ OF (RatQ.mk (sparseMatRat nVars dim ts v i j))))))
  | [], rows, hLen, hRowLen, _ => by
    refine ⟨hLen, hRowLen, fun i j => ?_⟩
    dsimp only [foldSparseAyRat, sparseMatRat]
    have hzero : OF.finSum nVars (fun v => OF.mul (evalVecQ OF y v) (RatQ.evalQ OF (RatQ.mk RawRat.zero))) = OF.zero := by
      have hz0 : RatQ.evalQ OF (RatQ.mk RawRat.zero) = OF.zero := RatQ.evalQ_zero OF
      rw [OF.finSum_ext (fun v => by rw [hz0, OF.mul_zero]), OF.finSum_zero_fn]
    rw [hzero, OF.add_zero]
  | (v, r, c, coeff) :: ts, rows, hLen, hRowLen, hAll => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    obtain ⟨hv, hr, hc⟩ := of_decide_eq_true hAll.1
    dsimp only [foldSparseAyRat]
    rw [dif_pos hv]
    let term := rawRatMulFast (y ⟨v, hv⟩) coeff
    let rows1 := addMatCell rawRatAddFast rows r c term
    have hAdd := addMatCellRat_spec OF dim rows hLen hRowLen r c hr hc term
    have hRec := foldSparseAyRat_sound OF nVars dim y ts rows1 hAdd.1 hAdd.2.1 hAll.2
    refine ⟨hRec.1, hRec.2.1, fun i j => ?_⟩
    rw [hRec.2.2 i j, hAdd.2.2 i j]
    have hSplit : OF.finSum nVars (fun v' =>
        OF.mul (evalVecQ OF y v') (RatQ.evalQ OF (RatQ.mk (sparseMatRat nVars dim ((v, r, c, coeff) :: ts) v' i j)))) =
        OF.add (if i.val = r ∧ j.val = c then
                  OF.mul (evalVecQ OF y ⟨v, hv⟩) (RatQ.evalQ OF (RatQ.mk coeff))
                else OF.zero)
               (OF.finSum nVars (fun v' =>
                  OF.mul (evalVecQ OF y v') (RatQ.evalQ OF (RatQ.mk (sparseMatRat nVars dim ts v' i j))))) := by
      have hFun : ∀ v' : Fin nVars,
          OF.mul (evalVecQ OF y v') (RatQ.evalQ OF (RatQ.mk (sparseMatRat nVars dim ((v, r, c, coeff) :: ts) v' i j))) =
          OF.add (if hhit : v = v'.val ∧ r = i.val ∧ c = j.val then
                    OF.mul (evalVecQ OF y v') (RatQ.evalQ OF (RatQ.mk coeff))
                  else OF.zero)
                 (OF.mul (evalVecQ OF y v') (RatQ.evalQ OF (RatQ.mk (sparseMatRat nVars dim ts v' i j)))) := by
        intro v'
        dsimp only [sparseMatRat]
        by_cases hhit : v = v'.val ∧ r = i.val ∧ c = j.val
        · have hb : (v == v'.val && r == i.val && c == j.val) = true := by
            rw [beq_iff_eq.mpr hhit.1, beq_iff_eq.mpr hhit.2.1, beq_iff_eq.mpr hhit.2.2]; rfl
          rw [if_pos hb, dif_pos hhit, RatQ.mk_add, RatQ.evalQ_add, OF.left_distrib]
        · have hb : (v == v'.val && r == i.val && c == j.val) = false := by
            by_cases h1 : v = v'.val
            · by_cases h2 : r = i.val
              · have h3 : c ≠ j.val := fun hc3 => hhit ⟨h1, h2, hc3⟩
                rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2, beq_false_of_ne h3]; rfl
              · rw [beq_iff_eq.mpr h1, beq_false_of_ne h2]; rfl
            · rw [beq_false_of_ne h1]; rfl
          rw [if_neg (by rw [hb]; exact Bool.noConfusion), dif_neg hhit, OF.zero_add]
      rw [OF.finSum_ext hFun, OF.finSum_add]
      congr 1
      by_cases hij : i.val = r ∧ j.val = c
      · rw [if_pos hij]
        apply OF.finSum_single ⟨v, hv⟩
        · rw [dif_pos ⟨rfl, hij.1.symm, hij.2.symm⟩]
        · intro v' hne
          rw [dif_neg (fun h => hne (Fin.ext h.1.symm))]
      · rw [if_neg hij]
        rw [OF.finSum_ext (fun v' => dif_neg (fun h => hij ⟨h.2.1.symm, h.2.2.symm⟩)), OF.finSum_zero_fn]
    rw [hSplit]
    by_cases hij : i.val = r ∧ j.val = c
    · simp only [if_pos hij, OF.add_assoc]
      congr 1
      dsimp only [term, evalVecQ]
      rw [evalQ_rawRatMulFast]
    · simp only [if_neg hij, OF.zero_add]

def checkConicDualRatSparse (nVars nBlocks : Nat) (bDim : Fin nBlocks → Nat)
    (bVec : Vec RawRat nVars)
    (C : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b))
    (bTerms : (b : Fin nBlocks) → List (Nat × Nat × Nat × RawRat))
    (y : Vec RawRat nVars)
    (Z L : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b))
    (D : (b : Fin nBlocks) → Vec RawRat (bDim b)) : Bool :=
  allFinBool nBlocks (fun b =>
    if hb : b < nBlocks then
      let bF : Fin nBlocks := ⟨b, hb⟩
      let dim := bDim bF
      let ts := bTerms bF
      ts.all (fun t => decide (t.1 < nVars ∧ t.2.1 < dim ∧ t.2.2.1 < dim)) &&
      checkLdltBlockRatFast dim (Z bF) (L bF) (D bF) &&
      let zRows := matToRowsAux dim dim (Z bF) dim 0
      let sumRows := foldSparseAyRat nVars y zRows ts
      allFinBool dim (fun i =>
        if hi : i < dim then
          allFinBool dim (fun j =>
            if hj : j < dim then
              RawRat.eqBool ((sumRows.getD i []).getD j RawRat.zero) (C bF ⟨i, hi⟩ ⟨j, hj⟩)
            else true)
        else true)
    else true) &&
  RawRat.posBool (RawRat.neg (rawRatSumFast nVars (fun v => rawRatMulFast (bVec v) (y v))))

theorem checkConicDualRatSparse_infeasible {F : Type} (OF : OrderedFieldSpec F)
    {nVars nBlocks : Nat} {bDim : Fin nBlocks → Nat}
    {bVec : Vec RawRat nVars}
    {C : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b)}
    {bTerms : (b : Fin nBlocks) → List (Nat × Nat × Nat × RawRat)}
    {y : Vec RawRat nVars}
    {Z L : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b)}
    {D : (b : Fin nBlocks) → Vec RawRat (bDim b)}
    (hCert : checkConicDualRatSparse nVars nBlocks bDim bVec C bTerms y Z L D = true)
    (hPrimal : IsConicPrimal OF (evalVecQ OF bVec)
      (fun b => evalMatQ OF (C b))
      (fun b v => evalMatQ OF (sparseMatRat nVars (bDim b) (bTerms b) v))) :
    False := by
  dsimp only [checkConicDualRatSparse] at hCert
  have h1 := boolAndL hCert
  have hObj := boolAndR hCert
  have hallB := allFinBool_sound h1
  apply conic_dual_infeasible OF hPrimal (evalVecQ OF y) (fun b => evalMatQ OF (Z b))
  · intro b X hX
    have hb := hallB b.val b.isLt
    rw [dif_pos b.isLt] at hb
    exact checkLdltBlockRatFast_gram_nonneg OF (boolAndR (boolAndL hb)) hX
  · intro b i j
    have hb := hallB b.val b.isLt
    rw [dif_pos b.isLt] at hb
    have hTermsOk := boolAndL (boolAndL hb)
    have hCell := boolAndR hb
    have hi := allFinBool_sound hCell i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have hj := allFinBool_sound hi j.val j.isLt
    rw [dif_pos j.isLt] at hj
    have hEqC := RatQ.eq_of_eqBool hj
    have hzSpec := matToRowsAux_spec (bDim b) (bDim b) (Z b) RawRat.zero (bDim b) 0 (by omega)
    have hFold := foldSparseAyRat_sound OF nVars (bDim b) y (bTerms b)
      (matToRowsAux (bDim b) (bDim b) (Z b) (bDim b) 0) hzSpec.1
      (fun r hr => (hzSpec.2 r hr (by omega)).1) hTermsOk
    have hZeq : RatQ.evalQ OF (RatQ.mk (((matToRowsAux (bDim b) (bDim b) (Z b) (bDim b) 0).getD i.val []).getD j.val RawRat.zero)) =
        evalMatQ OF (Z b) i j := by
      have hz2 := (hzSpec.2 i.val i.isLt (by omega)).2 j.val j.isLt
      have hf1 : (⟨0 + i.val, by omega⟩ : Fin (bDim b)) = i := Fin.ext (by dsimp only; omega)
      have hf2 : (⟨j.val, j.isLt⟩ : Fin (bDim b)) = j := Fin.ext rfl
      rw [hz2, hf1, hf2]; rfl
    have hRes := hFold.2.2 i j
    rw [hZeq] at hRes
    have hRes2 : RatQ.evalQ OF (RatQ.mk (C b i j)) =
        RatQ.evalQ OF (RatQ.mk (((foldSparseAyRat nVars y (matToRowsAux (bDim b) (bDim b) (Z b) (bDim b) 0) (bTerms b)).getD i.val []).getD j.val RawRat.zero)) := by
      exact congrArg (RatQ.evalQ OF) hEqC.symm
    change OF.add (evalMatQ OF (Z b) i j) _ = RatQ.evalQ OF (RatQ.mk (C b i j))
    rw [hRes2, hRes]
    rfl
  · have hNegPos := (RatQ.evalQ_pos_iff OF _).mpr (RatQ.posBool_sound hObj)
    rw [RatQ.mk_neg, RatQ.evalQ_neg, evalQ_rawRatSumFast] at hNegPos
    have hSumEq : OF.finSum nVars (fun v => OF.mul (evalVecQ OF bVec v) (evalVecQ OF y v)) =
        OF.finSum nVars (fun k => RatQ.evalQ OF (RatQ.mk (rawRatMulFast (bVec k) (y k)))) :=
      OF.finSum_ext (fun k => (evalQ_rawRatMulFast OF (bVec k) (y k)).symm)
    rw [← hSumEq] at hNegPos
    exact OF.lt_zero_of_neg_pos hNegPos

def sparseMatQuad (nVars dim : Nat) :
    List (Nat × Nat × Nat × RawQuad) → Fin nVars → Mat RawQuad dim dim
  | [], _, _, _ => RawQuad.zero
  | (v', r, c, coeff) :: ts, v, i, j =>
    let rest := sparseMatQuad nVars dim ts v i j
    if v' == v.val && r == i.val && c == j.val then RawQuad.add coeff rest else rest

private def foldSparseAyQuad (rad nVars : Nat) (y : Vec RawQuad nVars)
    (rows : List (List RawQuad)) : List (Nat × Nat × Nat × RawQuad) → List (List RawQuad)
  | [] => rows
  | (v, r, c, coeff) :: ts =>
    if hv : v < nVars then
      foldSparseAyQuad rad nVars y (addMatCell rawQuadAddFast rows r c (rawQuadMulFast rad (y ⟨v, hv⟩) coeff)) ts
    else rows

private theorem addMatCellQuad_spec {F : Type} (OF : OrderedFieldSpec F) (rho : F) (dim : Nat)
    (rows : List (List RawQuad)) (hLen : rows.length = dim)
    (hRowLen : ∀ r, r < dim → (rows.getD r []).length = dim)
    (r c : Nat) (hr : r < dim) (hc : c < dim) (val : RawQuad) :
    let rows' := addMatCell rawQuadAddFast rows r c val
    rows'.length = dim ∧
    (∀ r', r' < dim → (rows'.getD r' []).length = dim) ∧
    (∀ i j : Fin dim,
      RawQuad.evalQuad OF rho ((rows'.getD i.val []).getD j.val RawQuad.zero) =
      if i.val = r ∧ j.val = c then
        OF.add (RawQuad.evalQuad OF rho ((rows.getD i.val []).getD j.val RawQuad.zero))
               (RawQuad.evalQuad OF rho val)
      else
        RawQuad.evalQuad OF rho ((rows.getD i.val []).getD j.val RawQuad.zero)) := by
  intro rows'
  have hLen' : rows'.length = dim := by
    dsimp only [rows', addMatCell]; rw [listUpdateAt_length, hLen]
  have hRowLen' : ∀ r', r' < dim → (rows'.getD r' []).length = dim := fun r' hr' => by
    dsimp only [rows', addMatCell]
    rw [listUpdateAt_getD [] r r']
    by_cases hEq : r' = r
    · rw [dif_pos ⟨hEq, hLen.symm ▸ hr⟩, listUpdateAt_length]; exact hRowLen r hr
    · rw [dif_neg (by intro h; exact hEq h.1)]; exact hRowLen r' hr'
  refine ⟨hLen', hRowLen', fun i j => ?_⟩
  dsimp only [rows', addMatCell]
  rw [listUpdateAt_getD [] r i.val]
  by_cases hi : i.val = r
  · rw [dif_pos ⟨hi, hLen.symm ▸ hr⟩]
    rw [listUpdateAt_getD RawQuad.zero c j.val]
    by_cases hj : j.val = c
    · rw [dif_pos ⟨hj, (hRowLen r hr).symm ▸ hc⟩]
      rw [if_pos ⟨hi, hj⟩, evalQuad_rawQuadAddFast]
      simp [hi, hj]
    · rw [dif_neg (by intro h; exact hj h.1)]
      rw [if_neg (by intro h; exact hj h.2)]
      simp [hi]
  · rw [dif_neg (by intro h; exact hi h.1)]
    rw [if_neg (by intro h; exact hi h.1)]

private theorem foldSparseAyQuad_sound {F : Type} (OF : OrderedFieldSpec F)
    {rad : Nat} {rho : F} (hrho : OF.mul rho rho = OF.ofNat rad) (nVars dim : Nat)
    (y : Vec RawQuad nVars) :
    ∀ (ts : List (Nat × Nat × Nat × RawQuad)) (rows : List (List RawQuad)),
      rows.length = dim →
      (∀ r, r < dim → (rows.getD r []).length = dim) →
      ts.all (fun t => decide (t.1 < nVars ∧ t.2.1 < dim ∧ t.2.2.1 < dim)) = true →
      let res := foldSparseAyQuad rad nVars y rows ts
      res.length = dim ∧
      (∀ r, r < dim → (res.getD r []).length = dim) ∧
      (∀ i j : Fin dim,
        RawQuad.evalQuad OF rho ((res.getD i.val []).getD j.val RawQuad.zero) =
        OF.add (RawQuad.evalQuad OF rho ((rows.getD i.val []).getD j.val RawQuad.zero))
               (OF.finSum nVars (fun v =>
                 OF.mul (evalVecQuad OF rho y v) (RawQuad.evalQuad OF rho (sparseMatQuad nVars dim ts v i j)))))
  | [], rows, hLen, hRowLen, _ => by
    refine ⟨hLen, hRowLen, fun i j => ?_⟩
    dsimp only [foldSparseAyQuad, sparseMatQuad]
    have hzero : OF.finSum nVars (fun v => OF.mul (evalVecQuad OF rho y v) (RawQuad.evalQuad OF rho RawQuad.zero)) = OF.zero := by
      rw [OF.finSum_ext (fun v => by rw [RawQuad.evalQuad_zero, OF.mul_zero]), OF.finSum_zero_fn]
    rw [hzero, OF.add_zero]
  | (v, r, c, coeff) :: ts, rows, hLen, hRowLen, hAll => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    obtain ⟨hv, hr, hc⟩ := of_decide_eq_true hAll.1
    dsimp only [foldSparseAyQuad]
    rw [dif_pos hv]
    let term := rawQuadMulFast rad (y ⟨v, hv⟩) coeff
    let rows1 := addMatCell rawQuadAddFast rows r c term
    have hAdd := addMatCellQuad_spec OF rho dim rows hLen hRowLen r c hr hc term
    have hRec := foldSparseAyQuad_sound OF hrho nVars dim y ts rows1 hAdd.1 hAdd.2.1 hAll.2
    refine ⟨hRec.1, hRec.2.1, fun i j => ?_⟩
    rw [hRec.2.2 i j, hAdd.2.2 i j]
    have hSplit : OF.finSum nVars (fun v' =>
        OF.mul (evalVecQuad OF rho y v') (RawQuad.evalQuad OF rho (sparseMatQuad nVars dim ((v, r, c, coeff) :: ts) v' i j))) =
        OF.add (if i.val = r ∧ j.val = c then
                  OF.mul (evalVecQuad OF rho y ⟨v, hv⟩) (RawQuad.evalQuad OF rho coeff)
                else OF.zero)
               (OF.finSum nVars (fun v' =>
                  OF.mul (evalVecQuad OF rho y v') (RawQuad.evalQuad OF rho (sparseMatQuad nVars dim ts v' i j)))) := by
      have hFun : ∀ v' : Fin nVars,
          OF.mul (evalVecQuad OF rho y v') (RawQuad.evalQuad OF rho (sparseMatQuad nVars dim ((v, r, c, coeff) :: ts) v' i j)) =
          OF.add (if hhit : v = v'.val ∧ r = i.val ∧ c = j.val then
                    OF.mul (evalVecQuad OF rho y v') (RawQuad.evalQuad OF rho coeff)
                  else OF.zero)
                 (OF.mul (evalVecQuad OF rho y v') (RawQuad.evalQuad OF rho (sparseMatQuad nVars dim ts v' i j))) := by
        intro v'
        dsimp only [sparseMatQuad]
        by_cases hhit : v = v'.val ∧ r = i.val ∧ c = j.val
        · have hb : (v == v'.val && r == i.val && c == j.val) = true := by
            rw [beq_iff_eq.mpr hhit.1, beq_iff_eq.mpr hhit.2.1, beq_iff_eq.mpr hhit.2.2]; rfl
          rw [if_pos hb, dif_pos hhit, RawQuad.evalQuad_add, OF.left_distrib]
        · have hb : (v == v'.val && r == i.val && c == j.val) = false := by
            by_cases h1 : v = v'.val
            · by_cases h2 : r = i.val
              · have h3 : c ≠ j.val := fun hc3 => hhit ⟨h1, h2, hc3⟩
                rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2, beq_false_of_ne h3]; rfl
              · rw [beq_iff_eq.mpr h1, beq_false_of_ne h2]; rfl
            · rw [beq_false_of_ne h1]; rfl
          rw [if_neg (by rw [hb]; exact Bool.noConfusion), dif_neg hhit, OF.zero_add]
      rw [OF.finSum_ext hFun, OF.finSum_add]
      congr 1
      by_cases hij : i.val = r ∧ j.val = c
      · rw [if_pos hij]
        apply OF.finSum_single ⟨v, hv⟩
        · rw [dif_pos ⟨rfl, hij.1.symm, hij.2.symm⟩]
        · intro v' hne
          rw [dif_neg (fun h => hne (Fin.ext h.1.symm))]
      · rw [if_neg hij]
        rw [OF.finSum_ext (fun v' => dif_neg (fun h => hij ⟨h.2.1.symm, h.2.2.symm⟩)), OF.finSum_zero_fn]
    rw [hSplit]
    by_cases hij : i.val = r ∧ j.val = c
    · simp only [if_pos hij, OF.add_assoc]
      congr 1
      dsimp only [term, evalVecQuad]
      rw [evalQuad_rawQuadMulFast OF hrho]
    · simp only [if_neg hij, OF.zero_add]

def checkConicDualQuadSparse (rad nVars nBlocks : Nat) (bDim : Fin nBlocks → Nat)
    (bVec : Vec RawQuad nVars)
    (C : (b : Fin nBlocks) → Mat RawQuad (bDim b) (bDim b))
    (bTerms : (b : Fin nBlocks) → List (Nat × Nat × Nat × RawQuad))
    (y : Vec RawQuad nVars)
    (Z L : (b : Fin nBlocks) → Mat RawQuad (bDim b) (bDim b))
    (D : (b : Fin nBlocks) → Vec RawQuad (bDim b)) : Bool :=
  allFinBool nBlocks (fun b =>
    if hb : b < nBlocks then
      let bF : Fin nBlocks := ⟨b, hb⟩
      let dim := bDim bF
      let ts := bTerms bF
      ts.all (fun t => decide (t.1 < nVars ∧ t.2.1 < dim ∧ t.2.2.1 < dim)) &&
      checkLdltBlockQuadFast rad dim (Z bF) (L bF) (D bF) &&
      let zRows := matToRowsAux dim dim (Z bF) dim 0
      let sumRows := foldSparseAyQuad rad nVars y zRows ts
      allFinBool dim (fun i =>
        if hi : i < dim then
          allFinBool dim (fun j =>
            if hj : j < dim then
              RawQuad.eqBool ((sumRows.getD i []).getD j RawQuad.zero) (C bF ⟨i, hi⟩ ⟨j, hj⟩)
            else true)
        else true)
    else true) &&
  RawQuad.posBool rad (RawQuad.neg (rawQuadSumFast nVars (fun v => rawQuadMulFast rad (bVec v) (y v))))

theorem checkConicDualQuadSparse_infeasible {F : Type} (OF : OrderedFieldSpec F)
    {rad nVars nBlocks : Nat} (hrad : rad ≥ 1) {rho : F}
    (hrho_nn : OF.nonneg rho) (hrho_sq : OF.mul rho rho = OF.ofNat rad)
    {bDim : Fin nBlocks → Nat}
    {bVec : Vec RawQuad nVars}
    {C : (b : Fin nBlocks) → Mat RawQuad (bDim b) (bDim b)}
    {bTerms : (b : Fin nBlocks) → List (Nat × Nat × Nat × RawQuad)}
    {y : Vec RawQuad nVars}
    {Z L : (b : Fin nBlocks) → Mat RawQuad (bDim b) (bDim b)}
    {D : (b : Fin nBlocks) → Vec RawQuad (bDim b)}
    (hCert : checkConicDualQuadSparse rad nVars nBlocks bDim bVec C bTerms y Z L D = true)
    (hPrimal : IsConicPrimal OF (evalVecQuad OF rho bVec)
      (fun b => evalMatQuad OF rho (C b))
      (fun b v => evalMatQuad OF rho (sparseMatQuad nVars (bDim b) (bTerms b) v))) :
    False := by
  dsimp only [checkConicDualQuadSparse] at hCert
  have h1 := boolAndL hCert
  have hObj := boolAndR hCert
  have hallB := allFinBool_sound h1
  apply conic_dual_infeasible OF hPrimal (evalVecQuad OF rho y) (fun b => evalMatQuad OF rho (Z b))
  · intro b X hX
    have hb := hallB b.val b.isLt
    rw [dif_pos b.isLt] at hb
    exact checkLdltBlockQuadFast_gram_nonneg OF hrad hrho_nn hrho_sq (boolAndR (boolAndL hb)) hX
  · intro b i j
    have hb := hallB b.val b.isLt
    rw [dif_pos b.isLt] at hb
    have hTermsOk := boolAndL (boolAndL hb)
    have hCell := boolAndR hb
    have hi := allFinBool_sound hCell i.val i.isLt
    rw [dif_pos i.isLt] at hi
    have hj := allFinBool_sound hi j.val j.isLt
    rw [dif_pos j.isLt] at hj
    have hEqC := RawQuad.evalQuad_eq OF rho hj
    have hzSpec := matToRowsAux_spec (bDim b) (bDim b) (Z b) RawQuad.zero (bDim b) 0 (by omega)
    have hFold := foldSparseAyQuad_sound OF hrho_sq nVars (bDim b) y (bTerms b)
      (matToRowsAux (bDim b) (bDim b) (Z b) (bDim b) 0) hzSpec.1
      (fun r hr => (hzSpec.2 r hr (by omega)).1) hTermsOk
    have hZeq : RawQuad.evalQuad OF rho
        (((matToRowsAux (bDim b) (bDim b) (Z b) (bDim b) 0).getD i.val []).getD j.val RawQuad.zero) =
        evalMatQuad OF rho (Z b) i j := by
      have hz2 := (hzSpec.2 i.val i.isLt (by omega)).2 j.val j.isLt
      have hf1 : (⟨0 + i.val, by omega⟩ : Fin (bDim b)) = i := Fin.ext (by dsimp only; omega)
      have hf2 : (⟨j.val, j.isLt⟩ : Fin (bDim b)) = j := Fin.ext rfl
      rw [hz2, hf1, hf2]; rfl
    have hRes := hFold.2.2 i j
    rw [hZeq] at hRes
    change OF.add (evalMatQuad OF rho (Z b) i j) _ = RawQuad.evalQuad OF rho (C b i j)
    rw [← hEqC, hRes]
    rfl
  · have hNegPos := RawQuad.posBool_sound OF hrad hrho_nn hrho_sq hObj
    rw [RawQuad.evalQuad_neg, evalQuad_rawQuadSumFast] at hNegPos
    have hSumEq : OF.finSum nVars (fun v => OF.mul (evalVecQuad OF rho bVec v) (evalVecQuad OF rho y v)) =
        OF.finSum nVars (fun k => RawQuad.evalQuad OF rho (rawQuadMulFast rad (bVec k) (y k))) :=
      OF.finSum_ext (fun k => (evalQuad_rawQuadMulFast OF hrho_sq (bVec k) (y k)).symm)
    rw [← hSumEq] at hNegPos
    exact OF.lt_zero_of_neg_pos hNegPos

def sparseEqMatRat (nEqs nVars : Nat) :
    List (Nat × Nat × RawRat) → Mat RawRat nEqs nVars
  | [], _, _ => RawRat.zero
  | (e', v', coeff) :: ts, e, v =>
    let rest := sparseEqMatRat nEqs nVars ts e v
    if e' == e.val && v' == v.val then RawRat.add coeff rest else rest

private def foldSparseEtLamRat (nEqs nVars : Nat) (lam : Vec RawRat nEqs)
    (vec : List RawRat) : List (Nat × Nat × RawRat) → List RawRat
  | [] => vec
  | (e, v, coeff) :: ts =>
    if he : e < nEqs then
      let term := rawRatMulFast (lam ⟨e, he⟩) coeff
      foldSparseEtLamRat nEqs nVars lam (listUpdateAt v (fun cur => rawRatAddFast cur term) vec) ts
    else vec

private def foldSparseZFBlock (nVars dim : Nat) (Z : Mat RawRat dim dim)
    (vec : List RawRat) : List (Nat × Nat × Nat × RawRat) → List RawRat
  | [] => vec
  | (v, r, c, coeff) :: ts =>
    if hr : r < dim then
      if hc : c < dim then
        let term := rawRatMulFast (Z ⟨r, hr⟩ ⟨c, hc⟩) coeff
        foldSparseZFBlock nVars dim Z (listUpdateAt v (fun cur => rawRatAddFast cur term) vec) ts
      else vec
    else vec

private def foldSparseZFAll (nVars nBlocks : Nat) (bDim : Fin nBlocks → Nat)
    (Z : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b))
    (fTerms : (b : Fin nBlocks) → List (Nat × Nat × Nat × RawRat)) :
    Nat → Nat → List RawRat → List RawRat
  | 0, _, vec => vec
  | fuel + 1, b, vec =>
    if hb : b < nBlocks then
      let bF : Fin nBlocks := ⟨b, hb⟩
      let vec1 := foldSparseZFBlock nVars (bDim bF) (Z bF) vec (fTerms bF)
      foldSparseZFAll nVars nBlocks bDim Z fTerms fuel (b + 1) vec1
    else vec

private theorem foldSparseEtLamRat_sound {F : Type} (OF : OrderedFieldSpec F) (nEqs nVars : Nat)
    (lam : Vec RawRat nEqs) :
    ∀ (ts : List (Nat × Nat × RawRat)) (vec : List RawRat),
      vec.length = nVars →
      ts.all (fun t => decide (t.1 < nEqs ∧ t.2.1 < nVars)) = true →
      let res := foldSparseEtLamRat nEqs nVars lam vec ts
      res.length = nVars ∧
      (∀ v : Fin nVars,
        RatQ.evalQ OF (RatQ.mk (res.getD v.val RawRat.zero)) =
        OF.add (RatQ.evalQ OF (RatQ.mk (vec.getD v.val RawRat.zero)))
               (OF.finSum nEqs (fun e =>
                 OF.mul (RatQ.evalQ OF (RatQ.mk (sparseEqMatRat nEqs nVars ts e v)))
                        (evalVecQ OF lam e))))
  | [], vec, hLen, _ => by
    refine ⟨hLen, fun v => ?_⟩
    dsimp only [foldSparseEtLamRat, sparseEqMatRat]
    have hzero : OF.finSum nEqs (fun e => OF.mul (RatQ.evalQ OF (RatQ.mk RawRat.zero)) (evalVecQ OF lam e)) = OF.zero := by
      have hz0 : RatQ.evalQ OF (RatQ.mk RawRat.zero) = OF.zero := RatQ.evalQ_zero OF
      rw [OF.finSum_ext (fun e => by rw [hz0, OF.zero_mul]), OF.finSum_zero_fn]
    rw [hzero, OF.add_zero]
  | (e, v0, coeff) :: ts, vec, hLen, hAll => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    obtain ⟨he, hv0⟩ := of_decide_eq_true hAll.1
    dsimp only [foldSparseEtLamRat]
    rw [dif_pos he]
    let term := rawRatMulFast (lam ⟨e, he⟩) coeff
    let vec1 := listUpdateAt v0 (fun cur => rawRatAddFast cur term) vec
    have hLen1 : vec1.length = nVars := by dsimp only [vec1]; rw [listUpdateAt_length, hLen]
    have hRec := foldSparseEtLamRat_sound OF nEqs nVars lam ts vec1 hLen1 hAll.2
    refine ⟨hRec.1, fun v => ?_⟩
    rw [hRec.2 v]
    have hUpd : RatQ.evalQ OF (RatQ.mk (vec1.getD v.val RawRat.zero)) =
        if v.val = v0 then
          OF.add (RatQ.evalQ OF (RatQ.mk (vec.getD v.val RawRat.zero))) (RatQ.evalQ OF (RatQ.mk term))
        else RatQ.evalQ OF (RatQ.mk (vec.getD v.val RawRat.zero)) := by
      dsimp only [vec1]
      rw [listUpdateAt_getD RawRat.zero v0 v.val]
      by_cases hv : v.val = v0
      · rw [dif_pos ⟨hv, hLen.symm ▸ hv0⟩, evalQ_rawRatAddFast, if_pos hv, hv]
      · rw [dif_neg (fun h => hv h.1), if_neg hv]
    rw [hUpd]
    have hSplit : OF.finSum nEqs (fun e' =>
        OF.mul (RatQ.evalQ OF (RatQ.mk (sparseEqMatRat nEqs nVars ((e, v0, coeff) :: ts) e' v))) (evalVecQ OF lam e')) =
        OF.add (if v.val = v0 then OF.mul (RatQ.evalQ OF (RatQ.mk coeff)) (evalVecQ OF lam ⟨e, he⟩) else OF.zero)
               (OF.finSum nEqs (fun e' =>
                  OF.mul (RatQ.evalQ OF (RatQ.mk (sparseEqMatRat nEqs nVars ts e' v))) (evalVecQ OF lam e'))) := by
      have hFun : ∀ e' : Fin nEqs,
          OF.mul (RatQ.evalQ OF (RatQ.mk (sparseEqMatRat nEqs nVars ((e, v0, coeff) :: ts) e' v))) (evalVecQ OF lam e') =
          OF.add (if hhit : e = e'.val ∧ v0 = v.val then
                    OF.mul (RatQ.evalQ OF (RatQ.mk coeff)) (evalVecQ OF lam e')
                  else OF.zero)
                 (OF.mul (RatQ.evalQ OF (RatQ.mk (sparseEqMatRat nEqs nVars ts e' v))) (evalVecQ OF lam e')) := by
        intro e'
        dsimp only [sparseEqMatRat]
        by_cases hhit : e = e'.val ∧ v0 = v.val
        · have hb : (e == e'.val && v0 == v.val) = true := by
            rw [beq_iff_eq.mpr hhit.1, beq_iff_eq.mpr hhit.2]; rfl
          rw [if_pos hb, dif_pos hhit, RatQ.mk_add, RatQ.evalQ_add, OF.right_distrib]
        · have hb : (e == e'.val && v0 == v.val) = false := by
            by_cases h1 : e = e'.val
            · have h2 : v0 ≠ v.val := fun hv2 => hhit ⟨h1, hv2⟩
              rw [beq_iff_eq.mpr h1, beq_false_of_ne h2]; rfl
            · rw [beq_false_of_ne h1]; rfl
          rw [if_neg (by rw [hb]; exact Bool.noConfusion), dif_neg hhit, OF.zero_add]
      rw [OF.finSum_ext hFun, OF.finSum_add]
      congr 1
      by_cases hv : v.val = v0
      · rw [if_pos hv]
        apply OF.finSum_single ⟨e, he⟩
        · rw [dif_pos ⟨rfl, hv.symm⟩]
        · intro e' hne
          rw [dif_neg (fun h => hne (Fin.ext h.1.symm))]
      · rw [if_neg hv]
        rw [OF.finSum_ext (fun e' => dif_neg (fun h => hv h.2.symm)), OF.finSum_zero_fn]
    rw [hSplit]
    by_cases hv : v.val = v0
    · simp only [if_pos hv, OF.add_assoc]
      congr 1
      dsimp only [term, evalVecQ]
      rw [evalQ_rawRatMulFast, OF.mul_comm]
    · simp only [if_neg hv, OF.zero_add]

private theorem foldSparseZFBlock_sound {F : Type} (OF : OrderedFieldSpec F) (nVars dim : Nat)
    (Z : Mat RawRat dim dim) :
    ∀ (ts : List (Nat × Nat × Nat × RawRat)) (vec : List RawRat),
      vec.length = nVars →
      ts.all (fun t => decide (t.1 < nVars ∧ t.2.1 < dim ∧ t.2.2.1 < dim)) = true →
      let res := foldSparseZFBlock nVars dim Z vec ts
      res.length = nVars ∧
      (∀ v : Fin nVars,
        RatQ.evalQ OF (RatQ.mk (res.getD v.val RawRat.zero)) =
        OF.add (RatQ.evalQ OF (RatQ.mk (vec.getD v.val RawRat.zero)))
               (matInner OF.toCommRingSpec (evalMatQ OF Z) (evalMatQ OF (sparseMatRat nVars dim ts v))))
  | [], vec, hLen, _ => by
    refine ⟨hLen, fun v => ?_⟩
    dsimp only [foldSparseZFBlock, sparseMatRat]
    have hzero : matInner OF.toCommRingSpec (evalMatQ OF Z) (evalMatQ OF (fun _ _ => RawRat.zero)) = OF.zero := by
      dsimp only [matInner, evalMatQ]
      have hz0 : RatQ.evalQ OF (RatQ.mk RawRat.zero) = OF.zero := RatQ.evalQ_zero OF
      rw [OF.finSum_ext (fun i => by
        rw [OF.finSum_ext (fun j => by rw [hz0, OF.mul_zero]), OF.finSum_zero_fn]), OF.finSum_zero_fn]
    rw [hzero, OF.add_zero]
  | (v0, r, c, coeff) :: ts, vec, hLen, hAll => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    obtain ⟨hv0, hr, hc⟩ := of_decide_eq_true hAll.1
    dsimp only [foldSparseZFBlock]
    rw [dif_pos hr, dif_pos hc]
    let term := rawRatMulFast (Z ⟨r, hr⟩ ⟨c, hc⟩) coeff
    let vec1 := listUpdateAt v0 (fun cur => rawRatAddFast cur term) vec
    have hLen1 : vec1.length = nVars := by dsimp only [vec1]; rw [listUpdateAt_length, hLen]
    have hRec := foldSparseZFBlock_sound OF nVars dim Z ts vec1 hLen1 hAll.2
    refine ⟨hRec.1, fun v => ?_⟩
    rw [hRec.2 v]
    have hUpd : RatQ.evalQ OF (RatQ.mk (vec1.getD v.val RawRat.zero)) =
        if v.val = v0 then
          OF.add (RatQ.evalQ OF (RatQ.mk (vec.getD v.val RawRat.zero))) (RatQ.evalQ OF (RatQ.mk term))
        else RatQ.evalQ OF (RatQ.mk (vec.getD v.val RawRat.zero)) := by
      dsimp only [vec1]
      rw [listUpdateAt_getD RawRat.zero v0 v.val]
      by_cases hv : v.val = v0
      · rw [dif_pos ⟨hv, hLen.symm ▸ hv0⟩, evalQ_rawRatAddFast, if_pos hv, hv]
      · rw [dif_neg (fun h => hv h.1), if_neg hv]
    rw [hUpd]
    have hSplit : matInner OF.toCommRingSpec (evalMatQ OF Z) (evalMatQ OF (sparseMatRat nVars dim ((v0, r, c, coeff) :: ts) v)) =
        OF.add (if v.val = v0 then
                  OF.mul (evalMatQ OF Z ⟨r, hr⟩ ⟨c, hc⟩) (RatQ.evalQ OF (RatQ.mk coeff))
                else OF.zero)
               (matInner OF.toCommRingSpec (evalMatQ OF Z) (evalMatQ OF (sparseMatRat nVars dim ts v))) := by
      by_cases hv : v.val = v0
      · rw [if_pos hv]
        have hMat : evalMatQ OF (sparseMatRat nVars dim ((v0, r, c, coeff) :: ts) v) =
            fun i j => OF.add (if i.val = r ∧ j.val = c then RatQ.evalQ OF (RatQ.mk coeff) else OF.zero)
                              (evalMatQ OF (sparseMatRat nVars dim ts v) i j) := by
          funext i j
          dsimp only [evalMatQ, sparseMatRat]
          by_cases hrc : r = i.val ∧ c = j.val
          · have hb : (v0 == v.val && r == i.val && c == j.val) = true := by
              rw [beq_iff_eq.mpr hv.symm, beq_iff_eq.mpr hrc.1, beq_iff_eq.mpr hrc.2]; rfl
            rw [if_pos hb, if_pos ⟨hrc.1.symm, hrc.2.symm⟩, RatQ.mk_add, RatQ.evalQ_add]
          · have hb : (v0 == v.val && r == i.val && c == j.val) = false := by
              by_cases h1 : r = i.val
              · have h2 : c ≠ j.val := fun hc2 => hrc ⟨h1, hc2⟩
                rw [beq_iff_eq.mpr hv.symm, beq_iff_eq.mpr h1, beq_false_of_ne h2]; rfl
              · rw [beq_iff_eq.mpr hv.symm, beq_false_of_ne h1]; rfl
            rw [if_neg (by rw [hb]; exact Bool.noConfusion),
                if_neg (fun h => hrc ⟨h.1.symm, h.2.symm⟩), OF.zero_add]
        rw [hMat, matInner_add_right]
        congr 1
        dsimp only [matInner]
        apply OF.finSum_single ⟨r, hr⟩
        · apply OF.finSum_single ⟨c, hc⟩
          · rw [if_pos ⟨rfl, rfl⟩]
          · intro j hne
            rw [if_neg (fun h => hne (Fin.ext h.2)), OF.mul_zero]
        · intro i hne
          rw [OF.finSum_ext (fun j => by rw [if_neg (fun h => hne (Fin.ext h.1)), OF.mul_zero]), OF.finSum_zero_fn]
      · rw [if_neg hv, OF.zero_add]
        have hMat : evalMatQ OF (sparseMatRat nVars dim ((v0, r, c, coeff) :: ts) v) =
            evalMatQ OF (sparseMatRat nVars dim ts v) := by
          funext i j
          dsimp only [evalMatQ, sparseMatRat]
          rw [if_neg (by rw [beq_false_of_ne (fun h => hv h.symm)]; exact Bool.noConfusion)]
        rw [hMat]
    rw [hSplit]
    by_cases hv : v.val = v0
    · simp only [if_pos hv, OF.add_assoc]
      congr 1
      dsimp only [term, evalMatQ]
      rw [evalQ_rawRatMulFast]
    · simp only [if_neg hv, OF.zero_add]

private theorem foldSparseZFAll_sound {F : Type} (OF : OrderedFieldSpec F)
    (nVars nBlocks : Nat) (bDim : Fin nBlocks → Nat)
    (Z : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b))
    (fTerms : (b : Fin nBlocks) → List (Nat × Nat × Nat × RawRat)) :
    ∀ (fuel b : Nat) (hle : b + fuel = nBlocks) (vec : List RawRat),
      vec.length = nVars →
      (∀ bF : Fin nBlocks, b ≤ bF.val →
        (fTerms bF).all (fun t => decide (t.1 < nVars ∧ t.2.1 < bDim bF ∧ t.2.2.1 < bDim bF)) = true) →
      let res := foldSparseZFAll nVars nBlocks bDim Z fTerms fuel b vec
      res.length = nVars ∧
      (∀ v : Fin nVars,
        RatQ.evalQ OF (RatQ.mk (res.getD v.val RawRat.zero)) =
        OF.add (RatQ.evalQ OF (RatQ.mk (vec.getD v.val RawRat.zero)))
               (OF.finSum fuel (fun k =>
                 let bF : Fin nBlocks := ⟨b + k.val, by have := k.isLt; omega⟩
                 matInner OF.toCommRingSpec (evalMatQ OF (Z bF))
                   (evalMatQ OF (sparseMatRat nVars (bDim bF) (fTerms bF) v)))))
  | 0, _, _, vec, hLen, _ => by
    refine ⟨hLen, fun v => ?_⟩
    dsimp only [foldSparseZFAll]
    rw [CommRingSpec.finSum, OF.add_zero]
  | fuel' + 1, b, hle, vec, hLen, hTerms => by
    have hb : b < nBlocks := by omega
    let bF : Fin nBlocks := ⟨b, hb⟩
    have hBlk := foldSparseZFBlock_sound OF nVars (bDim bF) (Z bF) (fTerms bF) vec hLen
      (hTerms bF (by dsimp only [bF]; omega))
    have hRec := foldSparseZFAll_sound OF nVars nBlocks bDim Z fTerms fuel' (b + 1) (by omega)
      (foldSparseZFBlock nVars (bDim bF) (Z bF) vec (fTerms bF)) hBlk.1
      (fun bF' hbF' => hTerms bF' (by omega))
    dsimp only [foldSparseZFAll]
    rw [dif_pos hb]
    refine ⟨hRec.1, fun v => ?_⟩
    rw [hRec.2 v, hBlk.2 v, OF.add_assoc]
    congr 1
    clear hRec hBlk
    have hFirst : ∀ (n : Nat) (g : Fin (n + 1) → F),
        OF.finSum (n + 1) g = OF.add (g ⟨0, Nat.zero_lt_succ n⟩) (OF.finSum n (fun i => g i.succ)) := by
      intro n
      induction n with
      | zero =>
        intro g; dsimp only [CommRingSpec.finSum]
        rw [OF.zero_add, OF.add_comm, OF.zero_add]
      | succ n'' ih =>
        intro g
        change OF.add (OF.finSum (n'' + 1) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (g ⟨n'' + 1, Nat.lt_succ_self (n'' + 1)⟩) = _
        rw [ih (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), OF.add_assoc]
        rfl
    symm
    rw [hFirst fuel']
    congr 1
    apply OF.finSum_ext; intro k
    have hf : (⟨b + (k.val + 1), by have := k.isLt; omega⟩ : Fin nBlocks) =
        ⟨b + 1 + k.val, by have := k.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
    exact congrArg (fun idx => matInner OF.toCommRingSpec (evalMatQ OF (Z idx))
      (evalMatQ OF (sparseMatRat nVars (bDim idx) (fTerms idx) v))) hf

private theorem list_replicate_getD_zero {F : Type} (OF : OrderedFieldSpec F) :
    ∀ (n i : Nat), RatQ.evalQ OF (RatQ.mk ((List.replicate n RawRat.zero).getD i RawRat.zero)) = OF.zero
  | 0, _ => RatQ.evalQ_zero OF
  | _ + 1, 0 => RatQ.evalQ_zero OF
  | n' + 1, i + 1 => by
    have hstep : (RawRat.zero :: List.replicate n' RawRat.zero).getD (i + 1) RawRat.zero =
        (List.replicate n' RawRat.zero).getD i RawRat.zero := rfl
    change RatQ.evalQ OF (RatQ.mk ((RawRat.zero :: List.replicate n' RawRat.zero).getD (i + 1) RawRat.zero)) = OF.zero
    rw [hstep]
    exact list_replicate_getD_zero OF n' i

def checkTerwilligerDualRatSparse (nVars nEqs nBlocks : Nat) (bDim : Fin nBlocks → Nat)
    (eTerms : List (Nat × Nat × RawRat))
    (bEq : Vec RawRat nEqs)
    (C : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b))
    (fTerms : (b : Fin nBlocks) → List (Nat × Nat × Nat × RawRat))
    (lam : Vec RawRat nEqs)
    (Z L : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b))
    (D : (b : Fin nBlocks) → Vec RawRat (bDim b)) : Bool :=
  eTerms.all (fun t => decide (t.1 < nEqs ∧ t.2.1 < nVars)) &&
  allFinBool nBlocks (fun b =>
    if hb : b < nBlocks then
      let bF : Fin nBlocks := ⟨b, hb⟩
      (fTerms bF).all (fun t => decide (t.1 < nVars ∧ t.2.1 < bDim bF ∧ t.2.2.1 < bDim bF)) &&
      checkLdltBlockRatFast (bDim bF) (Z bF) (L bF) (D bF)
    else true) &&
  (let zeros := List.replicate nVars RawRat.zero
   let lhsVec := foldSparseEtLamRat nEqs nVars lam zeros eTerms
   let rhsVec := foldSparseZFAll nVars nBlocks bDim Z fTerms nBlocks 0 zeros
   allFinBool nVars (fun v =>
     RawRat.eqBool (lhsVec.getD v RawRat.zero) (rhsVec.getD v RawRat.zero))) &&
  RawRat.posBool (RawRat.neg (rawRatAddFast
    (rawRatSumFast nBlocks (fun b => rawRatMatInnerFast (bDim b) (Z b) (C b)))
    (rawRatSumFast nEqs (fun e => rawRatMulFast (lam e) (bEq e)))))

theorem checkTerwilligerDualRatSparse_infeasible {F : Type} (OF : OrderedFieldSpec F)
    {nVars nEqs nBlocks : Nat} {bDim : Fin nBlocks → Nat}
    {eTerms : List (Nat × Nat × RawRat)}
    {bEq : Vec RawRat nEqs}
    {C : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b)}
    {fTerms : (b : Fin nBlocks) → List (Nat × Nat × Nat × RawRat)}
    {lam : Vec RawRat nEqs}
    {Z L : (b : Fin nBlocks) → Mat RawRat (bDim b) (bDim b)}
    {D : (b : Fin nBlocks) → Vec RawRat (bDim b)}
    (hCert : checkTerwilligerDualRatSparse nVars nEqs nBlocks bDim eTerms bEq C fTerms lam Z L D = true)
    (hPrimal : IsTerwilligerPrimal OF (evalMatQ OF (sparseEqMatRat nEqs nVars eTerms)) (evalVecQ OF bEq)
      (fun b => evalMatQ OF (C b))
      (fun b v => evalMatQ OF (sparseMatRat nVars (bDim b) (fTerms b) v))) :
    False := by
  dsimp only [checkTerwilligerDualRatSparse] at hCert
  have h123 := boolAndL hCert
  have hObj := boolAndR hCert
  have h12 := boolAndL h123
  have hVecEq := boolAndR h123
  have hETermsOk := boolAndL h12
  have hallB := allFinBool_sound (boolAndR h12)
  have hallV := allFinBool_sound hVecEq
  apply terwilliger_weak_duality_infeasible OF hPrimal (evalVecQ OF lam) (fun b => evalMatQ OF (Z b))
  · intro b X hX
    have hb := hallB b.val b.isLt
    rw [dif_pos b.isLt] at hb
    exact checkLdltBlockRatFast_gram_nonneg OF (boolAndR hb) hX
  · intro v
    have hLhs := foldSparseEtLamRat_sound OF nEqs nVars lam eTerms
      (List.replicate nVars RawRat.zero) (List.length_replicate _ _) hETermsOk
    have hRhs := foldSparseZFAll_sound OF nVars nBlocks bDim Z fTerms nBlocks 0 (Nat.zero_add nBlocks)
      (List.replicate nVars RawRat.zero) (List.length_replicate _ _) (fun bF _ => by
        have hb := hallB bF.val bF.isLt
        rw [dif_pos bF.isLt] at hb
        exact boolAndL hb)
    have hvEq := RatQ.eq_of_eqBool (hallV v.val v.isLt)
    have hEvalEq : RatQ.evalQ OF (RatQ.mk ((foldSparseEtLamRat nEqs nVars lam (List.replicate nVars RawRat.zero) eTerms).getD v.val RawRat.zero)) =
        RatQ.evalQ OF (RatQ.mk ((foldSparseZFAll nVars nBlocks bDim Z fTerms nBlocks 0 (List.replicate nVars RawRat.zero)).getD v.val RawRat.zero)) :=
      congrArg (RatQ.evalQ OF) hvEq
    rw [hLhs.2 v, hRhs.2 v, list_replicate_getD_zero OF nVars v.val, OF.zero_add, OF.zero_add] at hEvalEq
    change (OF.finSum nEqs fun e => OF.mul (evalMatQ OF (sparseEqMatRat nEqs nVars eTerms) e v) (evalVecQ OF lam e)) = _ at hEvalEq
    refine hEvalEq.trans (OF.finSum_ext fun k => ?_)
    have hk : (⟨0 + k.val, by have := k.isLt; omega⟩ : Fin nBlocks) = k :=
      Fin.ext (Nat.zero_add k.val)
    exact congrArg (fun idx => matInner OF.toCommRingSpec (evalMatQ OF (Z idx))
      (evalMatQ OF (sparseMatRat nVars (bDim idx) (fTerms idx) v))) hk
  · have hNegPos := (RatQ.evalQ_pos_iff OF _).mpr (RatQ.posBool_sound hObj)
    rw [RatQ.mk_neg, RatQ.evalQ_neg, evalQ_rawRatAddFast, evalQ_rawRatSumFast, evalQ_rawRatSumFast] at hNegPos
    have hCeq : OF.finSum nBlocks (fun b => matInner OF.toCommRingSpec (evalMatQ OF (Z b)) (evalMatQ OF (C b))) =
        OF.finSum nBlocks (fun k => RatQ.evalQ OF (RatQ.mk (rawRatMatInnerFast (bDim k) (Z k) (C k)))) :=
      OF.finSum_ext (fun k => (evalQ_rawRatMatInnerFast OF (Z k) (C k)).symm)
    have hEeq : OF.finSum nEqs (fun e => OF.mul (evalVecQ OF lam e) (evalVecQ OF bEq e)) =
        OF.finSum nEqs (fun k => RatQ.evalQ OF (RatQ.mk (rawRatMulFast (lam k) (bEq k)))) :=
      OF.finSum_ext (fun k => (evalQ_rawRatMulFast OF (lam k) (bEq k)).symm)
    rw [← hCeq, ← hEeq] at hNegPos
    exact OF.lt_zero_of_neg_pos hNegPos

end AmeRecord
