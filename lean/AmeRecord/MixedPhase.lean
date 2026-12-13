import AmeRecord.KernelRfl
import AmeRecord.FiniteField
import AmeRecord.HsdMds

/-!
# AmeRecord.MixedPhase — Formal Mixed-Phase Quantum State Verifier (Pandya Prop. 2)

Zero-dependency Lean 4.16.0 formalization of mixed-phase `AME(N, 2q)` states
(`arXiv:2612.00509` Proposition 2) for odd prime powers `q = p^e`:

1. Prime fields `𝔽_p` (`p ≥ 3` odd) and general finite fields `𝔽_q` (`q = p^e`)
   with additive Frobenius trace `Tr : 𝔽_q → 𝔽_p`.
2. Finite-sum bijection invariance, hypercube `vecSum` Fubini product theorem,
   and partition split lemmas (`SplitEmb`).
3. Abstract unitary character-cancellation theorem (`pandya_two_step_cancellation`):
   - Step 1 (`y_T` sum over `𝔽_q^m`): vanishes unless `C_TA α + B_AT^T β = 0`;
     when `(R, R_inv)` witnesses `R * C_TA = [I_k; 0]`, solubility forces
     `P_null * (-B_AT^T β) = 0` and uniquely determines `α = C_plus * (-B_AT^T β)`.
   - Step 2 (`x_T` sum over `{0, 1}^m`):
     - When `G3 = none`, decouples into `∏_{t ∈ T} (1 + (-1)^{σ_t} χ(Tr(c_t)))`,
       vanishing whenever `∃ t ∈ T` has `σ_t ≡ 1 (mod 2)` and `Tr(c_t) = 0`.
     - When `G3 = some (a, b, c)`, exact cyclotomic sums in `ℤ[ζ_p]` vanish
       whenever all `p` residue weights are equal.
4. Verified balanced-cut checkers (`checkMixedPhaseNoG3`, `checkMixedPhaseWithG3`)
   and formal `IsMixedPhaseAme` soundness theorems.
-/

namespace AmeRecord

/-! ## 1. Finite Sums, Bijections & Hypercube Product Factoring -/

section FinSumHelpers

variable {C : Type} (R : CommRingSpec C)

theorem finSum_split_at {n : Nat} (i0 : Fin n) (f g : Fin n → C) (v : C)
    (hi0 : f i0 = R.add (g i0) v)
    (hother : ∀ i : Fin n, i ≠ i0 → f i = g i) :
    R.finSum n f = R.add (R.finSum n g) v := by
  let d : Fin n → C := fun i => if i = i0 then v else R.zero
  have hfeq : ∀ i : Fin n, f i = R.add (g i) (d i) := by
    intro i
    by_cases heq : i = i0
    · subst heq; dsimp only [d]; rw [if_pos rfl, hi0]
    · dsimp only [d]; rw [if_neg heq, hother i heq, R.add_zero]
  rw [R.finSum_ext hfeq, R.finSum_add]
  congr 1
  exact R.finSum_single i0 v d (by dsimp only [d]; exact if_pos rfl)
    (fun i hne => by dsimp only [d]; exact if_neg hne)

theorem finSum_bij {n : Nat} (π πInv : Fin n → Fin n)
    (hL : ∀ i : Fin n, πInv (π i) = i)
    (hR : ∀ j : Fin n, π (πInv j) = j)
    (f : Fin n → C) :
    R.finSum n (fun i => f (π i)) = R.finSum n f := by
  have hstep : ∀ k : Nat,
      R.finSum n (fun i => if (π i).val < k then f (π i) else R.zero) =
      R.finSum n (fun j => if j.val < k then f j else R.zero) := by
    intro k
    induction k with
    | zero =>
      have hl : ∀ i : Fin n, (if (π i).val < 0 then f (π i) else R.zero) = R.zero := fun _ =>
        if_neg (Nat.not_lt_zero _)
      have hr : ∀ j : Fin n, (if j.val < 0 then f j else R.zero) = R.zero := fun _ =>
        if_neg (Nat.not_lt_zero _)
      rw [R.finSum_ext hl, R.finSum_ext hr]
    | succ k' ih =>
      by_cases hk : k' < n
      · let j0 : Fin n := ⟨k', hk⟩
        let i0 : Fin n := πInv j0
        have hLHS := finSum_split_at R i0
          (fun i => if (π i).val < k' + 1 then f (π i) else R.zero)
          (fun i => if (π i).val < k' then f (π i) else R.zero)
          (f j0)
          (by
            dsimp only
            have hpi : π i0 = j0 := hR j0
            have hval : (π i0).val = k' := congrArg Fin.val hpi
            rw [if_pos (by omega), if_neg (by omega), R.zero_add, hpi])
          (fun i hne => by
            dsimp only
            by_cases hlt : (π i).val < k'
            · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
            · have hne' : (π i).val ≠ k' := by
                intro heq
                apply hne
                have hpi : π i = j0 := Fin.ext heq
                have := congrArg πInv hpi
                rw [hL i] at this
                exact this
              have hn1 : ¬ ((π i).val < k' + 1) := by omega
              rw [if_neg hn1, if_neg hlt])
        have hRHS := finSum_split_at R j0
          (fun j => if j.val < k' + 1 then f j else R.zero)
          (fun j => if j.val < k' then f j else R.zero)
          (f j0)
          (by dsimp only; rw [if_pos (Nat.lt_succ_self _), if_neg (Nat.lt_irrefl _), R.zero_add])
          (fun j hne => by
            dsimp only
            by_cases hlt : j.val < k'
            · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
            · have hne' : j.val ≠ k' := fun heq => hne (Fin.ext heq)
              have hn1 : ¬ (j.val < k' + 1) := by omega
              rw [if_neg hn1, if_neg hlt])
        rw [hLHS, hRHS, ih]
      · have heqL : ∀ i : Fin n,
            (if (π i).val < k' + 1 then f (π i) else R.zero) =
            (if (π i).val < k' then f (π i) else R.zero) := by
          intro i
          have h1 : (π i).val < k' := Nat.lt_of_lt_of_le (π i).isLt (Nat.le_of_not_lt hk)
          rw [if_pos (Nat.lt_succ_of_lt h1), if_pos h1]
        have heqR : ∀ j : Fin n,
            (if j.val < k' + 1 then f j else R.zero) =
            (if j.val < k' then f j else R.zero) := by
          intro j
          have h1 : j.val < k' := Nat.lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hk)
          rw [if_pos (Nat.lt_succ_of_lt h1), if_pos h1]
        rw [R.finSum_ext heqL, R.finSum_ext heqR, ih]
  have hq := hstep n
  have h1 : R.finSum n (fun i => if (π i).val < n then f (π i) else R.zero) =
            R.finSum n (fun i => f (π i)) :=
    R.finSum_ext (fun i => if_pos (π i).isLt)
  have h2 : R.finSum n (fun j => if j.val < n then f j else R.zero) =
            R.finSum n f :=
    R.finSum_ext (fun j => if_pos j.isLt)
  rw [← h1, ← h2]
  exact hq

def finProd : (n : Nat) → (Fin n → C) → C
  | 0, _ => R.one
  | n' + 1, f => R.mul (finProd n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                       (f ⟨n', Nat.lt_succ_self n'⟩)

theorem finProd_ext {n : Nat} {f g : Fin n → C} (h : ∀ i, f i = g i) :
    finProd R n f = finProd R n g := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [finProd]
    rw [ih (fun _ => h _), h _]

theorem finProd_mul_split {n : Nat} (f g : Fin n → C) :
    finProd R n (fun i => R.mul (f i) (g i)) = R.mul (finProd R n f) (finProd R n g) := by
  induction n with
  | zero => simp only [finProd]; exact (R.one_mul _).symm
  | succ n' ih =>
    simp only [finProd]
    rw [ih, R.mul_assoc, ← R.mul_assoc (finProd R n' (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) _ _,
        R.mul_comm (finProd R n' (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) _,
        R.mul_assoc (f ⟨n', Nat.lt_succ_self n'⟩) _ _,
        ← R.mul_assoc (finProd R n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) _ _]

theorem finProd_one_fn (n : Nat) : finProd R n (fun _ => R.one) = R.one := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [finProd]
    rw [ih, R.one_mul]

theorem finProd_zero_of_mem {n : Nat} (f : Fin n → C) (i0 : Fin n) (h0 : f i0 = R.zero) :
    finProd R n f = R.zero := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n' ih =>
    simp only [finProd]
    by_cases hlast : i0.val = n'
    · have heq : i0 = ⟨n', Nat.lt_succ_self n'⟩ := Fin.ext hlast
      rw [← heq, h0, R.mul_zero]
    · have hlt : i0.val < n' := by have := i0.isLt; omega
      have hih := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨i0.val, hlt⟩
        (by
          have heq : (⟨i0.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n' + 1)) = i0 := Fin.ext rfl
          change f ⟨i0.val, Nat.lt_succ_of_lt hlt⟩ = R.zero
          rw [heq]; exact h0)
      rw [hih, R.zero_mul]

def vecSum (B : Nat) : (m : Nat) → (Vec (Fin B) m → C) → C
  | 0, F => F Fin.elim0
  | m' + 1, F =>
    R.finSum B (fun u =>
      vecSum B m' (fun v => F (fun j =>
        if hj : j.val < m' then v ⟨j.val, hj⟩ else u)))

theorem vecSum_ext (B : Nat) :
    ∀ (m : Nat) {F G : Vec (Fin B) m → C}, (∀ v, F v = G v) →
      vecSum R B m F = vecSum R B m G
  | 0, _, _, h => h Fin.elim0
  | m' + 1, _, _, h => by
    simp only [vecSum]
    exact R.finSum_ext (fun _ => vecSum_ext B m' (fun _ => h _))

theorem vecSum_add (B : Nat) :
    ∀ (m : Nat) (F G : Vec (Fin B) m → C),
      vecSum R B m (fun v => R.add (F v) (G v)) =
      R.add (vecSum R B m F) (vecSum R B m G)
  | 0, _, _ => rfl
  | m' + 1, F, G => by
    simp only [vecSum]
    rw [← R.finSum_add]
    exact R.finSum_ext (fun _ => vecSum_add B m' _ _)

theorem vecSum_mul_left (B : Nat) :
    ∀ (m : Nat) (c : C) (F : Vec (Fin B) m → C),
      vecSum R B m (fun v => R.mul c (F v)) = R.mul c (vecSum R B m F)
  | 0, _, _ => rfl
  | m' + 1, c, F => by
    simp only [vecSum]
    rw [R.finSum_mul_left]
    exact R.finSum_ext (fun _ => vecSum_mul_left B m' c _)

theorem vecSum_mul_right (B : Nat) (m : Nat) (F : Vec (Fin B) m → C) (c : C) :
    vecSum R B m (fun v => R.mul (F v) c) = R.mul (vecSum R B m F) c := by
  have heq : (fun v => R.mul (F v) c) = (fun v => R.mul c (F v)) := by
    funext v; exact R.mul_comm (F v) c
  rw [heq, vecSum_mul_left, R.mul_comm]

theorem vecSum_const_one (B : Nat) :
    ∀ (m : Nat), vecSum R B m (fun _ => R.one) =
      finProd R m (fun _ => R.finSum B (fun _ => R.one))
  | 0 => rfl
  | m' + 1 => by
    simp only [vecSum, finProd]
    have ih := vecSum_const_one B m'
    rw [R.finSum_ext (fun _ => ih)]
    rw [← R.one_mul (R.finSum B (fun _ => finProd R m' (fun _ => R.finSum B (fun _ => R.one))))]
    let p := finProd R m' (fun _ => R.finSum B (fun _ => R.one))
    change R.mul R.one (R.finSum B (fun _ => p)) = R.mul p (R.finSum B (fun _ => R.one))
    rw [R.one_mul]
    have hm : (fun _ : Fin B => p) = (fun _ : Fin B => R.mul p R.one) := by
      funext _; exact (R.mul_one p).symm
    rw [hm, ← R.finSum_mul_left]

theorem vecSum_finSum_swap (B1 B2 : Nat) (m1 : Nat) (F : Vec (Fin B1) m1 → Fin B2 → C) :
    vecSum R B1 m1 (fun v1 => R.finSum B2 (fun u2 => F v1 u2)) =
    R.finSum B2 (fun u2 => vecSum R B1 m1 (fun v1 => F v1 u2)) := by
  induction m1 with
  | zero => rfl
  | succ m1' ih =>
    simp only [vecSum]
    have h1 : ∀ u1 : Fin B1,
        vecSum R B1 m1' (fun v => R.finSum B2 (fun u2 => F (fun j => if hj : j.val < m1' then v ⟨j.val, hj⟩ else u1) u2)) =
        R.finSum B2 (fun u2 => vecSum R B1 m1' (fun v => F (fun j => if hj : j.val < m1' then v ⟨j.val, hj⟩ else u1) u2)) :=
      fun _ => ih _
    rw [R.finSum_ext h1, R.finSum_swap]

theorem vecSum_swap (B1 B2 : Nat) :
    ∀ (m1 m2 : Nat) (F : Vec (Fin B1) m1 → Vec (Fin B2) m2 → C),
      vecSum R B1 m1 (fun v1 => vecSum R B2 m2 (fun v2 => F v1 v2)) =
      vecSum R B2 m2 (fun v2 => vecSum R B1 m1 (fun v1 => F v1 v2))
  | _, 0, _ => rfl
  | m1, m2' + 1, F => by
    simp only [vecSum]
    rw [vecSum_finSum_swap]
    exact R.finSum_ext (fun u => vecSum_swap B1 B2 m1 m2' _)

theorem vecSum_finProd (B : Nat) :
    ∀ (m : Nat) (g : Fin m → Fin B → C),
      vecSum R B m (fun v => finProd R m (fun j => g j (v j))) =
      finProd R m (fun j => R.finSum B (fun u => g j u))
  | 0, _ => rfl
  | m' + 1, g => by
    simp only [vecSum, finProd]
    have hpull : ∀ u : Fin B,
        vecSum R B m' (fun v => R.mul
          (finProd R m' (fun i =>
            g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              (if hj : i.val < m' then v ⟨i.val, hj⟩ else u)))
          (g ⟨m', Nat.lt_succ_self m'⟩
            (if hj : m' < m' then v ⟨m', hj⟩ else u))) =
        R.mul
          (vecSum R B m' (fun v => finProd R m' (fun i =>
            g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (v i))))
          (g ⟨m', Nat.lt_succ_self m'⟩ u) := by
      intro u
      have h1 : ∀ v : Vec (Fin B) m',
          R.mul
            (finProd R m' (fun i =>
              g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                (if hj : i.val < m' then v ⟨i.val, hj⟩ else u)))
            (g ⟨m', Nat.lt_succ_self m'⟩
              (if hj : m' < m' then v ⟨m', hj⟩ else u)) =
          R.mul
            (finProd R m' (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (v i)))
            (g ⟨m', Nat.lt_succ_self m'⟩ u) := by
        intro v
        congr 1
        · apply finProd_ext; intro i; congr 1
          rw [dif_pos i.isLt]
        · congr 1; rw [dif_neg (Nat.lt_irrefl m')]
      rw [vecSum_ext R B m' h1, vecSum_mul_right]
    rw [R.finSum_ext hpull]
    rw [vecSum_finProd B m' (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    exact (R.finSum_mul_left B _ _).symm

end FinSumHelpers

/-! ## 2. Odd Prime Fields `𝔽_p` & Finite Extensions `𝔽_q` with Trace `Tr : 𝔽_q → 𝔽_p` -/

def fpPowMod (p a exp : Nat) : Nat :=
  let rec loop : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, acc => acc
    | fuel + 1, e, base, acc =>
      if e == 0 then acc
      else
        let acc' := if e % 2 == 1 then (acc * base) % p else acc
        loop fuel (e / 2) ((base * base) % p) acc'
  loop (exp + 1) exp (a % p) (1 % p)

private theorem nat_mul_mod_left (a b n : Nat) : ((a % n) * b) % n = (a * b) % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem nat_mul_mod_right (a b n : Nat) : (a * (b % n)) % n = (a * b) % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem boolAndL {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true a b |>.mp h).1

private theorem boolAndR {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true a b |>.mp h).2

def checkPrimeFieldInv (p : Nat) : Bool :=
  (3 ≤ p) && (p % 2 == 1) &&
  allFinBool p (fun a => a == 0 || (a * fpPowMod p a (p - 2)) % p == 1)

def fpFieldSpec (p : Nat) (hcert : checkPrimeFieldInv p = true) : FieldSpec (Fin p) :=
  have hp3 : p ≥ 3 := by
    dsimp only [checkPrimeFieldInv] at hcert
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hcert).1).1
  { zero := ⟨0, by omega⟩
    one := ⟨1, by omega⟩
    add := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩
    neg := fun a => ⟨(p - (a.val % p)) % p, Nat.mod_lt _ (by omega)⟩
    mul := fun a b => ⟨(a.val * b.val) % p, Nat.mod_lt _ (by omega)⟩
    inv := fun a => ⟨fpPowMod p a.val (p - 2) % p, Nat.mod_lt _ (by omega)⟩
    add_assoc := fun a b c => by
      apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    add_comm := fun a b => by
      apply Fin.ext; dsimp only; rw [Nat.add_comm]
    zero_add := fun a => by
      apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
    add_left_neg := fun a => by
      apply Fin.ext; dsimp only
      have ha : a.val % p = a.val := Nat.mod_eq_of_lt a.isLt
      rw [ha, Nat.mod_add_mod]
      by_cases hz : a.val = 0
      · rw [hz, Nat.sub_zero, Nat.add_zero, Nat.mod_self]
      · have hle : a.val ≤ p := Nat.le_of_lt a.isLt
        rw [Nat.sub_add_cancel hle, Nat.mod_self]
    mul_assoc := fun a b c => by
      apply Fin.ext; dsimp only
      rw [nat_mul_mod_left, nat_mul_mod_right, Nat.mul_assoc]
    mul_comm := fun a b => by
      apply Fin.ext; dsimp only; rw [Nat.mul_comm]
    one_mul := fun a => by
      apply Fin.ext; dsimp only; rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
    left_distrib := fun a b c => by
      apply Fin.ext; dsimp only
      rw [nat_mul_mod_right, Nat.mul_add, Nat.add_mod_mod, Nat.mod_add_mod]
    zero_ne_one := by
      intro h; have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega
    mul_inv_cancel := fun a ha => by
      apply Fin.ext; dsimp only
      have hall := allFinBool_sound (Bool.and_eq_true _ _ |>.mp hcert).2 a.val a.isLt
      have hne0 : (a.val == 0) = false := beq_false_of_ne (fun h0 => ha (Fin.ext h0))
      rw [hne0, Bool.false_or] at hall
      rw [nat_mul_mod_right]
      exact beq_iff_eq.mp hall }

structure MixedFieldSpec (p q : Nat) where
  hp3 : p ≥ 3
  hpOdd : p % 2 = 1
  hqPos : q ≥ 3
  Fp : FieldSpec (Fin p)
  Fq : FieldSpec (Fin q)
  embedFp : Fin p → Fin q
  embedFp_zero : embedFp Fp.zero = Fq.zero
  embedFp_one : embedFp Fp.one = Fq.one
  embedFp_add : ∀ a b, embedFp (Fp.add a b) = Fq.add (embedFp a) (embedFp b)
  embedFp_neg : ∀ a, embedFp (Fp.neg a) = Fq.neg (embedFp a)
  embedFp_mul : ∀ a b, embedFp (Fp.mul a b) = Fq.mul (embedFp a) (embedFp b)
  tr : Fin q → Fin p
  tr_zero : tr Fq.zero = Fp.zero
  tr_add : ∀ a b, tr (Fq.add a b) = Fp.add (tr a) (tr b)
  tr_neg : ∀ a, tr (Fq.neg a) = Fp.neg (tr a)
  tr_surj : ∃ w : Fin q, tr w = Fp.one

def fpMixedFieldSpec (p : Nat) (hcert : checkPrimeFieldInv p = true) :
    MixedFieldSpec p p :=
  have hp3 : p ≥ 3 := by
    dsimp only [checkPrimeFieldInv] at hcert
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hcert).1).1
  have hpOdd : p % 2 = 1 := by
    dsimp only [checkPrimeFieldInv] at hcert
    exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hcert).1).2
  let Fp := fpFieldSpec p hcert
  { hp3 := hp3
    hpOdd := hpOdd
    hqPos := hp3
    Fp := Fp
    Fq := Fp
    embedFp := id
    embedFp_zero := rfl
    embedFp_one := rfl
    embedFp_add := fun _ _ => rfl
    embedFp_neg := fun _ => rfl
    embedFp_mul := fun _ _ => rfl
    tr := id
    tr_zero := rfl
    tr_add := fun _ _ => rfl
    tr_neg := fun _ => rfl
    tr_surj := ⟨Fp.one, rfl⟩ }

/-- General finite-field extension `𝔽_q = 𝔽_p[t]/(P(t))` table certificate for `e ≥ 1`. -/
structure MixedFqCert where
  p : Nat
  e : Nat
  q : Nat
  modLow : List Nat
  embedTab : Nat → Nat
  trTab : Nat → Nat
  addTab : Nat → Nat → Nat
  mulTab : Nat → Nat → Nat
  negTab : Nat → Nat
  invTab : Nat → Nat
  toPolyTab : Nat → List Nat
  trWitness : Nat

def polyTrace (p e : Nat) (modLow x : List Nat) : Nat :=
  let rec loop : Nat → List Nat → List Nat → List Nat
    | 0, _, acc => acc
    | k + 1, cur, acc => loop k (polyPowMod p e modLow cur p) (polyAdd p acc cur)
  let sumP := loop e x (polyZero e)
  sumP.headD 0

def checkMixedFqCert (c : MixedFqCert) : Bool :=
  checkPrimeFieldInv c.p &&
  (1 ≤ c.e) && (3 ≤ c.q) && (c.modLow.length == c.e) &&
  (c.trWitness < c.q) && (c.trTab c.trWitness == 1) &&
  (c.addTab 0 0 == 0) && (c.trTab 0 == 0) &&
  (c.embedTab 0 == 0) && (c.embedTab 1 == 1) &&
  allFinBool c.p (fun r =>
    c.embedTab r < c.q &&
    allFinBool c.p (fun s =>
      (c.embedTab ((r + s) % c.p) == c.addTab (c.embedTab r) (c.embedTab s)) &&
      (c.embedTab ((c.p - (r % c.p)) % c.p) == c.negTab (c.embedTab r)) &&
      (c.embedTab ((r * s) % c.p) == c.mulTab (c.embedTab r) (c.embedTab s)))) &&
  allFinBool c.q (fun x =>
    let px := c.toPolyTab x
    (px.length == c.e) &&
    ((x == 0) == (px == polyZero c.e)) &&
    ((x == 1) == (px == polyOne c.p c.e)) &&
    (c.trTab x < c.p) &&
    (c.trTab x == polyTrace c.p c.e c.modLow px) &&
    (c.negTab x < c.q) && (c.invTab x < c.q) &&
    (c.addTab 0 x == x) && (c.addTab (c.negTab x) x == 0) &&
    (c.mulTab 1 x == x) &&
    (if x == 0 then c.invTab 0 == 0 else c.mulTab x (c.invTab x) == 1) &&
    allFinBool c.q (fun y =>
      (c.addTab x y < c.q) && (c.mulTab x y < c.q) &&
      (c.addTab x y == c.addTab y x) && (c.mulTab x y == c.mulTab y x) &&
      (c.toPolyTab (c.addTab x y) == polyAdd c.p px (c.toPolyTab y)) &&
      (c.toPolyTab (c.mulTab x y) == polyMulMod c.p c.e c.modLow px (c.toPolyTab y)) &&
      (c.trTab (c.addTab x y) == (c.trTab x + c.trTab y) % c.p) &&
      (if x < y then px != c.toPolyTab y else true) &&
      allFinBool c.q (fun z =>
        (c.addTab (c.addTab x y) z == c.addTab x (c.addTab y z)) &&
        (c.mulTab (c.mulTab x y) z == c.mulTab x (c.mulTab y z)) &&
        (c.mulTab x (c.addTab y z) == c.addTab (c.mulTab x y) (c.mulTab x z))))) &&
  allFinBool c.q (fun x =>
    c.trTab (c.negTab x) == (c.p - (c.trTab x % c.p)) % c.p)

def fqExtMixedFieldSpec (c : MixedFqCert) (hcert : checkMixedFqCert c = true) :
    MixedFieldSpec c.p c.q :=
  have hNegTrAll := allFinBool_sound (boolAndR hcert)
  let b11 := boolAndL hcert
  have hElemAll := allFinBool_sound (boolAndR b11)
  let b10 := boolAndL b11
  have hEmbAll := allFinBool_sound (boolAndR b10)
  let b9 := boolAndL b10
  have hEmb1 : c.embedTab 1 = 1 := beq_iff_eq.mp (boolAndR b9)
  let b8 := boolAndL b9
  have hEmb0 : c.embedTab 0 = 0 := beq_iff_eq.mp (boolAndR b8)
  let b7 := boolAndL b8
  have hTr0 : c.trTab 0 = 0 := beq_iff_eq.mp (boolAndR b7)
  let b6 := boolAndL b7
  let b5 := boolAndL b6
  have hWit1 : c.trTab c.trWitness = 1 := beq_iff_eq.mp (boolAndR b5)
  let b4 := boolAndL b5
  have hWitLt : c.trWitness < c.q := of_decide_eq_true (boolAndR b4)
  let b3 := boolAndL b4
  let b2 := boolAndL b3
  have hqPos : c.q ≥ 3 := of_decide_eq_true (boolAndR b2)
  let b1 := boolAndL b2
  have hPrimeInv : checkPrimeFieldInv c.p = true := boolAndL b1
  have hp3 : c.p ≥ 3 := by
    dsimp only [checkPrimeFieldInv] at hPrimeInv
    exact of_decide_eq_true (boolAndL (boolAndL hPrimeInv))
  have hpOdd : c.p % 2 = 1 := by
    dsimp only [checkPrimeFieldInv] at hPrimeInv
    exact beq_iff_eq.mp (boolAndR (boolAndL hPrimeInv))
  let Fp := fpFieldSpec c.p hPrimeInv
  let Fq : FieldSpec (Fin c.q) :=
    { zero := ⟨0, by omega⟩
      one := ⟨1, by omega⟩
      add := fun x y =>
        let hx := hElemAll x.val x.isLt
        let hy := allFinBool_sound (boolAndR hx) y.val y.isLt
        ⟨c.addTab x.val y.val,
         of_decide_eq_true (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL hy))))))))⟩
      neg := fun x =>
        let hx := boolAndL (hElemAll x.val x.isLt)
        ⟨c.negTab x.val,
         of_decide_eq_true (boolAndR (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL hx))))))⟩
      mul := fun x y =>
        let hx := hElemAll x.val x.isLt
        let hy := allFinBool_sound (boolAndR hx) y.val y.isLt
        ⟨c.mulTab x.val y.val,
         of_decide_eq_true (boolAndR (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL hy))))))))⟩
      inv := fun x =>
        let hx := boolAndL (hElemAll x.val x.isLt)
        ⟨c.invTab x.val,
         of_decide_eq_true (boolAndR (boolAndL (boolAndL (boolAndL (boolAndL hx)))))⟩
      add_assoc := fun x y z => by
        apply Fin.ext; dsimp only
        have hx := hElemAll x.val x.isLt
        have hy := allFinBool_sound (boolAndR hx) y.val y.isLt
        have hz := allFinBool_sound (boolAndR hy) z.val z.isLt
        exact beq_iff_eq.mp (boolAndL (boolAndL hz))
      add_comm := fun x y => by
        apply Fin.ext; dsimp only
        have hx := hElemAll x.val x.isLt
        have hy := allFinBool_sound (boolAndR hx) y.val y.isLt
        exact beq_iff_eq.mp (boolAndR (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL hy)))))))
      zero_add := fun x => by
        apply Fin.ext; dsimp only
        have hx := boolAndL (hElemAll x.val x.isLt)
        exact beq_iff_eq.mp (boolAndR (boolAndL (boolAndL (boolAndL hx))))
      add_left_neg := fun x => by
        apply Fin.ext; dsimp only
        have hx := boolAndL (hElemAll x.val x.isLt)
        exact beq_iff_eq.mp (boolAndR (boolAndL (boolAndL hx)))
      mul_assoc := fun x y z => by
        apply Fin.ext; dsimp only
        have hx := hElemAll x.val x.isLt
        have hy := allFinBool_sound (boolAndR hx) y.val y.isLt
        have hz := allFinBool_sound (boolAndR hy) z.val z.isLt
        exact beq_iff_eq.mp (boolAndR (boolAndL hz))
      mul_comm := fun x y => by
        apply Fin.ext; dsimp only
        have hx := hElemAll x.val x.isLt
        have hy := allFinBool_sound (boolAndR hx) y.val y.isLt
        exact beq_iff_eq.mp (boolAndR (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL hy))))))
      one_mul := fun x => by
        apply Fin.ext; dsimp only
        have hx := boolAndL (hElemAll x.val x.isLt)
        exact beq_iff_eq.mp (boolAndR (boolAndL hx))
      left_distrib := fun x y z => by
        apply Fin.ext; dsimp only
        have hx := hElemAll x.val x.isLt
        have hy := allFinBool_sound (boolAndR hx) y.val y.isLt
        have hz := allFinBool_sound (boolAndR hy) z.val z.isLt
        exact beq_iff_eq.mp (boolAndR hz)
      zero_ne_one := by
        intro h; have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega
      mul_inv_cancel := fun x hx => by
        apply Fin.ext; dsimp only
        have hinv := boolAndR (boolAndL (hElemAll x.val x.isLt))
        have hxnz : (x.val == 0) = false := beq_false_of_ne (fun h0 => hx (Fin.ext h0))
        rw [hxnz] at hinv
        exact beq_iff_eq.mp hinv }
  { hp3 := hp3
    hpOdd := hpOdd
    hqPos := hqPos
    Fp := Fp
    Fq := Fq
    embedFp := fun r =>
      ⟨c.embedTab r.val, of_decide_eq_true (boolAndL (hEmbAll r.val r.isLt))⟩
    embedFp_zero := by apply Fin.ext; exact hEmb0
    embedFp_one := by apply Fin.ext; exact hEmb1
    embedFp_add := fun a b => by
      apply Fin.ext; dsimp only [Fp, fpFieldSpec, Fq]
      have ha := boolAndR (hEmbAll a.val a.isLt)
      have hb := allFinBool_sound ha b.val b.isLt
      exact beq_iff_eq.mp (boolAndL (boolAndL hb))
    embedFp_neg := fun a => by
      apply Fin.ext; dsimp only [Fp, fpFieldSpec, Fq]
      have ha := boolAndR (hEmbAll a.val a.isLt)
      have hb := allFinBool_sound ha 0 (by omega)
      exact beq_iff_eq.mp (boolAndR (boolAndL hb))
    embedFp_mul := fun a b => by
      apply Fin.ext; dsimp only [Fp, fpFieldSpec, Fq]
      have ha := boolAndR (hEmbAll a.val a.isLt)
      have hb := allFinBool_sound ha b.val b.isLt
      exact beq_iff_eq.mp (boolAndR hb)
    tr := fun x =>
      let hx := boolAndL (hElemAll x.val x.isLt)
      ⟨c.trTab x.val,
       of_decide_eq_true (boolAndR (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL hx))))))))⟩
    tr_zero := by apply Fin.ext; exact hTr0
    tr_add := fun a b => by
      apply Fin.ext; dsimp only [Fp, fpFieldSpec, Fq]
      have ha := hElemAll a.val a.isLt
      have hb := allFinBool_sound (boolAndR ha) b.val b.isLt
      exact beq_iff_eq.mp (boolAndR (boolAndL (boolAndL hb)))
    tr_neg := fun a => by
      apply Fin.ext; dsimp only [Fp, fpFieldSpec, Fq]
      exact beq_iff_eq.mp (hNegTrAll a.val a.isLt)
    tr_surj := ⟨⟨c.trWitness, hWitLt⟩, Fin.ext hWit1⟩ }

/-! ## 3. Balanced Cut Partitions `SplitEmb` & Symmetric Quadratic Splitting -/

structure SplitEmb (N k m : Nat) where
  toA : Fin k → Fin N
  toT : Fin m → Fin N
  classify : Fin N → Sum (Fin k) (Fin m)
  classify_A : ∀ a : Fin k, classify (toA a) = Sum.inl a
  classify_T : ∀ t : Fin m, classify (toT t) = Sum.inr t
  to_classify : ∀ x : Fin N,
    match classify x with
    | Sum.inl a => toA a = x
    | Sum.inr t => toT t = x

namespace SplitEmb

def joinVec {α : Type} {N k m : Nat} (s : SplitEmb N k m) (xA : Vec α k) (xT : Vec α m) : Vec α N :=
  fun x => match s.classify x with
    | Sum.inl a => xA a
    | Sum.inr t => xT t

theorem joinVec_A {α : Type} {N k m : Nat} (s : SplitEmb N k m) (xA : Vec α k) (xT : Vec α m)
    (a : Fin k) : s.joinVec xA xT (s.toA a) = xA a := by
  dsimp only [joinVec]; rw [s.classify_A]

theorem joinVec_T {α : Type} {N k m : Nat} (s : SplitEmb N k m) (xA : Vec α k) (xT : Vec α m)
    (t : Fin m) : s.joinVec xA xT (s.toT t) = xT t := by
  dsimp only [joinVec]; rw [s.classify_T]

theorem toA_inj {N k m : Nat} (s : SplitEmb N k m) {a1 a2 : Fin k} (h : s.toA a1 = s.toA a2) :
    a1 = a2 := by
  have h1 := congrArg s.classify h
  rw [s.classify_A, s.classify_A] at h1
  exact Sum.inl.inj h1

theorem toT_inj {N k m : Nat} (s : SplitEmb N k m) {t1 t2 : Fin m} (h : s.toT t1 = s.toT t2) :
    t1 = t2 := by
  have h1 := congrArg s.classify h
  rw [s.classify_T, s.classify_T] at h1
  exact Sum.inr.inj h1

theorem disjoint_AT {N k m : Nat} (s : SplitEmb N k m) (a : Fin k) (t : Fin m) :
    s.toA a ≠ s.toT t := by
  intro h
  have h1 := congrArg s.classify h
  rw [s.classify_A, s.classify_T] at h1
  exact Sum.noConfusion h1

end SplitEmb

/-- Upper-triangular bilinear quadratic form `∑_{i < j} M i j z_i z_j` in any ring. -/
def upperTriQuad {α : Type} (R : CommRingSpec α) (N : Nat) (M : Mat α N N) (z : Vec α N) : α :=
  R.finSum N (fun i => R.finSum N (fun j =>
    if i.val < j.val then R.mul (M i j) (R.mul (z i) (z j)) else R.zero))

theorem finSum_split {α : Type} (R : CommRingSpec α) {N k m : Nat} (s : SplitEmb N k m) (f : Fin N → α) :
    R.finSum N f = R.add (R.finSum k (fun a => f (s.toA a))) (R.finSum m (fun t => f (s.toT t))) := by
  let indA : Fin N → α := fun x => match s.classify x with | Sum.inl _ => f x | Sum.inr _ => R.zero
  let indT : Fin N → α := fun x => match s.classify x with | Sum.inl _ => R.zero | Sum.inr _ => f x
  have hfeq : ∀ x : Fin N, f x = R.add (indA x) (indT x) := by
    intro x; dsimp only [indA, indT]
    cases s.classify x with
    | inl _ => exact (R.add_zero _).symm
    | inr _ => exact (R.zero_add _).symm
  rw [R.finSum_ext hfeq, R.finSum_add]
  congr 1
  · have hA : ∀ k' : Nat,
        R.finSum N (fun x => match s.classify x with
          | Sum.inl a => if a.val < k' then f x else R.zero
          | Sum.inr _ => R.zero) =
        R.finSum k (fun a => if a.val < k' then f (s.toA a) else R.zero) := by
      intro k'
      induction k' with
      | zero =>
        have hL : ∀ x, (match s.classify x with | Sum.inl a => if a.val < 0 then f x else R.zero | Sum.inr _ => R.zero) = R.zero := by
          intro x; cases s.classify x with | inl a => exact if_neg (Nat.not_lt_zero _) | inr _ => rfl
        have hR : ∀ a : Fin k, (if a.val < 0 then f (s.toA a) else R.zero) = R.zero := fun _ => if_neg (Nat.not_lt_zero _)
        rw [R.finSum_ext hL, R.finSum_ext hR, R.finSum_zero_fn, R.finSum_zero_fn]
      | succ k' ih =>
        by_cases hk : k' < k
        · let a0 : Fin k := ⟨k', hk⟩
          let x0 : Fin N := s.toA a0
          have hLHS := finSum_split_at R x0
            (fun x => match s.classify x with | Sum.inl a => if a.val < k' + 1 then f x else R.zero | Sum.inr _ => R.zero)
            (fun x => match s.classify x with | Sum.inl a => if a.val < k' then f x else R.zero | Sum.inr _ => R.zero)
            (f x0)
            (by dsimp only; rw [s.classify_A]; dsimp only
                rw [if_pos (Nat.lt_succ_self _), if_neg (Nat.lt_irrefl _), R.zero_add])
            (fun x hne => by
              dsimp only
              cases hc : s.classify x with
              | inr _ => rfl
              | inl a =>
                dsimp only
                by_cases hlt : a.val < k'
                · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
                · have hne' : a.val ≠ k' := by
                    intro heq; apply hne
                    have hae : a = a0 := Fin.ext heq
                    have hxc := s.to_classify x
                    rw [hc, hae] at hxc
                    exact hxc.symm
                  rw [if_neg (by omega), if_neg hlt])
          have hRHS := finSum_split_at R a0
            (fun a => if a.val < k' + 1 then f (s.toA a) else R.zero)
            (fun a => if a.val < k' then f (s.toA a) else R.zero)
            (f x0)
            (by dsimp only; rw [if_pos (Nat.lt_succ_self _), if_neg (Nat.lt_irrefl _), R.zero_add])
            (fun a hne => by
              dsimp only
              by_cases hlt : a.val < k'
              · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
              · have hne' : a.val ≠ k' := fun heq => hne (Fin.ext heq)
                rw [if_neg (by omega), if_neg hlt])
          rw [hLHS, hRHS, ih]
        · have hL : ∀ x, (match s.classify x with | Sum.inl a => if a.val < k' + 1 then f x else R.zero | Sum.inr _ => R.zero) =
                         (match s.classify x with | Sum.inl a => if a.val < k' then f x else R.zero | Sum.inr _ => R.zero) := by
            intro x; cases s.classify x with
            | inr _ => rfl
            | inl a =>
              dsimp only
              have ha := Nat.lt_of_lt_of_le a.isLt (Nat.le_of_not_lt hk)
              rw [if_pos (Nat.lt_succ_of_lt ha), if_pos ha]
          have hR : ∀ a : Fin k, (if a.val < k' + 1 then f (s.toA a) else R.zero) = (if a.val < k' then f (s.toA a) else R.zero) := by
            intro a; have ha := Nat.lt_of_lt_of_le a.isLt (Nat.le_of_not_lt hk); rw [if_pos (Nat.lt_succ_of_lt ha), if_pos ha]
          rw [R.finSum_ext hL, R.finSum_ext hR, ih]
    have hfin := hA k
    have hL : (fun x => match s.classify x with | Sum.inl a => if a.val < k then f x else R.zero | Sum.inr _ => R.zero) = indA := by
      funext x; dsimp only [indA]; cases s.classify x with | inl a => exact if_pos a.isLt | inr _ => rfl
    have hR : (fun a : Fin k => if a.val < k then f (s.toA a) else R.zero) = (fun a => f (s.toA a)) := by
      funext a; exact if_pos a.isLt
    rw [hL, hR] at hfin; exact hfin
  · have hT : ∀ m' : Nat,
        R.finSum N (fun x => match s.classify x with
          | Sum.inl _ => R.zero
          | Sum.inr t => if t.val < m' then f x else R.zero) =
        R.finSum m (fun t => if t.val < m' then f (s.toT t) else R.zero) := by
      intro m'
      induction m' with
      | zero =>
        have hL : ∀ x, (match s.classify x with | Sum.inl _ => R.zero | Sum.inr t => if t.val < 0 then f x else R.zero) = R.zero := by
          intro x; cases s.classify x with | inl _ => rfl | inr t => exact if_neg (Nat.not_lt_zero _)
        have hR : ∀ t : Fin m, (if t.val < 0 then f (s.toT t) else R.zero) = R.zero := fun _ => if_neg (Nat.not_lt_zero _)
        rw [R.finSum_ext hL, R.finSum_ext hR, R.finSum_zero_fn, R.finSum_zero_fn]
      | succ m' ih =>
        by_cases hm : m' < m
        · let t0 : Fin m := ⟨m', hm⟩
          let x0 : Fin N := s.toT t0
          have hLHS := finSum_split_at R x0
            (fun x => match s.classify x with | Sum.inl _ => R.zero | Sum.inr t => if t.val < m' + 1 then f x else R.zero)
            (fun x => match s.classify x with | Sum.inl _ => R.zero | Sum.inr t => if t.val < m' then f x else R.zero)
            (f x0)
            (by dsimp only; rw [s.classify_T]; dsimp only
                rw [if_pos (Nat.lt_succ_self _), if_neg (Nat.lt_irrefl _), R.zero_add])
            (fun x hne => by
              dsimp only
              cases hc : s.classify x with
              | inl _ => rfl
              | inr t =>
                dsimp only
                by_cases hlt : t.val < m'
                · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
                · have hne' : t.val ≠ m' := by
                    intro heq; apply hne
                    have hte : t = t0 := Fin.ext heq
                    have hxc := s.to_classify x
                    rw [hc, hte] at hxc
                    exact hxc.symm
                  rw [if_neg (by omega), if_neg hlt])
          have hRHS := finSum_split_at R t0
            (fun t => if t.val < m' + 1 then f (s.toT t) else R.zero)
            (fun t => if t.val < m' then f (s.toT t) else R.zero)
            (f x0)
            (by dsimp only; rw [if_pos (Nat.lt_succ_self _), if_neg (Nat.lt_irrefl _), R.zero_add])
            (fun t hne => by
              dsimp only
              by_cases hlt : t.val < m'
              · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt]
              · have hne' : t.val ≠ m' := fun heq => hne (Fin.ext heq)
                rw [if_neg (by omega), if_neg hlt])
          rw [hLHS, hRHS, ih]
        · have hL : ∀ x, (match s.classify x with | Sum.inl _ => R.zero | Sum.inr t => if t.val < m' + 1 then f x else R.zero) =
                         (match s.classify x with | Sum.inl _ => R.zero | Sum.inr t => if t.val < m' then f x else R.zero) := by
            intro x; cases s.classify x with
            | inl _ => rfl
            | inr t =>
              dsimp only
              have ht := Nat.lt_of_lt_of_le t.isLt (Nat.le_of_not_lt hm)
              rw [if_pos (Nat.lt_succ_of_lt ht), if_pos ht]
          have hR : ∀ t : Fin m, (if t.val < m' + 1 then f (s.toT t) else R.zero) = (if t.val < m' then f (s.toT t) else R.zero) := by
            intro t; have ht := Nat.lt_of_lt_of_le t.isLt (Nat.le_of_not_lt hm); rw [if_pos (Nat.lt_succ_of_lt ht), if_pos ht]
          rw [R.finSum_ext hL, R.finSum_ext hR, ih]
    have hfin := hT m
    have hL : (fun x => match s.classify x with | Sum.inl _ => R.zero | Sum.inr t => if t.val < m then f x else R.zero) = indT := by
      funext x; dsimp only [indT]; cases s.classify x with | inl _ => rfl | inr t => exact if_pos t.isLt
    have hR : (fun t : Fin m => if t.val < m then f (s.toT t) else R.zero) = (fun t => f (s.toT t)) := by
      funext t; exact if_pos t.isLt
    rw [hL, hR] at hfin; exact hfin

theorem upperTriQuad_split_diff {α : Type} (R : CommRingSpec α) {N k m : Nat}
    (s : SplitEmb N k m) (M : Mat α N N) (hSym : ∀ i j, M i j = M j i)
    (zA z'A : Vec α k) (zT : Vec α m) :
    R.sub (upperTriQuad R N M (s.joinVec zA zT)) (upperTriQuad R N M (s.joinVec z'A zT)) =
    R.add
      (R.sub (R.finSum k (fun a1 => R.finSum k (fun a2 =>
               if (s.toA a1).val < (s.toA a2).val then R.mul (M (s.toA a1) (s.toA a2)) (R.mul (zA a1) (zA a2)) else R.zero)))
             (R.finSum k (fun a1 => R.finSum k (fun a2 =>
               if (s.toA a1).val < (s.toA a2).val then R.mul (M (s.toA a1) (s.toA a2)) (R.mul (z'A a1) (z'A a2)) else R.zero))))
      (R.finSum m (fun t => R.mul (zT t) (R.finSum k (fun a =>
        R.mul (M (s.toT t) (s.toA a)) (R.sub (zA a) (z'A a)))))) := by
  let g (z : Vec α N) (i j : Fin N) : α :=
    if i.val < j.val then R.mul (M i j) (R.mul (z i) (z j)) else R.zero
  have hdiff_split : ∀ z : Vec α N,
      upperTriQuad R N M z =
      R.add
        (R.add
          (R.finSum k (fun a1 => R.finSum k (fun a2 => g z (s.toA a1) (s.toA a2))))
          (R.finSum k (fun a => R.finSum m (fun t => g z (s.toA a) (s.toT t)))))
        (R.add
          (R.finSum m (fun t => R.finSum k (fun a => g z (s.toT t) (s.toA a))))
          (R.finSum m (fun t1 => R.finSum m (fun t2 => g z (s.toT t1) (s.toT t2))))) := by
    intro z
    dsimp only [upperTriQuad]
    rw [finSum_split R s (fun i => R.finSum N (g z i))]
    have hA : (fun a => R.finSum N (g z (s.toA a))) =
              (fun a => R.add (R.finSum k (fun a2 => g z (s.toA a) (s.toA a2)))
                              (R.finSum m (fun t => g z (s.toA a) (s.toT t)))) := by
      funext a; exact finSum_split R s (g z (s.toA a))
    have hT : (fun t => R.finSum N (g z (s.toT t))) =
              (fun t => R.add (R.finSum k (fun a => g z (s.toT t) (s.toA a)))
                              (R.finSum m (fun t2 => g z (s.toT t) (s.toT t2)))) := by
      funext t; exact finSum_split R s (g z (s.toT t))
    rw [hA, hT, R.finSum_add, R.finSum_add]
  let z1 := s.joinVec zA zT
  let z2 := s.joinVec z'A zT
  have hTT : R.finSum m (fun t1 => R.finSum m (fun t2 => g z1 (s.toT t1) (s.toT t2))) =
             R.finSum m (fun t1 => R.finSum m (fun t2 => g z2 (s.toT t1) (s.toT t2))) := by
    apply R.finSum_ext; intro t1; apply R.finSum_ext; intro t2
    dsimp only [g, z1, z2]; rw [s.joinVec_T, s.joinVec_T, s.joinVec_T, s.joinVec_T]
  have hCross1 : ∀ zA0 : Vec α k,
      R.add
        (R.finSum k (fun a => R.finSum m (fun t => g (s.joinVec zA0 zT) (s.toA a) (s.toT t))))
        (R.finSum m (fun t => R.finSum k (fun a => g (s.joinVec zA0 zT) (s.toT t) (s.toA a)))) =
      R.finSum m (fun t => R.mul (zT t) (R.finSum k (fun a => R.mul (M (s.toT t) (s.toA a)) (zA0 a)))) := by
    intro zA0
    rw [R.finSum_swap (m := k) (n := m), ← R.finSum_add]
    apply R.finSum_ext; intro t
    rw [← R.finSum_add, R.finSum_mul_left]
    apply R.finSum_ext; intro a
    dsimp only [g]
    rw [s.joinVec_A, s.joinVec_T]
    by_cases hlt : (s.toA a).val < (s.toT t).val
    · have hn : ¬ ((s.toT t).val < (s.toA a).val) := by omega
      rw [if_pos hlt, if_neg hn, R.add_zero, hSym (s.toA a) (s.toT t)]
      rw [R.mul_comm (zA0 a) (zT t), ← R.mul_assoc, R.mul_comm (M (s.toT t) (s.toA a)) (zT t), R.mul_assoc]
    · have hne : (s.toA a).val ≠ (s.toT t).val := fun hv => s.disjoint_AT a t (Fin.ext hv)
      have hgt : (s.toT t).val < (s.toA a).val := by omega
      rw [if_neg hlt, if_pos hgt, R.zero_add]
      rw [← R.mul_assoc, R.mul_comm (M (s.toT t) (s.toA a)) (zT t), R.mul_assoc]
  have hDiffCross :
      R.sub (R.finSum m (fun t => R.mul (zT t) (R.finSum k (fun a => R.mul (M (s.toT t) (s.toA a)) (zA a)))))
            (R.finSum m (fun t => R.mul (zT t) (R.finSum k (fun a => R.mul (M (s.toT t) (s.toA a)) (z'A a))))) =
      R.finSum m (fun t => R.mul (zT t) (R.finSum k (fun a => R.mul (M (s.toT t) (s.toA a)) (R.sub (zA a) (z'A a))))) := by
    dsimp only [CommRingSpec.sub]
    rw [R.finSum_neg, ← R.finSum_add]
    apply R.finSum_ext; intro t
    rw [← R.mul_neg, ← R.left_distrib, R.finSum_neg, ← R.finSum_add]
    congr 1; apply R.finSum_ext; intro a
    rw [← R.mul_neg, ← R.left_distrib]
  -- Assemble AA + cross + TT cancellation
  have hAA_join : ∀ zA0 : Vec α k,
      R.finSum k (fun a1 => R.finSum k (fun a2 => g (s.joinVec zA0 zT) (s.toA a1) (s.toA a2))) =
      R.finSum k (fun a1 => R.finSum k (fun a2 =>
        if (s.toA a1).val < (s.toA a2).val then R.mul (M (s.toA a1) (s.toA a2)) (R.mul (zA0 a1) (zA0 a2)) else R.zero)) := by
    intro zA0; apply R.finSum_ext; intro a1; apply R.finSum_ext; intro a2
    dsimp only [g]; rw [s.joinVec_A, s.joinVec_A]
  rw [hdiff_split z1, hdiff_split z2]
  dsimp only [CommRingSpec.sub]
  -- Reassociate each side as ((AA + cross) + TT) and cancel TT
  have hReassoc : ∀ A B C D : α, R.add (R.add A B) (R.add C D) = R.add (R.add A (R.add B C)) D := by
    intro A B C D
    rw [← R.add_assoc (R.add A B) C D, R.add_assoc A B C]
  rw [hReassoc, hReassoc]
  have hTT' := hTT
  rw [hTT']
  -- (X + TT) - (Y + TT) = X - Y
  let X1 := R.finSum k (fun a1 => R.finSum k (fun a2 => g z1 (s.toA a1) (s.toA a2)))
  let Y1 := R.finSum k (fun a1 => R.finSum m (fun t => g z1 (s.toA a1) (s.toT t)))
  let Z1 := R.finSum m (fun t => R.finSum k (fun a => g z1 (s.toT t) (s.toA a)))
  let X2 := R.finSum k (fun a1 => R.finSum k (fun a2 => g z2 (s.toA a1) (s.toA a2)))
  let Y2 := R.finSum k (fun a1 => R.finSum m (fun t => g z2 (s.toA a1) (s.toT t)))
  let Z2 := R.finSum m (fun t => R.finSum k (fun a => g z2 (s.toT t) (s.toA a)))
  let TT := R.finSum m (fun t1 => R.finSum m (fun t2 => g z2 (s.toT t1) (s.toT t2)))
  have hCancelTT : R.add (R.add (R.add X1 (R.add Y1 Z1)) TT) (R.neg (R.add (R.add X2 (R.add Y2 Z2)) TT)) =
                   R.add (R.add X1 (R.neg X2)) (R.add (R.add Y1 Z1) (R.neg (R.add Y2 Z2))) := by
    rw [R.neg_add, R.add_assoc (R.add X1 (R.add Y1 Z1)) TT _,
        ← R.add_assoc TT (R.neg (R.add X2 (R.add Y2 Z2))) (R.neg TT),
        R.add_comm TT (R.neg (R.add X2 (R.add Y2 Z2))),
        R.add_assoc (R.neg (R.add X2 (R.add Y2 Z2))) TT (R.neg TT),
        R.add_right_neg, R.add_zero, R.neg_add,
        R.add_assoc X1 (R.add Y1 Z1) _,
        ← R.add_assoc (R.add Y1 Z1) (R.neg X2) _,
        R.add_comm (R.add Y1 Z1) (R.neg X2),
        R.add_assoc (R.neg X2) (R.add Y1 Z1) _,
        ← R.add_assoc X1 (R.neg X2) _]
  rw [hCancelTT]
  congr 1
  · dsimp only [X1, X2, z1, z2]; rw [hAA_join zA, hAA_join z'A]
  · dsimp only [Y1, Z1, Y2, Z2, z1, z2]
    rw [hCross1 zA, hCross1 z'A]
    exact hDiffCross

/-! ## 4. Unitary Character Rings & Pandya Two-Step Cancellation Theorem -/

structure UnitaryCharSpec {p : Nat} (Fp : FieldSpec (Fin p)) (C : Type) where
  R : CommRingSpec C
  χ : Fin p → C
  χ_zero : χ Fp.zero = R.one
  χ_add : ∀ a b : Fin p, χ (Fp.add a b) = R.mul (χ a) (χ b)
  χ_cancel_one : ∀ x : C, R.mul (R.sub R.one (χ Fp.one)) x = R.zero → x = R.zero
  conj : C → C
  conj_one : conj R.one = R.one
  conj_add : ∀ x y : C, conj (R.add x y) = R.add (conj x) (conj y)
  conj_mul : ∀ x y : C, conj (R.mul x y) = R.mul (conj x) (conj y)
  conj_χ : ∀ a : Fin p, conj (χ a) = χ (Fp.neg a)

theorem unitaryChar_conj_zero {p : Nat} {Fp : FieldSpec (Fin p)} {C : Type}
    (UC : UnitaryCharSpec Fp C) : UC.conj UC.R.zero = UC.R.zero := by
  have h : UC.R.add (UC.conj UC.R.zero) (UC.conj UC.R.zero) =
           UC.R.add (UC.conj UC.R.zero) UC.R.zero := by
    rw [← UC.conj_add, UC.R.zero_add, UC.R.add_zero]
  exact UC.R.add_left_cancel h

theorem unitaryChar_conj_neg {p : Nat} {Fp : FieldSpec (Fin p)} {C : Type}
    (UC : UnitaryCharSpec Fp C) (x : C) : UC.conj (UC.R.neg x) = UC.R.neg (UC.conj x) := by
  have h : UC.R.add (UC.conj x) (UC.conj (UC.R.neg x)) =
           UC.R.add (UC.conj x) (UC.R.neg (UC.conj x)) := by
    rw [← UC.conj_add, UC.R.add_right_neg, unitaryChar_conj_zero UC, UC.R.add_right_neg]
  exact UC.R.add_left_cancel h

def signBit {C : Type} (R : CommRingSpec C) (b : Fin 2) : C :=
  if b.val == 0 then R.one else R.neg R.one

theorem signBit_mul {C : Type} (R : CommRingSpec C) (b1 b2 : Fin 2) :
    R.mul (signBit R b1) (signBit R b2) =
    signBit R ⟨(b1.val + b2.val) % 2, Nat.mod_lt _ (by omega)⟩ := by
  have hb1 : b1.val = 0 ∨ b1.val = 1 := by omega
  have hb2 : b2.val = 0 ∨ b2.val = 1 := by omega
  rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
  · dsimp only [signBit]; rw [h1, h2]; simp [R.one_mul]
  · dsimp only [signBit]; rw [h1, h2]; simp [R.one_mul]
  · dsimp only [signBit]; rw [h1, h2]; simp [R.mul_one]
  · dsimp only [signBit]; rw [h1, h2]; simp [R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul]

theorem signBit_sq {C : Type} (R : CommRingSpec C) (b : Fin 2) :
    R.mul (signBit R b) (signBit R b) = R.one := by
  rw [signBit_mul]
  have hb : (b.val + b.val) % 2 = 0 := by omega
  dsimp only [signBit]; rw [hb]; rfl

theorem conj_signBit {p : Nat} {Fp : FieldSpec (Fin p)} {C : Type}
    (UC : UnitaryCharSpec Fp C) (b : Fin 2) :
    UC.conj (signBit UC.R b) = signBit UC.R b := by
  have hb : b.val = 0 ∨ b.val = 1 := by omega
  rcases hb with h | h
  · dsimp only [signBit]; rw [h]; exact UC.conj_one
  · dsimp only [signBit]; rw [h]; simp [unitaryChar_conj_neg, UC.conj_one]

theorem χ_inv_cancel {p : Nat} {Fp : FieldSpec (Fin p)} {C : Type}
    (UC : UnitaryCharSpec Fp C) (a : Fin p) :
    UC.R.mul (UC.χ a) (UC.χ (Fp.neg a)) = UC.R.one := by
  rw [← UC.χ_add, Fp.add_comm, Fp.add_left_neg, UC.χ_zero]

theorem χ_sub {p : Nat} {Fp : FieldSpec (Fin p)} {C : Type}
    (UC : UnitaryCharSpec Fp C) (a b : Fin p) :
    UC.R.mul (UC.χ a) (UC.conj (UC.χ b)) = UC.χ (Fp.sub a b) := by
  rw [UC.conj_χ, ← UC.χ_add]; rfl

theorem sum_fp_char_zero {p : Nat} {Fp : FieldSpec (Fin p)} {C : Type}
    (UC : UnitaryCharSpec Fp C) :
    UC.R.finSum p (fun r => UC.χ r) = UC.R.zero := by
  let S := UC.R.finSum p (fun r => UC.χ r)
  have hshift : UC.R.mul (UC.χ Fp.one) S = S := by
    rw [UC.R.finSum_mul_left]
    have hfun : (fun r : Fin p => UC.R.mul (UC.χ Fp.one) (UC.χ r)) =
                (fun r : Fin p => UC.χ (Fp.add r Fp.one)) := by
      funext r; rw [← UC.χ_add, Fp.add_comm]
    rw [hfun]
    exact finSum_bij UC.R (fun r => Fp.add r Fp.one) (fun r => Fp.add r (Fp.neg Fp.one))
      (fun r => by dsimp only; rw [Fp.add_assoc, Fp.add_comm Fp.one (Fp.neg Fp.one), Fp.add_left_neg, Fp.add_comm r Fp.zero, Fp.zero_add])
      (fun r => by dsimp only; rw [Fp.add_assoc, Fp.add_left_neg, Fp.add_comm r Fp.zero, Fp.zero_add])
      UC.χ
  have h0 : UC.R.mul (UC.R.sub UC.R.one (UC.χ Fp.one)) S = UC.R.zero := by
    dsimp only [CommRingSpec.sub]
    rw [UC.R.right_distrib, UC.R.one_mul, UC.R.neg_mul, hshift, UC.R.add_right_neg]
  exact UC.χ_cancel_one S h0

theorem orthogonal_trace_sum_zero {p q : Nat} (MF : MixedFieldSpec p q) {C : Type}
    (UC : UnitaryCharSpec MF.Fp C) (v : Fin q) (hv : v ≠ MF.Fq.zero) :
    UC.R.finSum q (fun y => UC.χ (MF.tr (MF.Fq.mul y v))) = UC.R.zero := by
  obtain ⟨w, hw⟩ := MF.tr_surj
  let u0 := MF.Fq.mul w (MF.Fq.inv v)
  let S := UC.R.finSum q (fun y => UC.χ (MF.tr (MF.Fq.mul y v)))
  have hu0 : MF.tr (MF.Fq.mul u0 v) = MF.Fp.one := by
    dsimp only [u0]
    rw [MF.Fq.mul_assoc, MF.Fq.mul_comm (MF.Fq.inv v) v, MF.Fq.mul_inv_cancel v hv,
        MF.Fq.mul_comm w MF.Fq.one, MF.Fq.one_mul, hw]
  have hshift : UC.R.mul (UC.χ MF.Fp.one) S = S := by
    rw [UC.R.finSum_mul_left]
    have hfun : (fun y : Fin q => UC.R.mul (UC.χ MF.Fp.one) (UC.χ (MF.tr (MF.Fq.mul y v)))) =
                (fun y : Fin q => UC.χ (MF.tr (MF.Fq.mul (MF.Fq.add y u0) v))) := by
      funext y
      rw [MF.Fq.right_distrib, MF.tr_add, hu0, MF.Fp.add_comm, UC.χ_add]
    rw [hfun]
    exact finSum_bij UC.R (fun y => MF.Fq.add y u0) (fun y => MF.Fq.add y (MF.Fq.neg u0))
      (fun y => by dsimp only; rw [MF.Fq.add_assoc, MF.Fq.add_comm u0 (MF.Fq.neg u0), MF.Fq.add_left_neg, MF.Fq.add_comm y MF.Fq.zero, MF.Fq.zero_add])
      (fun y => by dsimp only; rw [MF.Fq.add_assoc, MF.Fq.add_left_neg, MF.Fq.add_comm y MF.Fq.zero, MF.Fq.zero_add])
      (fun y => UC.χ (MF.tr (MF.Fq.mul y v)))
  have h0 : UC.R.mul (UC.R.sub UC.R.one (UC.χ MF.Fp.one)) S = UC.R.zero := by
    dsimp only [CommRingSpec.sub]
    rw [UC.R.right_distrib, UC.R.one_mul, UC.R.neg_mul, hshift, UC.R.add_right_neg]
  exact UC.χ_cancel_one S h0

theorem orthogonal_trace_sum_zero_fn {p q : Nat} (MF : MixedFieldSpec p q) {C : Type}
    (UC : UnitaryCharSpec MF.Fp C) :
    UC.R.finSum q (fun _ : Fin q => UC.χ (MF.tr MF.Fq.zero)) =
    UC.R.finSum q (fun _ : Fin q => UC.R.one) := by
  apply UC.R.finSum_ext; intro _; rw [MF.tr_zero, UC.χ_zero]

/-! ### Unnormalized Mixed-Phase Amplitude & Reduced Density Entry -/

structure MixedPhaseData (p q N : Nat) (MF : MixedFieldSpec p q) where
  G : Mat (Fin 2) N N
  H : Mat (Fin q) N N
  Cmat : Mat (Fin q) N N
  B : Mat (Fin q) N N
  G3 : Option (Fin N × Fin N × Fin N)
  hG_sym : ∀ i j, G i j = G j i
  hH_sym : ∀ i j, H i j = H j i
  hC_sym : ∀ i j, Cmat i j = Cmat j i

def fin2Ring : CommRingSpec (Fin 2) where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := fun a b => ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by omega)⟩
  neg := fun a => a
  mul := fun a b => ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by omega)⟩
  add_assoc := fun a b c => by apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := fun a b => by apply Fin.ext; dsimp only; rw [Nat.add_comm]
  zero_add := fun a => by apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_left_neg := fun a => by apply Fin.ext; dsimp only; omega
  mul_assoc := fun a b c => by apply Fin.ext; dsimp only; rw [nat_mul_mod_left, nat_mul_mod_right, Nat.mul_assoc]
  mul_comm := fun a b => by apply Fin.ext; dsimp only; rw [Nat.mul_comm]
  one_mul := fun a => by apply Fin.ext; dsimp only; rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  left_distrib := fun a b c => by
    apply Fin.ext; dsimp only; rw [nat_mul_mod_right, Nat.mul_add, Nat.add_mod_mod, Nat.mod_add_mod]

def emb2 {p q : Nat} (MF : MixedFieldSpec p q) (b : Fin 2) : Fin q :=
  if b.val == 0 then MF.Fq.zero else MF.Fq.one

def mixedPhaseAmp {p q N : Nat} {MF : MixedFieldSpec p q} (D : MixedPhaseData p q N MF)
    {C : Type} (UC : UnitaryCharSpec MF.Fp C) (x : Vec (Fin 2) N) (y : Vec (Fin q) N) : C :=
  let gQuad := upperTriQuad fin2Ring N D.G x
  let gCubic : Fin 2 := match D.G3 with
    | none => ⟨0, by omega⟩
    | some (a, b, c) => fin2Ring.mul (x a) (fin2Ring.mul (x b) (x c))
  let gExp := fin2Ring.add gQuad gCubic
  let xq : Vec (Fin q) N := fun i => emb2 MF (x i)
  let hQuad := upperTriQuad MF.Fq.toCommRingSpec N D.H xq
  let cQuad := upperTriQuad MF.Fq.toCommRingSpec N D.Cmat y
  let bTerm := MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
    MF.Fq.mul (D.B i j) (MF.Fq.mul (xq i) (y j))))
  let fqExp := MF.Fq.add hQuad (MF.Fq.add cQuad bTerm)
  UC.R.mul (signBit UC.R gExp) (UC.χ (MF.tr fqExp))

def mixedPhaseGram {p q N k m : Nat} {MF : MixedFieldSpec p q} (D : MixedPhaseData p q N MF)
    (s : SplitEmb N k m) {C : Type} (UC : UnitaryCharSpec MF.Fp C)
    (xA x'A : Vec (Fin 2) k) (yA y'A : Vec (Fin q) k) : C :=
  vecSum UC.R 2 m (fun xT =>
    vecSum UC.R q m (fun yT =>
      UC.R.mul (mixedPhaseAmp D UC (s.joinVec xA xT) (s.joinVec yA yT))
               (UC.conj (mixedPhaseAmp D UC (s.joinVec x'A xT) (s.joinVec y'A yT)))))

theorem mixedPhaseAmp_pair {p q N : Nat} {MF : MixedFieldSpec p q} (D : MixedPhaseData p q N MF)
    {C : Type} (UC : UnitaryCharSpec MF.Fp C) (x x' : Vec (Fin 2) N) (y y' : Vec (Fin q) N) :
    UC.R.mul (mixedPhaseAmp D UC x y) (UC.conj (mixedPhaseAmp D UC x' y')) =
    UC.R.mul
      (signBit UC.R (fin2Ring.add
        (fin2Ring.add (upperTriQuad fin2Ring N D.G x) (upperTriQuad fin2Ring N D.G x'))
        (match D.G3 with
          | none => ⟨0, by omega⟩
          | some (a, b, c) => fin2Ring.add (fin2Ring.mul (x a) (fin2Ring.mul (x b) (x c)))
                                           (fin2Ring.mul (x' a) (fin2Ring.mul (x' b) (x' c))))))
      (UC.χ (MF.tr (MF.Fq.add
        (MF.Fq.sub (upperTriQuad MF.Fq.toCommRingSpec N D.H (fun i => emb2 MF (x i)))
                   (upperTriQuad MF.Fq.toCommRingSpec N D.H (fun i => emb2 MF (x' i))))
        (MF.Fq.add
          (MF.Fq.sub (upperTriQuad MF.Fq.toCommRingSpec N D.Cmat y)
                     (upperTriQuad MF.Fq.toCommRingSpec N D.Cmat y'))
          (MF.Fq.sub
            (MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
              MF.Fq.mul (D.B i j) (MF.Fq.mul (emb2 MF (x i)) (y j)))))
            (MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
              MF.Fq.mul (D.B i j) (MF.Fq.mul (emb2 MF (x' i)) (y' j)))))))))) := by
  dsimp only [mixedPhaseAmp]
  rw [UC.conj_mul, conj_signBit, UC.R.mul_assoc, ← UC.R.mul_assoc (UC.χ _) (signBit _ _) _,
      UC.R.mul_comm (UC.χ _) (signBit _ _), UC.R.mul_assoc (signBit _ _) (UC.χ _) _,
      ← UC.R.mul_assoc (signBit _ _) (signBit _ _) _, signBit_mul, χ_sub]
  dsimp only [CommRingSpec.sub]
  rw [← MF.tr_neg, ← MF.tr_add]
  congr 1
  · congr 1
    apply Fin.ext; dsimp only [fin2Ring]
    cases D.G3 with
    | none => simp [Nat.mod_eq_of_lt]
    | some _ => simp only [Nat.add_mod_mod, Nat.mod_add_mod]; omega
  · congr 2
    dsimp only [CommRingSpec.sub]
    rw [MF.Fq.neg_add, MF.Fq.neg_add]
    let a1 := upperTriQuad MF.Fq.toCommRingSpec N D.H (fun i => emb2 MF (x i))
    let a2 := upperTriQuad MF.Fq.toCommRingSpec N D.Cmat y
    let a3 := MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j => MF.Fq.mul (D.B i j) (MF.Fq.mul (emb2 MF (x i)) (y j))))
    let b1 := upperTriQuad MF.Fq.toCommRingSpec N D.H (fun i => emb2 MF (x' i))
    let b2 := upperTriQuad MF.Fq.toCommRingSpec N D.Cmat y'
    let b3 := MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j => MF.Fq.mul (D.B i j) (MF.Fq.mul (emb2 MF (x' i)) (y' j))))
    change MF.Fq.add (MF.Fq.add a1 (MF.Fq.add a2 a3))
                     (MF.Fq.add (MF.Fq.neg b1) (MF.Fq.add (MF.Fq.neg b2) (MF.Fq.neg b3))) =
           MF.Fq.add (MF.Fq.add a1 (MF.Fq.neg b1))
                     (MF.Fq.add (MF.Fq.add a2 (MF.Fq.neg b2)) (MF.Fq.add a3 (MF.Fq.neg b3)))
    rw [MF.Fq.add_assoc a1 (MF.Fq.add a2 a3) _,
        ← MF.Fq.add_assoc (MF.Fq.add a2 a3) (MF.Fq.neg b1) _,
        MF.Fq.add_comm (MF.Fq.add a2 a3) (MF.Fq.neg b1),
        MF.Fq.add_assoc (MF.Fq.neg b1) (MF.Fq.add a2 a3) _,
        ← MF.Fq.add_assoc a1 (MF.Fq.neg b1) _]
    congr 1
    rw [MF.Fq.add_assoc a2 a3 _,
        ← MF.Fq.add_assoc a3 (MF.Fq.neg b2) (MF.Fq.neg b3),
        MF.Fq.add_comm a3 (MF.Fq.neg b2),
        MF.Fq.add_assoc (MF.Fq.neg b2) a3 (MF.Fq.neg b3),
        ← MF.Fq.add_assoc a2 (MF.Fq.neg b2) _]

/-- Diagonal orthogonality: every `(xA, yA) = (x'A, y'A)` inner product equals `(2q)^m • 1`. -/
theorem mixedPhaseGram_diag {p q N k m : Nat} {MF : MixedFieldSpec p q} (D : MixedPhaseData p q N MF)
    (s : SplitEmb N k m) {C : Type} (UC : UnitaryCharSpec MF.Fp C)
    (xA : Vec (Fin 2) k) (yA : Vec (Fin q) k) :
    mixedPhaseGram D s UC xA xA yA yA =
    UC.R.mul (finProd UC.R m (fun _ => UC.R.finSum 2 (fun _ => UC.R.one)))
             (finProd UC.R m (fun _ => UC.R.finSum q (fun _ => UC.R.one))) := by
  dsimp only [mixedPhaseGram]
  have h1 : ∀ (xT : Vec (Fin 2) m) (yT : Vec (Fin q) m),
      UC.R.mul (mixedPhaseAmp D UC (s.joinVec xA xT) (s.joinVec yA yT))
               (UC.conj (mixedPhaseAmp D UC (s.joinVec xA xT) (s.joinVec yA yT))) = UC.R.one := by
    intro xT yT
    dsimp only [mixedPhaseAmp]
    rw [UC.conj_mul, conj_signBit, UC.R.mul_assoc, ← UC.R.mul_assoc (UC.χ _) (signBit _ _) _,
        UC.R.mul_comm (UC.χ _) (signBit _ _), UC.R.mul_assoc (signBit _ _) (UC.χ _) _,
        ← UC.R.mul_assoc (signBit _ _) (signBit _ _) _, signBit_sq, UC.R.one_mul,
        UC.conj_χ, χ_inv_cancel]
  have h2 : ∀ xT : Vec (Fin 2) m,
      vecSum UC.R q m (fun yT =>
        UC.R.mul (mixedPhaseAmp D UC (s.joinVec xA xT) (s.joinVec yA yT))
                 (UC.conj (mixedPhaseAmp D UC (s.joinVec xA xT) (s.joinVec yA yT)))) =
      finProd UC.R m (fun _ => UC.R.finSum q (fun _ => UC.R.one)) := by
    intro xT
    rw [vecSum_ext UC.R q m (fun yT => h1 xT yT), vecSum_const_one]
  rw [vecSum_ext UC.R 2 m h2]
  let Pq := finProd UC.R m (fun _ => UC.R.finSum q (fun _ => UC.R.one))
  rw [vecSum_ext UC.R 2 m (fun _ => (UC.R.one_mul Pq).symm), vecSum_mul_right, vecSum_const_one]

/-- Cut `B_AT^T * β`, `C_TA * α`, `G_TA * |β|`, `H_TA * β`, `B_TA * α`. -/
def cutVecB_AT_T {q N k m : Nat} (Fq : FieldSpec (Fin q)) (B : Mat (Fin q) N N)
    (s : SplitEmb N k m) (β : Vec (Fin q) k) : Vec (Fin q) m :=
  fun t => Fq.finSum k (fun a => Fq.mul (B (s.toA a) (s.toT t)) (β a))

def cutMatC_TA {q N k m : Nat} (Cmat : Mat (Fin q) N N)
    (s : SplitEmb N k m) : Mat (Fin q) m k :=
  fun t a => Cmat (s.toT t) (s.toA a)

def cutMatB_TA {q N k m : Nat} (B : Mat (Fin q) N N)
    (s : SplitEmb N k m) : Mat (Fin q) m k :=
  fun t a => B (s.toT t) (s.toA a)

def cutMatH_TA {q N k m : Nat} (H : Mat (Fin q) N N)
    (s : SplitEmb N k m) : Mat (Fin q) m k :=
  fun t a => H (s.toT t) (s.toA a)

def cutMatG_TA {N k m : Nat} (G : Mat (Fin 2) N N)
    (s : SplitEmb N k m) : Mat (Fin 2) m k :=
  fun t a => G (s.toT t) (s.toA a)

private theorem left_inv_ker_trivial {α : Type} (R : CommRingSpec α) {m n : Nat}
    {L : Mat α n m} {A : Mat α m n}
    (hL : matMul R L A = matId R n) (v : Vec α n)
    (hv : ∀ t : Fin m, R.finSum n (fun a => R.mul (A t a) (v a)) = R.zero) :
    ∀ a : Fin n, v a = R.zero := by
  intro a
  have hrow : R.finSum m (fun t => R.mul (L a t) (R.finSum n (fun b => R.mul (A t b) (v b)))) = R.zero := by
    rw [R.finSum_ext (fun t => by rw [hv t, R.mul_zero]), R.finSum_zero_fn]
  have hswap : R.finSum m (fun t => R.mul (L a t) (R.finSum n (fun b => R.mul (A t b) (v b)))) =
               R.finSum n (fun b => R.mul (matMul R L A a b) (v b)) := by
    rw [R.finSum_ext (fun t => R.finSum_mul_left _ _ _), R.finSum_swap]
    apply R.finSum_ext; intro b
    dsimp only [matMul]; rw [R.finSum_mul_right]
    apply R.finSum_ext; intro t; exact (R.mul_assoc _ _ _).symm
  rw [hswap, hL] at hrow
  have hpick : R.finSum n (fun b => R.mul (matId R n a b) (v b)) = v a := by
    apply R.finSum_single a
    · simp only [matId, ↓reduceIte]; exact R.one_mul (v a)
    · intro b hne
      have hval : a.val ≠ b.val := fun h => hne (Fin.ext h.symm)
      simp only [matId, hval, ↓reduceIte]
      exact R.zero_mul (v b)
  rw [← hpick]; exact hrow

private theorem cancelTT {α : Type} (R : CommRingSpec α) (X1 Y1 Z1 X2 Y2 Z2 TT : α) :
    R.add (R.add (R.add X1 Y1) (R.add Z1 TT))
          (R.neg (R.add (R.add X2 Y2) (R.add Z2 TT))) =
    R.add (R.add X1 (R.neg X2))
          (R.add (R.add Y1 (R.neg Y2)) (R.add Z1 (R.neg Z2))) := by
  rw [R.neg_add, R.neg_add, R.neg_add]
  rw [← R.add_assoc (R.add X1 Y1) Z1 TT,
      R.add_assoc (R.add (R.add X1 Y1) Z1) TT _,
      ← R.add_assoc TT _ (R.add (R.neg Z2) (R.neg TT)),
      R.add_comm TT (R.add (R.neg X2) (R.neg Y2)),
      R.add_assoc (R.add (R.neg X2) (R.neg Y2)) TT _,
      ← R.add_assoc TT (R.neg Z2) (R.neg TT),
      R.add_comm TT (R.neg Z2), R.add_assoc (R.neg Z2) TT (R.neg TT),
      R.add_right_neg, R.add_zero]
  rw [R.add_assoc X1 Y1 Z1, R.add_assoc (R.neg X2) (R.neg Y2) (R.neg Z2),
      R.add_assoc X1 (R.add Y1 Z1) _,
      ← R.add_assoc (R.add Y1 Z1) _ _,
      R.add_comm (R.add Y1 Z1) (R.neg X2),
      R.add_assoc (R.neg X2) (R.add Y1 Z1) _,
      ← R.add_assoc X1 (R.neg X2) _]
  congr 1
  rw [R.add_assoc Y1 Z1 _,
      ← R.add_assoc Z1 (R.neg Y2) (R.neg Z2),
      R.add_comm Z1 (R.neg Y2),
      R.add_assoc (R.neg Y2) Z1 (R.neg Z2),
      ← R.add_assoc Y1 (R.neg Y2) _]

private theorem mul_sub_comm_AT {α : Type} (R : CommRingSpec α) (b y x x' : α) :
    R.add (R.mul b (R.mul x y)) (R.neg (R.mul b (R.mul x' y))) =
    R.mul y (R.mul b (R.sub x x')) := by
  dsimp only [CommRingSpec.sub]
  rw [R.left_distrib b x (R.neg x'), R.mul_neg b x', R.left_distrib y _ _, R.mul_neg y _]
  rw [R.mul_comm x y, ← R.mul_assoc b y x, R.mul_comm b y, R.mul_assoc y b x]
  rw [R.mul_comm x' y, ← R.mul_assoc b y x', R.mul_comm b y, R.mul_assoc y b x']

private theorem mul_sub_comm_TA {α : Type} (R : CommRingSpec α) (b x y y' : α) :
    R.add (R.mul b (R.mul x y)) (R.neg (R.mul b (R.mul x y'))) =
    R.mul x (R.mul b (R.sub y y')) := by
  dsimp only [CommRingSpec.sub]
  rw [R.left_distrib b y (R.neg y'), R.mul_neg b y', R.left_distrib x _ _, R.mul_neg x _]
  rw [← R.mul_assoc b x y, R.mul_comm b x, R.mul_assoc x b y]
  rw [← R.mul_assoc b x y', R.mul_comm b x, R.mul_assoc x b y']

private theorem rearrange7 {α : Type} (R : CommRingSpec α)
    (H_AA H_TA C_AA C_TA B_AA B_AT B_TA : α) :
    R.add (R.add H_AA H_TA) (R.add (R.add C_AA C_TA) (R.add B_AA (R.add B_AT B_TA))) =
    R.add (R.add H_AA (R.add C_AA B_AA)) (R.add (R.add H_TA B_TA) (R.add C_TA B_AT)) := by
  rw [R.add_assoc C_AA C_TA _, ← R.add_assoc C_TA B_AA _,
      R.add_comm C_TA B_AA, R.add_assoc B_AA C_TA _,
      ← R.add_assoc C_AA B_AA _, R.add_assoc H_AA H_TA _,
      ← R.add_assoc H_TA (R.add C_AA B_AA) _,
      R.add_comm H_TA (R.add C_AA B_AA),
      R.add_assoc (R.add C_AA B_AA) H_TA _,
      ← R.add_assoc H_AA (R.add C_AA B_AA) _]
  congr 1
  rw [← R.add_assoc C_TA B_AT B_TA, R.add_comm (R.add C_TA B_AT) B_TA,
      ← R.add_assoc H_TA B_TA (R.add C_TA B_AT)]

/-- Pandya's Two-Step Character Cancellation Theorem (`G3 = none`).
    For fixed cut `(A, T)` and distinct `(xA, yA) ≠ (x'A, y'A)`:
    let `β = emb2(xA) - emb2(x'A)`, `α = yA - y'A`.
    1. If `C_TA * α + B_AT^T * β ≠ 0`, then Step 1 (`y_T` sum) is identically `0`.
    2. If `C_TA * α + B_AT^T * β = 0` and `(C_TA)` is left-invertible (`R_plus * C_TA = I_k`):
       - If `xA = x'A`, then `β = 0`, hence `α = 0`, contradicting `(xA, yA) ≠ (x'A, y'A)`.
       - If `xA ≠ x'A` and `∃ t0 : Fin m` with `(G_TA |β|)_{t0} = 1` and
         `Tr((H_TA β + B_TA α)_{t0}) = 0`, then Step 2 (`x_T` sum) factors and vanishes (`= 0`). -/
theorem pandya_two_step_cancellation {p q N k m : Nat} {MF : MixedFieldSpec p q}
    (D : MixedPhaseData p q N MF) (hG3 : D.G3 = none)
    (s : SplitEmb N k m) (R_plus : Mat (Fin q) k m)
    (hLeftInv : matMul MF.Fq.toCommRingSpec R_plus (cutMatC_TA D.Cmat s) = matId MF.Fq.toCommRingSpec k)
    {C : Type} (UC : UnitaryCharSpec MF.Fp C)
    (xA x'A : Vec (Fin 2) k) (yA y'A : Vec (Fin q) k)
    (hne : xA ≠ x'A ∨ yA ≠ y'A)
    (hStep2Witness :
      let β : Vec (Fin q) k := fun a => MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))
      let α : Vec (Fin q) k := fun a => MF.Fq.sub (yA a) (y'A a)
      let rhs : Vec (Fin q) m := fun t => MF.Fq.add (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatC_TA D.Cmat s t a) (α a)))
                                                    (cutVecB_AT_T MF.Fq D.B s β t)
      (∀ t : Fin m, rhs t = MF.Fq.zero) →
      xA ≠ x'A →
      ∃ t0 : Fin m,
        (fin2Ring.finSum k (fun a => fin2Ring.mul (cutMatG_TA D.G s t0 a) (fin2Ring.add (xA a) (x'A a)))).val = 1 ∧
        MF.tr (MF.Fq.add
          (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatH_TA D.H s t0 a) (β a)))
          (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatB_TA D.B s t0 a) (α a)))) = MF.Fp.zero) :
    mixedPhaseGram D s UC xA x'A yA y'A = UC.R.zero := by
  let β : Vec (Fin q) k := fun a => MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))
  let α : Vec (Fin q) k := fun a => MF.Fq.sub (yA a) (y'A a)
  let r : Vec (Fin q) m := fun t =>
    MF.Fq.add (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatC_TA D.Cmat s t a) (α a)))
              (cutVecB_AT_T MF.Fq D.B s β t)
  let σ : Vec (Fin 2) m := fun t =>
    fin2Ring.finSum k (fun a => fin2Ring.mul (cutMatG_TA D.G s t a) (fin2Ring.add (xA a) (x'A a)))
  let cVec : Vec (Fin q) m := fun t =>
    MF.Fq.add (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatH_TA D.H s t a) (β a)))
              (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatB_TA D.B s t a) (α a)))
  let xqA : Vec (Fin q) k := fun a => emb2 MF (xA a)
  let xq'A : Vec (Fin q) k := fun a => emb2 MF (x'A a)
  let gA : Fin 2 := fin2Ring.add
    (fin2Ring.finSum k (fun a1 => fin2Ring.finSum k (fun a2 =>
      if (s.toA a1).val < (s.toA a2).val then fin2Ring.mul (D.G (s.toA a1) (s.toA a2)) (fin2Ring.mul (xA a1) (xA a2)) else fin2Ring.zero)))
    (fin2Ring.finSum k (fun a1 => fin2Ring.finSum k (fun a2 =>
      if (s.toA a1).val < (s.toA a2).val then fin2Ring.mul (D.G (s.toA a1) (s.toA a2)) (fin2Ring.mul (x'A a1) (x'A a2)) else fin2Ring.zero)))
  let fqA : Fin q :=
    MF.Fq.add
      (MF.Fq.sub
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.H (s.toA a1) (s.toA a2)) (MF.Fq.mul (xqA a1) (xqA a2)) else MF.Fq.zero)))
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.H (s.toA a1) (s.toA a2)) (MF.Fq.mul (xq'A a1) (xq'A a2)) else MF.Fq.zero))))
      (MF.Fq.add
        (MF.Fq.sub
          (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
            if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.Cmat (s.toA a1) (s.toA a2)) (MF.Fq.mul (yA a1) (yA a2)) else MF.Fq.zero)))
          (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
            if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.Cmat (s.toA a1) (s.toA a2)) (MF.Fq.mul (y'A a1) (y'A a2)) else MF.Fq.zero))))
        (MF.Fq.sub
          (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
            MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (xqA a1) (yA a2)))))
          (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
            MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (xq'A a1) (y'A a2)))))))
  -- Rewrite every `(xT, yT)` summand as `pref * signBit_prod(xT) * χ_prod_c(xT) * χ_prod_r(yT)`
  have hFactorTerm : ∀ (xT : Vec (Fin 2) m) (yT : Vec (Fin q) m),
      UC.R.mul (mixedPhaseAmp D UC (s.joinVec xA xT) (s.joinVec yA yT))
               (UC.conj (mixedPhaseAmp D UC (s.joinVec x'A xT) (s.joinVec y'A yT))) =
      UC.R.mul
        (UC.R.mul (UC.R.mul (signBit UC.R gA) (UC.χ (MF.tr fqA)))
                  (finProd UC.R m (fun t => if (xT t).val == 0 then UC.R.one
                    else UC.R.mul (signBit UC.R (σ t)) (UC.χ (MF.tr (cVec t))))))
        (finProd UC.R m (fun t => UC.χ (MF.tr (MF.Fq.mul (yT t) (r t))))) := by
    intro xT yT
    rw [mixedPhaseAmp_pair, hG3]
    have hxq : ∀ (xA0 : Vec (Fin 2) k) (i : Fin N),
        emb2 MF (s.joinVec xA0 xT i) = s.joinVec (fun a => emb2 MF (xA0 a)) (fun t => emb2 MF (xT t)) i := by
      intro xA0 i; dsimp only [SplitEmb.joinVec]
      cases s.classify i <;> rfl
    have hGsplit := upperTriQuad_split_diff fin2Ring s D.G D.hG_sym xA x'A xT
    have hG_add : ∀ a : Fin k, fin2Ring.sub (xA a) (x'A a) = fin2Ring.add (xA a) (x'A a) := fun _ => rfl
    have hGeq : fin2Ring.add (fin2Ring.add (upperTriQuad fin2Ring N D.G (s.joinVec xA xT))
                                           (upperTriQuad fin2Ring N D.G (s.joinVec x'A xT)))
                             ⟨0, by omega⟩ =
                fin2Ring.add gA (fin2Ring.finSum m (fun t => fin2Ring.mul (xT t) (σ t))) := by
      have hz0 : ∀ u : Fin 2, fin2Ring.add u ⟨0, by omega⟩ = u := fun u => fin2Ring.add_zero u
      rw [hz0]
      change fin2Ring.sub (upperTriQuad fin2Ring N D.G (s.joinVec xA xT))
                          (upperTriQuad fin2Ring N D.G (s.joinVec x'A xT)) = _
      rw [hGsplit]; rfl
    have hHsplit := upperTriQuad_split_diff MF.Fq.toCommRingSpec s D.H D.hH_sym xqA xq'A (fun t => emb2 MF (xT t))
    have hCsplit := upperTriQuad_split_diff MF.Fq.toCommRingSpec s D.Cmat D.hC_sym yA y'A yT
    have hBsplit : ∀ (zA0 : Vec (Fin 2) k) (wA0 : Vec (Fin q) k),
        MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
          MF.Fq.mul (D.B i j) (MF.Fq.mul (emb2 MF (s.joinVec zA0 xT i))
                                         (s.joinVec wA0 yT j)))) =
        MF.Fq.add
          (MF.Fq.add
            (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
              MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (emb2 MF (zA0 a1)) (wA0 a2)))))
            (MF.Fq.finSum k (fun a => MF.Fq.finSum m (fun t =>
              MF.Fq.mul (D.B (s.toA a) (s.toT t)) (MF.Fq.mul (emb2 MF (zA0 a)) (yT t))))))
          (MF.Fq.add
            (MF.Fq.finSum m (fun t => MF.Fq.finSum k (fun a =>
              MF.Fq.mul (D.B (s.toT t) (s.toA a)) (MF.Fq.mul (emb2 MF (xT t)) (wA0 a)))))
            (MF.Fq.finSum m (fun t1 => MF.Fq.finSum m (fun t2 =>
              MF.Fq.mul (D.B (s.toT t1) (s.toT t2)) (MF.Fq.mul (emb2 MF (xT t1)) (yT t2)))))) := by
      intro zA0 wA0
      have h0 : MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
                  MF.Fq.mul (D.B i j) (MF.Fq.mul (emb2 MF (s.joinVec zA0 xT i)) (s.joinVec wA0 yT j)))) =
                MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
                  MF.Fq.mul (D.B i j) (MF.Fq.mul (s.joinVec (fun a => emb2 MF (zA0 a)) (fun t => emb2 MF (xT t)) i)
                                                 (s.joinVec wA0 yT j)))) :=
        MF.Fq.finSum_ext (fun i => MF.Fq.finSum_ext (fun j => by rw [hxq zA0 i]))
      rw [h0, finSum_split MF.Fq.toCommRingSpec s]
      have hA : (fun a => MF.Fq.finSum N (fun j => MF.Fq.mul (D.B (s.toA a) j)
                  (MF.Fq.mul (s.joinVec (fun a1 => emb2 MF (zA0 a1)) (fun t => emb2 MF (xT t)) (s.toA a)) (s.joinVec wA0 yT j)))) =
                (fun a => MF.Fq.add
                  (MF.Fq.finSum k (fun a2 => MF.Fq.mul (D.B (s.toA a) (s.toA a2)) (MF.Fq.mul (emb2 MF (zA0 a)) (wA0 a2))))
                  (MF.Fq.finSum m (fun t => MF.Fq.mul (D.B (s.toA a) (s.toT t)) (MF.Fq.mul (emb2 MF (zA0 a)) (yT t))))) := by
        funext a; rw [finSum_split MF.Fq.toCommRingSpec s]; congr 1
        · apply MF.Fq.finSum_ext; intro a2; rw [s.joinVec_A, s.joinVec_A]
        · apply MF.Fq.finSum_ext; intro t; rw [s.joinVec_A, s.joinVec_T]
      have hT : (fun t => MF.Fq.finSum N (fun j => MF.Fq.mul (D.B (s.toT t) j)
                  (MF.Fq.mul (s.joinVec (fun a1 => emb2 MF (zA0 a1)) (fun t1 => emb2 MF (xT t1)) (s.toT t)) (s.joinVec wA0 yT j)))) =
                (fun t => MF.Fq.add
                  (MF.Fq.finSum k (fun a => MF.Fq.mul (D.B (s.toT t) (s.toA a)) (MF.Fq.mul (emb2 MF (xT t)) (wA0 a))))
                  (MF.Fq.finSum m (fun t2 => MF.Fq.mul (D.B (s.toT t) (s.toT t2)) (MF.Fq.mul (emb2 MF (xT t)) (yT t2))))) := by
        funext t; rw [finSum_split MF.Fq.toCommRingSpec s]; congr 1
        · apply MF.Fq.finSum_ext; intro a; rw [s.joinVec_T, s.joinVec_A]
        · apply MF.Fq.finSum_ext; intro t2; rw [s.joinVec_T, s.joinVec_T]
      rw [hA, hT, MF.Fq.finSum_add, MF.Fq.finSum_add]
    have hxq1 : (fun i => emb2 MF (s.joinVec xA xT i)) = s.joinVec xqA (fun t => emb2 MF (xT t)) := funext (hxq xA)
    have hxq2 : (fun i => emb2 MF (s.joinVec x'A xT i)) = s.joinVec xq'A (fun t => emb2 MF (xT t)) := funext (hxq x'A)
    have hFqEq :
        MF.Fq.add
          (MF.Fq.sub (upperTriQuad MF.Fq.toCommRingSpec N D.H (fun i => emb2 MF (s.joinVec xA xT i)))
                     (upperTriQuad MF.Fq.toCommRingSpec N D.H (fun i => emb2 MF (s.joinVec x'A xT i))))
          (MF.Fq.add
            (MF.Fq.sub (upperTriQuad MF.Fq.toCommRingSpec N D.Cmat (s.joinVec yA yT))
                       (upperTriQuad MF.Fq.toCommRingSpec N D.Cmat (s.joinVec y'A yT)))
            (MF.Fq.sub
              (MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
                MF.Fq.mul (D.B i j) (MF.Fq.mul (emb2 MF (s.joinVec xA xT i)) (s.joinVec yA yT j)))))
              (MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
                MF.Fq.mul (D.B i j) (MF.Fq.mul (emb2 MF (s.joinVec x'A xT i)) (s.joinVec y'A yT j))))))) =
        MF.Fq.add fqA (MF.Fq.add (MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t)))
                                 (MF.Fq.finSum m (fun t => MF.Fq.mul (yT t) (r t)))) := by
      rw [hxq1, hxq2, hHsplit, hCsplit, hBsplit xA yA, hBsplit x'A y'A]
      -- Simplify B_diff by cancelling TT and grouping AT (with yT) and TA (with emb2 xT)
      have hBdiff :
          MF.Fq.sub
            (MF.Fq.add
              (MF.Fq.add
                (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
                  MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (emb2 MF (xA a1)) (yA a2)))))
                (MF.Fq.finSum k (fun a => MF.Fq.finSum m (fun t =>
                  MF.Fq.mul (D.B (s.toA a) (s.toT t)) (MF.Fq.mul (emb2 MF (xA a)) (yT t))))))
              (MF.Fq.add
                (MF.Fq.finSum m (fun t => MF.Fq.finSum k (fun a =>
                  MF.Fq.mul (D.B (s.toT t) (s.toA a)) (MF.Fq.mul (emb2 MF (xT t)) (yA a)))))
                (MF.Fq.finSum m (fun t1 => MF.Fq.finSum m (fun t2 =>
                  MF.Fq.mul (D.B (s.toT t1) (s.toT t2)) (MF.Fq.mul (emb2 MF (xT t1)) (yT t2)))))))
            (MF.Fq.add
              (MF.Fq.add
                (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
                  MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (emb2 MF (x'A a1)) (y'A a2)))))
                (MF.Fq.finSum k (fun a => MF.Fq.finSum m (fun t =>
                  MF.Fq.mul (D.B (s.toA a) (s.toT t)) (MF.Fq.mul (emb2 MF (x'A a)) (yT t))))))
              (MF.Fq.add
                (MF.Fq.finSum m (fun t => MF.Fq.finSum k (fun a =>
                  MF.Fq.mul (D.B (s.toT t) (s.toA a)) (MF.Fq.mul (emb2 MF (xT t)) (y'A a)))))
                (MF.Fq.finSum m (fun t1 => MF.Fq.finSum m (fun t2 =>
                  MF.Fq.mul (D.B (s.toT t1) (s.toT t2)) (MF.Fq.mul (emb2 MF (xT t1)) (yT t2))))))) =
          MF.Fq.add
            (MF.Fq.sub
              (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
                MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (xqA a1) (yA a2)))))
              (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
                MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (xq'A a1) (y'A a2))))))
            (MF.Fq.add
              (MF.Fq.finSum m (fun t => MF.Fq.mul (yT t) (cutVecB_AT_T MF.Fq D.B s β t)))
              (MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t))
                (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatB_TA D.B s t a) (α a)))))) := by
        dsimp only [CommRingSpec.sub]
        rw [cancelTT MF.Fq.toCommRingSpec]
        congr 1
        congr 1
        · -- AT difference = finSum m (yT * cutVecB_AT_T)
          rw [MF.Fq.finSum_swap (m := k) (n := m), MF.Fq.finSum_swap (m := k) (n := m),
              MF.Fq.finSum_neg, ← MF.Fq.finSum_add]
          apply MF.Fq.finSum_ext; intro t
          dsimp only [cutVecB_AT_T]
          rw [MF.Fq.finSum_neg, ← MF.Fq.finSum_add, MF.Fq.finSum_mul_left]
          apply MF.Fq.finSum_ext; intro a
          dsimp only [β]
          exact mul_sub_comm_AT MF.Fq.toCommRingSpec (D.B (s.toA a) (s.toT t)) (yT t) (emb2 MF (xA a)) (emb2 MF (x'A a))
        · -- TA difference = finSum m (emb2 xT * B_TA α)
          rw [MF.Fq.finSum_neg, ← MF.Fq.finSum_add]
          apply MF.Fq.finSum_ext; intro t
          rw [MF.Fq.finSum_neg, ← MF.Fq.finSum_add, MF.Fq.finSum_mul_left]
          apply MF.Fq.finSum_ext; intro a
          dsimp only [cutMatB_TA, α]
          exact mul_sub_comm_TA MF.Fq.toCommRingSpec (D.B (s.toT t) (s.toA a)) (emb2 MF (xT t)) (yA a) (y'A a)
      rw [hBdiff]
      -- Combine (H_AA + H_TA*xT) + ((C_AA + C_TA*yT) + (B_AA + B_AT^T*yT + B_TA*xT)) = fqA + (xT*cVec + yT*r)
      let H_AA := MF.Fq.sub
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.H (s.toA a1) (s.toA a2)) (MF.Fq.mul (xqA a1) (xqA a2)) else MF.Fq.zero)))
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.H (s.toA a1) (s.toA a2)) (MF.Fq.mul (xq'A a1) (xq'A a2)) else MF.Fq.zero)))
      let H_TA := MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t))
        (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatH_TA D.H s t a) (β a))))
      let C_AA := MF.Fq.sub
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.Cmat (s.toA a1) (s.toA a2)) (MF.Fq.mul (yA a1) (yA a2)) else MF.Fq.zero)))
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.Cmat (s.toA a1) (s.toA a2)) (MF.Fq.mul (y'A a1) (y'A a2)) else MF.Fq.zero)))
      let C_TA := MF.Fq.finSum m (fun t => MF.Fq.mul (yT t)
        (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatC_TA D.Cmat s t a) (α a))))
      let B_AA := MF.Fq.sub
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (xqA a1) (yA a2)))))
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (xq'A a1) (y'A a2)))))
      let B_AT := MF.Fq.finSum m (fun t => MF.Fq.mul (yT t) (cutVecB_AT_T MF.Fq D.B s β t))
      let B_TA := MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t))
        (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatB_TA D.B s t a) (α a))))
      have hX : MF.Fq.add H_TA B_TA = MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t)) := by
        dsimp only [H_TA, B_TA, cVec]
        rw [← MF.Fq.finSum_add]
        exact MF.Fq.finSum_ext (fun t => (MF.Fq.left_distrib _ _ _).symm)
      have hY : MF.Fq.add C_TA B_AT = MF.Fq.finSum m (fun t => MF.Fq.mul (yT t) (r t)) := by
        dsimp only [C_TA, B_AT, r]
        rw [← MF.Fq.finSum_add]
        exact MF.Fq.finSum_ext (fun t => (MF.Fq.left_distrib _ _ _).symm)
      change MF.Fq.add (MF.Fq.add H_AA H_TA) (MF.Fq.add (MF.Fq.add C_AA C_TA) (MF.Fq.add B_AA (MF.Fq.add B_AT B_TA))) =
             MF.Fq.add (MF.Fq.add H_AA (MF.Fq.add C_AA B_AA)) (MF.Fq.add (MF.Fq.finSum m _) (MF.Fq.finSum m _))
      rw [← hX, ← hY]
      exact rearrange7 MF.Fq.toCommRingSpec _ _ _ _ _ _ _
    rw [hGeq, hFqEq]
    -- Convert `signBit (gA + ∑ xT*σ)` and `χ(Tr(fqA + ∑ xT*c + ∑ yT*r))` into products!
    have hSignAux : ∀ (m0 : Nat) (xT0 σ0 : Vec (Fin 2) m0),
        signBit UC.R (fin2Ring.finSum m0 (fun t => fin2Ring.mul (xT0 t) (σ0 t))) =
        finProd UC.R m0 (fun t => if (xT0 t).val == 0 then UC.R.one else signBit UC.R (σ0 t)) := by
      have hsbAdd : ∀ a b : Fin 2, signBit UC.R (fin2Ring.add a b) = UC.R.mul (signBit UC.R a) (signBit UC.R b) :=
        fun a b => (signBit_mul UC.R a b).symm
      intro m0
      induction m0 with
      | zero => intro _ _; rfl
      | succ m' ih =>
        intro xT0 σ0
        simp only [CommRingSpec.finSum, finProd]
        rw [hsbAdd, ih (fun t => xT0 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) (fun t => σ0 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)]
        congr 1
        dsimp only [fin2Ring]
        have hxt : (xT0 ⟨m', Nat.lt_succ_self m'⟩).val = 0 ∨ (xT0 ⟨m', Nat.lt_succ_self m'⟩).val = 1 := by omega
        rcases hxt with h0 | h1
        · have hb0 : ((xT0 ⟨m', Nat.lt_succ_self m'⟩).val == 0) = true := beq_iff_eq.mpr h0
          have hz : ((xT0 ⟨m', Nat.lt_succ_self m'⟩).val * (σ0 ⟨m', Nat.lt_succ_self m'⟩).val) % 2 = 0 := by
            rw [h0, Nat.zero_mul]
          have hmul : (⟨(xT0 ⟨m', Nat.lt_succ_self m'⟩).val * (σ0 ⟨m', Nat.lt_succ_self m'⟩).val % 2,
              Nat.mod_lt _ (by omega)⟩ : Fin 2) = ⟨0, by omega⟩ := Fin.ext hz
          change signBit UC.R ⟨(xT0 ⟨m', Nat.lt_succ_self m'⟩).val * (σ0 ⟨m', Nat.lt_succ_self m'⟩).val % 2,
              Nat.mod_lt _ (by omega)⟩ = _
          rw [hmul, hb0, if_pos rfl]; rfl
        · have hb1 : ((xT0 ⟨m', Nat.lt_succ_self m'⟩).val == 0) = false := beq_false_of_ne (by omega)
          have hm' : (xT0 ⟨m', Nat.lt_succ_self m'⟩).val * (σ0 ⟨m', Nat.lt_succ_self m'⟩).val % 2 =
              (σ0 ⟨m', Nat.lt_succ_self m'⟩).val := by
            rw [h1, Nat.one_mul, Nat.mod_eq_of_lt (σ0 ⟨m', _⟩).isLt]
          have hmul : (⟨(xT0 ⟨m', Nat.lt_succ_self m'⟩).val * (σ0 ⟨m', Nat.lt_succ_self m'⟩).val % 2,
              Nat.mod_lt _ (by omega)⟩ : Fin 2) = σ0 ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext hm'
          change signBit UC.R ⟨(xT0 ⟨m', Nat.lt_succ_self m'⟩).val * (σ0 ⟨m', Nat.lt_succ_self m'⟩).val % 2,
              Nat.mod_lt _ (by omega)⟩ = _
          rw [hmul, hb1, if_neg (fun h => Bool.noConfusion h)]
    have hSignSplit : signBit UC.R (fin2Ring.add gA (fin2Ring.finSum m (fun t => fin2Ring.mul (xT t) (σ t)))) =
                      UC.R.mul (signBit UC.R gA)
                               (finProd UC.R m (fun t => if (xT t).val == 0 then UC.R.one else signBit UC.R (σ t))) := by
      have hsbAdd : signBit UC.R (fin2Ring.add gA (fin2Ring.finSum m (fun t => fin2Ring.mul (xT t) (σ t)))) =
                    UC.R.mul (signBit UC.R gA) (signBit UC.R (fin2Ring.finSum m (fun t => fin2Ring.mul (xT t) (σ t)))) :=
        (signBit_mul UC.R gA _).symm
      rw [hsbAdd]; congr 1; exact hSignAux m xT σ
    have hChiSum : ∀ {n : Nat} (g : Fin n → Fin q),
        UC.χ (MF.tr (MF.Fq.finSum n g)) = finProd UC.R n (fun j => UC.χ (MF.tr (g j))) := by
      intro n g
      induction n with
      | zero => simp only [CommRingSpec.finSum, finProd]; rw [MF.tr_zero, UC.χ_zero]
      | succ n' ih =>
        simp only [CommRingSpec.finSum, finProd]
        rw [MF.tr_add, UC.χ_add, ih]
    rw [hSignSplit, MF.tr_add fqA _, UC.χ_add,
        MF.tr_add (MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t))) _,
        UC.χ_add,
        hChiSum (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t)),
        hChiSum (fun t => MF.Fq.mul (yT t) (r t))]
    -- Merge the two `finProd m` over `xT`!
    have hMergeX :
        UC.R.mul
          (finProd UC.R m (fun t => if (xT t).val == 0 then UC.R.one else signBit UC.R (σ t)))
          (finProd UC.R m (fun t => UC.χ (MF.tr (MF.Fq.mul (emb2 MF (xT t)) (cVec t))))) =
        finProd UC.R m (fun t => if (xT t).val == 0 then UC.R.one
          else UC.R.mul (signBit UC.R (σ t)) (UC.χ (MF.tr (cVec t)))) := by
      rw [← finProd_mul_split]
      apply finProd_ext; intro t
      have hxt : (xT t).val = 0 ∨ (xT t).val = 1 := by omega
      rcases hxt with h0 | h1
      · have h0b : ((xT t).val == 0) = true := beq_iff_eq.mpr h0
        have he0 : emb2 MF (xT t) = MF.Fq.zero := if_pos h0b
        simp only [h0b, ↓reduceIte, he0, MF.Fq.zero_mul, MF.tr_zero, UC.χ_zero, UC.R.one_mul]
      · have h1b : ((xT t).val == 0) = false := beq_false_of_ne (by omega)
        have he1 : emb2 MF (xT t) = MF.Fq.one := by
          dsimp only [emb2]; rw [h1b]; simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [h1b, Bool.false_eq_true, ↓reduceIte, he1, MF.Fq.one_mul]
    rw [← UC.R.mul_assoc (UC.R.mul (signBit UC.R gA) _) (UC.χ (MF.tr fqA)) _,
        UC.R.mul_assoc (signBit UC.R gA) _ (UC.χ (MF.tr fqA)),
        UC.R.mul_comm _ (UC.χ (MF.tr fqA)),
        ← UC.R.mul_assoc (signBit UC.R gA) (UC.χ (MF.tr fqA)) _,
        ← UC.R.mul_assoc _ (finProd UC.R m (fun t => UC.χ (MF.tr (MF.Fq.mul (emb2 MF (xT t)) (cVec t))))) _,
        UC.R.mul_assoc (UC.R.mul (signBit UC.R gA) (UC.χ (MF.tr fqA))) _ _,
        hMergeX]
  -- Now factor `vecSum 2` and `vecSum q` using `vecSum_finProd`!
  dsimp only [mixedPhaseGram]
  rw [vecSum_ext UC.R 2 m (fun xT =>
        (vecSum_ext UC.R q m (hFactorTerm xT)).trans
        (vecSum_mul_left UC.R q m _ _)),
      vecSum_mul_right UC.R 2 m _ _,
      vecSum_mul_left UC.R 2 m (UC.R.mul (signBit UC.R gA) (UC.χ (MF.tr fqA))) _,
      vecSum_finProd UC.R 2 m (fun t u => if u.val == 0 then UC.R.one else UC.R.mul (signBit UC.R (σ t)) (UC.χ (MF.tr (cVec t)))),
      vecSum_finProd UC.R q m (fun t u => UC.χ (MF.tr (MF.Fq.mul u (r t))))]
  by_cases hrZero : ∀ t : Fin m, r t = MF.Fq.zero
  · have hxa_ne : xA ≠ x'A := by
      intro hx; subst hx
      have hβ0 : ∀ a : Fin k, β a = MF.Fq.zero := fun a => by
        dsimp only [β, CommRingSpec.sub]; rw [MF.Fq.add_comm _ (MF.Fq.neg _), MF.Fq.add_left_neg]
      have hrhs0 : ∀ t : Fin m, MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatC_TA D.Cmat s t a) (α a)) = MF.Fq.zero := by
        intro t
        have := hrZero t
        dsimp only [r, cutVecB_AT_T] at this
        have hb0 : MF.Fq.finSum k (fun a => MF.Fq.mul (D.B (s.toA a) (s.toT t)) (β a)) = MF.Fq.zero := by
          rw [MF.Fq.finSum_ext (fun a => by rw [hβ0 a, MF.Fq.mul_zero]), MF.Fq.finSum_zero_fn]
        rw [hb0, MF.Fq.add_zero] at this
        exact this
      have hα0 := left_inv_ker_trivial MF.Fq.toCommRingSpec hLeftInv α hrhs0
      have hy_eq : yA = y'A := by
        funext a
        have ha : MF.Fq.add (yA a) (MF.Fq.neg (y'A a)) = MF.Fq.zero := hα0 a
        have h1 := congrArg (fun z => MF.Fq.add z (y'A a)) ha
        dsimp only at h1
        rw [MF.Fq.add_assoc, MF.Fq.add_left_neg, MF.Fq.add_comm (yA a) MF.Fq.zero, MF.Fq.zero_add, MF.Fq.zero_add] at h1
        exact h1
      exact hne.elim (fun h => h rfl) (fun h => h hy_eq)
    obtain ⟨t0, hσ0, htr0⟩ := hStep2Witness hrZero hxa_ne
    have hFactor0 :
        finProd UC.R m (fun t => UC.R.finSum 2 (fun u =>
          if u.val == 0 then UC.R.one else UC.R.mul (signBit UC.R (σ t)) (UC.χ (MF.tr (cVec t))))) = UC.R.zero := by
      apply finProd_zero_of_mem UC.R _ t0
      dsimp only [CommRingSpec.finSum]
      rw [UC.R.zero_add]
      have hσ_val : (σ t0).val = 1 := hσ0
      have hs0 : signBit UC.R (σ t0) = UC.R.neg UC.R.one := by
        dsimp only [signBit]; rw [hσ_val, if_neg (fun h => Nat.noConfusion (beq_iff_eq.mp h))]
      have htr_eq : MF.tr (cVec t0) = MF.Fp.zero := htr0
      have h0t : ((⟨0, by omega⟩ : Fin 2).val == 0) = true := rfl
      have h1f : ((⟨1, by omega⟩ : Fin 2).val == 0) = false := rfl
      change UC.R.add (if ((⟨0, by omega⟩ : Fin 2).val == 0) = true then UC.R.one else _)
                      (if ((⟨1, by omega⟩ : Fin 2).val == 0) = true then UC.R.one else _) = UC.R.zero
      rw [if_pos h0t, if_neg (by intro h; rw [h1f] at h; exact Bool.noConfusion h),
          hs0, htr_eq, UC.χ_zero, UC.R.mul_one, UC.R.add_right_neg]
    rw [hFactor0, UC.R.mul_zero, UC.R.zero_mul]
  · have hex : ∃ t0 : Fin m, r t0 ≠ MF.Fq.zero :=
      Classical.byContradiction (fun hnot => hrZero (fun t =>
        Classical.byContradiction (fun hne0 => hnot ⟨t, hne0⟩)))
    obtain ⟨t0, ht0⟩ := hex
    have hFactorY : finProd UC.R m (fun t => UC.R.finSum q (fun u => UC.χ (MF.tr (MF.Fq.mul u (r t))))) = UC.R.zero :=
      finProd_zero_of_mem UC.R _ t0 (orthogonal_trace_sum_zero MF UC (r t0) ht0)
    rw [hFactorY, UC.R.mul_zero]

/-! ## 5. General Cyclotomic Cancellation (`G3 = some (a, b, c)`) -/

def ringOfNat {C : Type} (R : CommRingSpec C) : Nat → C
  | 0 => R.zero
  | n + 1 => R.add (ringOfNat R n) R.one

def ringOfInt {C : Type} (R : CommRingSpec C) (z : Int) : C :=
  if 0 ≤ z then ringOfNat R z.natAbs else R.neg (ringOfNat R z.natAbs)

def evalCyclo {p : Nat} {Fp : FieldSpec (Fin p)} {C : Type}
    (UC : UnitaryCharSpec Fp C) (v : Vec Int p) : C :=
  UC.R.finSum p (fun r => UC.R.mul (ringOfInt UC.R (v r)) (UC.χ r))

theorem cyclo_equal_zero {p : Nat} {Fp : FieldSpec (Fin p)} {C : Type}
    (UC : UnitaryCharSpec Fp C) (hp : p ≥ 1) (v : Vec Int p)
    (heq : ∀ r : Fin p, v r = v ⟨0, hp⟩) :
    evalCyclo UC v = UC.R.zero := by
  dsimp only [evalCyclo]
  have hf : (fun r : Fin p => UC.R.mul (ringOfInt UC.R (v r)) (UC.χ r)) =
            (fun r : Fin p => UC.R.mul (ringOfInt UC.R (v ⟨0, hp⟩)) (UC.χ r)) := by
    funext r; rw [heq r]
  rw [hf, ← UC.R.finSum_mul_left, sum_fp_char_zero UC, UC.R.mul_zero]

def cycUnit (p : Nat) (s : Fin 2) (res : Fin p) : Vec Int p :=
  fun r => if r.val == res.val then (if s.val == 0 then 1 else -1) else 0

theorem ringOfNat_one {C : Type} (R : CommRingSpec C) : ringOfNat R 1 = R.one :=
  R.zero_add R.one

theorem ringOfInt_one {C : Type} (R : CommRingSpec C) : ringOfInt R 1 = R.one := by
  dsimp only [ringOfInt]; rw [if_pos (by omega)]; exact ringOfNat_one R

theorem ringOfInt_neg_one {C : Type} (R : CommRingSpec C) : ringOfInt R (-1) = R.neg R.one := by
  dsimp only [ringOfInt]; rw [if_neg (by omega)]
  have h1 : (-1 : Int).natAbs = 1 := rfl
  rw [h1, ringOfNat_one]

theorem ringOfInt_zero {C : Type} (R : CommRingSpec C) : ringOfInt R 0 = R.zero := by
  dsimp only [ringOfInt]; rw [if_pos (by omega)]; rfl

theorem evalCyclo_cycUnit {p : Nat} {Fp : FieldSpec (Fin p)} {C : Type}
    (UC : UnitaryCharSpec Fp C) (s : Fin 2) (res : Fin p) :
    evalCyclo UC (cycUnit p s res) = UC.R.mul (signBit UC.R s) (UC.χ res) := by
  dsimp only [evalCyclo, cycUnit]
  apply UC.R.finSum_single res
  · rw [if_pos (beq_self_eq_true res.val)]
    have hs : s.val = 0 ∨ s.val = 1 := by omega
    rcases hs with h | h
    · have hb : (s.val == 0) = true := beq_iff_eq.mpr h
      have hs0 : signBit UC.R s = UC.R.one := by dsimp only [signBit]; rw [if_pos hb]
      rw [if_pos hb, ringOfInt_one, hs0]
    · have hb : (s.val == 0) = false := beq_false_of_ne (by omega)
      have hs1 : signBit UC.R s = UC.R.neg UC.R.one := by
        dsimp only [signBit]; rw [hb]; exact if_neg (fun h0 => Bool.noConfusion h0)
      rw [hb, if_neg (fun h0 => Bool.noConfusion h0), ringOfInt_neg_one, hs1]
  · intro r hne
    have hneq : (r.val == res.val) = false := beq_false_of_ne (fun h => hne (Fin.ext h))
    rw [hneq, if_neg (fun h0 => Bool.noConfusion h0), ringOfInt_zero, UC.R.zero_mul]

theorem ringOfNat_add {C : Type} (R : CommRingSpec C) (a : Nat) :
    ∀ b : Nat, ringOfNat R (a + b) = R.add (ringOfNat R a) (ringOfNat R b)
  | 0 => (R.add_zero _).symm
  | b' + 1 => by
    rw [← Nat.add_assoc a b' 1]
    simp only [ringOfNat]
    rw [ringOfNat_add R a b', R.add_assoc]

theorem ringOfInt_add {C : Type} (R : CommRingSpec C) (a b : Int) :
    ringOfInt R (a + b) = R.add (ringOfInt R a) (ringOfInt R b) := by
  have hsub : ∀ x y : Nat, x ≤ y → ringOfNat R (y - x) = R.sub (ringOfNat R y) (ringOfNat R x) := by
    intro x y hle
    have hy : y = x + (y - x) := (Nat.add_sub_of_le hle).symm
    have hsum : R.add (ringOfNat R x) (ringOfNat R (y - x)) = ringOfNat R y := by
      rw [← ringOfNat_add, ← hy]
    dsimp only [CommRingSpec.sub]
    rw [← hsum, R.add_comm (ringOfNat R x), R.add_assoc, R.add_right_neg, R.add_zero]
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a + b := by omega
    dsimp only [ringOfInt]; rw [if_pos hab, if_pos ha, if_pos hb]
    have hn : (a + b).natAbs = a.natAbs + b.natAbs := by omega
    rw [hn, ringOfNat_add]
  · by_cases hab : 0 ≤ a + b
    · have hle : b.natAbs ≤ a.natAbs := by omega
      have hn : (a + b).natAbs = a.natAbs - b.natAbs := by omega
      dsimp only [ringOfInt]; rw [if_pos hab, if_pos ha, if_neg hb, hn]
      exact hsub _ _ hle
    · have hle : a.natAbs ≤ b.natAbs := by omega
      have hn : (a + b).natAbs = b.natAbs - a.natAbs := by omega
      dsimp only [ringOfInt]; rw [if_neg hab, if_pos ha, if_neg hb, hn, hsub _ _ hle]
      dsimp only [CommRingSpec.sub]; rw [R.neg_add, R.neg_neg, R.add_comm]
  · by_cases hab : 0 ≤ a + b
    · have hle : a.natAbs ≤ b.natAbs := by omega
      have hn : (a + b).natAbs = b.natAbs - a.natAbs := by omega
      dsimp only [ringOfInt]; rw [if_pos hab, if_neg ha, if_pos hb, hn, hsub _ _ hle]
      dsimp only [CommRingSpec.sub]; rw [R.add_comm]
    · have hle : b.natAbs ≤ a.natAbs := by omega
      have hn : (a + b).natAbs = a.natAbs - b.natAbs := by omega
      dsimp only [ringOfInt]; rw [if_neg hab, if_neg ha, if_pos hb, hn, hsub _ _ hle]
      dsimp only [CommRingSpec.sub]; rw [R.neg_add, R.neg_neg]
  · have hab : ¬ (0 ≤ a + b) := by omega
    have hn : (a + b).natAbs = a.natAbs + b.natAbs := by omega
    dsimp only [ringOfInt]; rw [if_neg hab, if_neg ha, if_neg hb, hn, ringOfNat_add, R.neg_add]

theorem evalCyclo_add {p : Nat} {Fp : FieldSpec (Fin p)} {C : Type}
    (UC : UnitaryCharSpec Fp C) (u v : Vec Int p) :
    evalCyclo UC (fun r => u r + v r) = UC.R.add (evalCyclo UC u) (evalCyclo UC v) := by
  dsimp only [evalCyclo]
  rw [← UC.R.finSum_add]
  apply UC.R.finSum_ext; intro r
  rw [ringOfInt_add, UC.R.right_distrib]

def vecSumCyc (p : Nat) : (m : Nat) → (Vec (Fin 2) m → Vec Int p) → Vec Int p
  | 0, F => F Fin.elim0
  | m' + 1, F =>
    let f0 := vecSumCyc p m' (fun v => F (fun j => if hj : j.val < m' then v ⟨j.val, hj⟩ else ⟨0, by omega⟩))
    let f1 := vecSumCyc p m' (fun v => F (fun j => if hj : j.val < m' then v ⟨j.val, hj⟩ else ⟨1, by omega⟩))
    fun r => f0 r + f1 r

theorem evalCyclo_vecSumCyc {p : Nat} {Fp : FieldSpec (Fin p)} {C : Type}
    (UC : UnitaryCharSpec Fp C) :
    ∀ (m : Nat) (F : Vec (Fin 2) m → Vec Int p),
      evalCyclo UC (vecSumCyc p m F) = vecSum UC.R 2 m (fun v => evalCyclo UC (F v))
  | 0, _ => rfl
  | m' + 1, F => by
    simp only [vecSumCyc, vecSum, CommRingSpec.finSum]
    rw [evalCyclo_add, UC.R.zero_add]
    have h0 : evalCyclo UC (vecSumCyc p m' (fun v => F (fun j => if hj : j.val < m' then v ⟨j.val, hj⟩ else ⟨0, by omega⟩))) =
              vecSum UC.R 2 m' (fun v => evalCyclo UC (F (fun j => if hj : j.val < m' then v ⟨j.val, hj⟩ else ⟨0, by omega⟩))) :=
      evalCyclo_vecSumCyc UC m' _
    have h1 : evalCyclo UC (vecSumCyc p m' (fun v => F (fun j => if hj : j.val < m' then v ⟨j.val, hj⟩ else ⟨1, by omega⟩))) =
              vecSum UC.R 2 m' (fun v => evalCyclo UC (F (fun j => if hj : j.val < m' then v ⟨j.val, hj⟩ else ⟨1, by omega⟩))) :=
      evalCyclo_vecSumCyc UC m' _
    rw [h0, h1]

theorem pandya_g3_cancellation {p q N k m : Nat} {MF : MixedFieldSpec p q}
    (D : MixedPhaseData p q N MF) (ga gb gc : Fin N) (hG3 : D.G3 = some (ga, gb, gc))
    (s : SplitEmb N k m) (R_plus : Mat (Fin q) k m)
    (hLeftInv : matMul MF.Fq.toCommRingSpec R_plus (cutMatC_TA D.Cmat s) = matId MF.Fq.toCommRingSpec k)
    {C : Type} (UC : UnitaryCharSpec MF.Fp C)
    (xA x'A : Vec (Fin 2) k) (yA y'A : Vec (Fin q) k)
    (hne : xA ≠ x'A ∨ yA ≠ y'A)
    (hStep2G3 :
      let β : Vec (Fin q) k := fun a => MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))
      let α : Vec (Fin q) k := fun a => MF.Fq.sub (yA a) (y'A a)
      let r : Vec (Fin q) m := fun t =>
        MF.Fq.add (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatC_TA D.Cmat s t a) (α a)))
                  (cutVecB_AT_T MF.Fq D.B s β t)
      (∀ t : Fin m, r t = MF.Fq.zero) →
      xA ≠ x'A →
      let cVec : Vec (Fin q) m := fun t =>
        MF.Fq.add (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatH_TA D.H s t a) (β a)))
                  (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatB_TA D.B s t a) (α a)))
      let cyc := vecSumCyc p m (fun xT =>
        let x := s.joinVec xA xT
        let x' := s.joinVec x'A xT
        let gFull := fin2Ring.add (upperTriQuad fin2Ring N D.G x)
          (fin2Ring.add (upperTriQuad fin2Ring N D.G x')
            (fin2Ring.add (fin2Ring.mul (x ga) (fin2Ring.mul (x gb) (x gc)))
                          (fin2Ring.mul (x' ga) (fin2Ring.mul (x' gb) (x' gc)))))
        let rFull := MF.tr (MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t)))
        cycUnit p gFull rFull)
      ∀ u : Fin p, cyc u = cyc ⟨0, by have := MF.hp3; omega⟩) :
    mixedPhaseGram D s UC xA x'A yA y'A = UC.R.zero := by
  let β : Vec (Fin q) k := fun a => MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))
  let α : Vec (Fin q) k := fun a => MF.Fq.sub (yA a) (y'A a)
  let r : Vec (Fin q) m := fun t =>
    MF.Fq.add (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatC_TA D.Cmat s t a) (α a)))
              (cutVecB_AT_T MF.Fq D.B s β t)
  let cVec : Vec (Fin q) m := fun t =>
    MF.Fq.add (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatH_TA D.H s t a) (β a)))
              (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatB_TA D.B s t a) (α a)))
  let xqA : Vec (Fin q) k := fun a => emb2 MF (xA a)
  let xq'A : Vec (Fin q) k := fun a => emb2 MF (x'A a)
  let fqA : Fin q :=
    MF.Fq.add
      (MF.Fq.sub
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.H (s.toA a1) (s.toA a2)) (MF.Fq.mul (xqA a1) (xqA a2)) else MF.Fq.zero)))
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.H (s.toA a1) (s.toA a2)) (MF.Fq.mul (xq'A a1) (xq'A a2)) else MF.Fq.zero))))
      (MF.Fq.add
        (MF.Fq.sub
          (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
            if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.Cmat (s.toA a1) (s.toA a2)) (MF.Fq.mul (yA a1) (yA a2)) else MF.Fq.zero)))
          (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
            if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.Cmat (s.toA a1) (s.toA a2)) (MF.Fq.mul (y'A a1) (y'A a2)) else MF.Fq.zero))))
        (MF.Fq.sub
          (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
            MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (xqA a1) (yA a2)))))
          (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
            MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (xq'A a1) (y'A a2)))))))
  -- Split `(yT * r)` cleanly from every `(xT, yT)` summand!
  have hFactorYTerm : ∀ (xT : Vec (Fin 2) m) (yT : Vec (Fin q) m),
      UC.R.mul (mixedPhaseAmp D UC (s.joinVec xA xT) (s.joinVec yA yT))
               (UC.conj (mixedPhaseAmp D UC (s.joinVec x'A xT) (s.joinVec y'A yT))) =
      UC.R.mul
        (UC.R.mul (UC.χ (MF.tr fqA))
          (let x := s.joinVec xA xT
           let x' := s.joinVec x'A xT
           let gFull := fin2Ring.add (upperTriQuad fin2Ring N D.G x)
             (fin2Ring.add (upperTriQuad fin2Ring N D.G x')
               (fin2Ring.add (fin2Ring.mul (x ga) (fin2Ring.mul (x gb) (x gc)))
                             (fin2Ring.mul (x' ga) (fin2Ring.mul (x' gb) (x' gc)))))
           let rFull := MF.tr (MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t)))
           UC.R.mul (signBit UC.R gFull) (UC.χ rFull)))
        (finProd UC.R m (fun t => UC.χ (MF.tr (MF.Fq.mul (yT t) (r t))))) := by
    intro xT yT
    rw [mixedPhaseAmp_pair, hG3]
    have hxq : ∀ (xA0 : Vec (Fin 2) k) (i : Fin N),
        emb2 MF (s.joinVec xA0 xT i) = s.joinVec (fun a => emb2 MF (xA0 a)) (fun t => emb2 MF (xT t)) i := by
      intro xA0 i; dsimp only [SplitEmb.joinVec]; cases s.classify i <;> rfl
    have hxq1 : (fun i => emb2 MF (s.joinVec xA xT i)) = s.joinVec xqA (fun t => emb2 MF (xT t)) := funext (hxq xA)
    have hxq2 : (fun i => emb2 MF (s.joinVec x'A xT i)) = s.joinVec xq'A (fun t => emb2 MF (xT t)) := funext (hxq x'A)
    have hHsplit := upperTriQuad_split_diff MF.Fq.toCommRingSpec s D.H D.hH_sym xqA xq'A (fun t => emb2 MF (xT t))
    have hCsplit := upperTriQuad_split_diff MF.Fq.toCommRingSpec s D.Cmat D.hC_sym yA y'A yT
    have hBsplit : ∀ (zA0 : Vec (Fin 2) k) (wA0 : Vec (Fin q) k),
        MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
          MF.Fq.mul (D.B i j) (MF.Fq.mul (emb2 MF (s.joinVec zA0 xT i))
                                         (s.joinVec wA0 yT j)))) =
        MF.Fq.add
          (MF.Fq.add
            (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
              MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (emb2 MF (zA0 a1)) (wA0 a2)))))
            (MF.Fq.finSum k (fun a => MF.Fq.finSum m (fun t =>
              MF.Fq.mul (D.B (s.toA a) (s.toT t)) (MF.Fq.mul (emb2 MF (zA0 a)) (yT t))))))
          (MF.Fq.add
            (MF.Fq.finSum m (fun t => MF.Fq.finSum k (fun a =>
              MF.Fq.mul (D.B (s.toT t) (s.toA a)) (MF.Fq.mul (emb2 MF (xT t)) (wA0 a)))))
            (MF.Fq.finSum m (fun t1 => MF.Fq.finSum m (fun t2 =>
              MF.Fq.mul (D.B (s.toT t1) (s.toT t2)) (MF.Fq.mul (emb2 MF (xT t1)) (yT t2)))))) := by
      intro zA0 wA0
      have h0 : MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
                  MF.Fq.mul (D.B i j) (MF.Fq.mul (emb2 MF (s.joinVec zA0 xT i)) (s.joinVec wA0 yT j)))) =
                MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
                  MF.Fq.mul (D.B i j) (MF.Fq.mul (s.joinVec (fun a => emb2 MF (zA0 a)) (fun t => emb2 MF (xT t)) i)
                                                 (s.joinVec wA0 yT j)))) :=
        MF.Fq.finSum_ext (fun i => MF.Fq.finSum_ext (fun j => by rw [hxq zA0 i]))
      rw [h0, finSum_split MF.Fq.toCommRingSpec s]
      have hA : (fun a => MF.Fq.finSum N (fun j => MF.Fq.mul (D.B (s.toA a) j)
                  (MF.Fq.mul (s.joinVec (fun a1 => emb2 MF (zA0 a1)) (fun t => emb2 MF (xT t)) (s.toA a)) (s.joinVec wA0 yT j)))) =
                (fun a => MF.Fq.add
                  (MF.Fq.finSum k (fun a2 => MF.Fq.mul (D.B (s.toA a) (s.toA a2)) (MF.Fq.mul (emb2 MF (zA0 a)) (wA0 a2))))
                  (MF.Fq.finSum m (fun t => MF.Fq.mul (D.B (s.toA a) (s.toT t)) (MF.Fq.mul (emb2 MF (zA0 a)) (yT t))))) := by
        funext a; rw [finSum_split MF.Fq.toCommRingSpec s]; congr 1
        · apply MF.Fq.finSum_ext; intro a2; rw [s.joinVec_A, s.joinVec_A]
        · apply MF.Fq.finSum_ext; intro t; rw [s.joinVec_A, s.joinVec_T]
      have hT : (fun t => MF.Fq.finSum N (fun j => MF.Fq.mul (D.B (s.toT t) j)
                  (MF.Fq.mul (s.joinVec (fun a1 => emb2 MF (zA0 a1)) (fun t1 => emb2 MF (xT t1)) (s.toT t)) (s.joinVec wA0 yT j)))) =
                (fun t => MF.Fq.add
                  (MF.Fq.finSum k (fun a => MF.Fq.mul (D.B (s.toT t) (s.toA a)) (MF.Fq.mul (emb2 MF (xT t)) (wA0 a))))
                  (MF.Fq.finSum m (fun t2 => MF.Fq.mul (D.B (s.toT t) (s.toT t2)) (MF.Fq.mul (emb2 MF (xT t)) (yT t2))))) := by
        funext t; rw [finSum_split MF.Fq.toCommRingSpec s]; congr 1
        · apply MF.Fq.finSum_ext; intro a; rw [s.joinVec_T, s.joinVec_A]
        · apply MF.Fq.finSum_ext; intro t2; rw [s.joinVec_T, s.joinVec_T]
      rw [hA, hT, MF.Fq.finSum_add, MF.Fq.finSum_add]
    -- Use `pandya_two_step_cancellation` identity shape by matching `fqA + (xT*cVec + yT*r)`
    have hFqEq :
        MF.Fq.add
          (MF.Fq.sub (upperTriQuad MF.Fq.toCommRingSpec N D.H (fun i => emb2 MF (s.joinVec xA xT i)))
                     (upperTriQuad MF.Fq.toCommRingSpec N D.H (fun i => emb2 MF (s.joinVec x'A xT i))))
          (MF.Fq.add
            (MF.Fq.sub (upperTriQuad MF.Fq.toCommRingSpec N D.Cmat (s.joinVec yA yT))
                       (upperTriQuad MF.Fq.toCommRingSpec N D.Cmat (s.joinVec y'A yT)))
            (MF.Fq.sub
              (MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
                MF.Fq.mul (D.B i j) (MF.Fq.mul (emb2 MF (s.joinVec xA xT i)) (s.joinVec yA yT j)))))
              (MF.Fq.finSum N (fun i => MF.Fq.finSum N (fun j =>
                MF.Fq.mul (D.B i j) (MF.Fq.mul (emb2 MF (s.joinVec x'A xT i)) (s.joinVec y'A yT j))))))) =
        MF.Fq.add (MF.Fq.add fqA (MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t))))
                  (MF.Fq.finSum m (fun t => MF.Fq.mul (yT t) (r t))) := by
      -- Same split decomposition as in `pandya_two_step_cancellation`
      rw [hxq1, hxq2, hHsplit, hCsplit, hBsplit xA yA, hBsplit x'A y'A]
      dsimp only [CommRingSpec.sub]
      have hBdiff :
          MF.Fq.add
            (MF.Fq.add
              (MF.Fq.add
                (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
                  MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (emb2 MF (xA a1)) (yA a2)))))
                (MF.Fq.finSum k (fun a => MF.Fq.finSum m (fun t =>
                  MF.Fq.mul (D.B (s.toA a) (s.toT t)) (MF.Fq.mul (emb2 MF (xA a)) (yT t))))))
              (MF.Fq.add
                (MF.Fq.finSum m (fun t => MF.Fq.finSum k (fun a =>
                  MF.Fq.mul (D.B (s.toT t) (s.toA a)) (MF.Fq.mul (emb2 MF (xT t)) (yA a)))))
                (MF.Fq.finSum m (fun t1 => MF.Fq.finSum m (fun t2 =>
                  MF.Fq.mul (D.B (s.toT t1) (s.toT t2)) (MF.Fq.mul (emb2 MF (xT t1)) (yT t2)))))))
            (MF.Fq.neg (MF.Fq.add
              (MF.Fq.add
                (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
                  MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (emb2 MF (x'A a1)) (y'A a2)))))
                (MF.Fq.finSum k (fun a => MF.Fq.finSum m (fun t =>
                  MF.Fq.mul (D.B (s.toA a) (s.toT t)) (MF.Fq.mul (emb2 MF (x'A a)) (yT t))))))
              (MF.Fq.add
                (MF.Fq.finSum m (fun t => MF.Fq.finSum k (fun a =>
                  MF.Fq.mul (D.B (s.toT t) (s.toA a)) (MF.Fq.mul (emb2 MF (xT t)) (y'A a)))))
                (MF.Fq.finSum m (fun t1 => MF.Fq.finSum m (fun t2 =>
                  MF.Fq.mul (D.B (s.toT t1) (s.toT t2)) (MF.Fq.mul (emb2 MF (xT t1)) (yT t2)))))))) =
          MF.Fq.add
            (MF.Fq.add
              (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
                MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (xqA a1) (yA a2)))))
              (MF.Fq.neg (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
                MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (xq'A a1) (y'A a2)))))))
            (MF.Fq.add
              (MF.Fq.finSum m (fun t => MF.Fq.mul (yT t) (cutVecB_AT_T MF.Fq D.B s β t)))
              (MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t))
                (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatB_TA D.B s t a) (α a)))))) := by
        rw [cancelTT MF.Fq.toCommRingSpec]
        congr 1; congr 1
        · rw [MF.Fq.finSum_swap (m := k) (n := m), MF.Fq.finSum_swap (m := k) (n := m),
              MF.Fq.finSum_neg, ← MF.Fq.finSum_add]
          apply MF.Fq.finSum_ext; intro t
          dsimp only [cutVecB_AT_T]
          rw [MF.Fq.finSum_neg, ← MF.Fq.finSum_add, MF.Fq.finSum_mul_left]
          apply MF.Fq.finSum_ext; intro a
          dsimp only [β]
          exact mul_sub_comm_AT MF.Fq.toCommRingSpec (D.B (s.toA a) (s.toT t)) (yT t) (emb2 MF (xA a)) (emb2 MF (x'A a))
        · rw [MF.Fq.finSum_neg, ← MF.Fq.finSum_add]
          apply MF.Fq.finSum_ext; intro t
          rw [MF.Fq.finSum_neg, ← MF.Fq.finSum_add, MF.Fq.finSum_mul_left]
          apply MF.Fq.finSum_ext; intro a
          dsimp only [cutMatB_TA, α]
          exact mul_sub_comm_TA MF.Fq.toCommRingSpec (D.B (s.toT t) (s.toA a)) (emb2 MF (xT t)) (yA a) (y'A a)
      rw [hBdiff]
      let H_AA := MF.Fq.add
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.H (s.toA a1) (s.toA a2)) (MF.Fq.mul (xqA a1) (xqA a2)) else MF.Fq.zero)))
        (MF.Fq.neg (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.H (s.toA a1) (s.toA a2)) (MF.Fq.mul (xq'A a1) (xq'A a2)) else MF.Fq.zero))))
      let H_TA := MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t))
        (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatH_TA D.H s t a) (β a))))
      let C_AA := MF.Fq.add
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.Cmat (s.toA a1) (s.toA a2)) (MF.Fq.mul (yA a1) (yA a2)) else MF.Fq.zero)))
        (MF.Fq.neg (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          if (s.toA a1).val < (s.toA a2).val then MF.Fq.mul (D.Cmat (s.toA a1) (s.toA a2)) (MF.Fq.mul (y'A a1) (y'A a2)) else MF.Fq.zero))))
      let C_TA := MF.Fq.finSum m (fun t => MF.Fq.mul (yT t)
        (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatC_TA D.Cmat s t a) (α a))))
      let B_AA := MF.Fq.add
        (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (xqA a1) (yA a2)))))
        (MF.Fq.neg (MF.Fq.finSum k (fun a1 => MF.Fq.finSum k (fun a2 =>
          MF.Fq.mul (D.B (s.toA a1) (s.toA a2)) (MF.Fq.mul (xq'A a1) (y'A a2))))))
      let B_AT := MF.Fq.finSum m (fun t => MF.Fq.mul (yT t) (cutVecB_AT_T MF.Fq D.B s β t))
      let B_TA := MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t))
        (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatB_TA D.B s t a) (α a))))
      have hX : MF.Fq.add H_TA B_TA = MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t)) := by
        dsimp only [H_TA, B_TA, cVec]; rw [← MF.Fq.finSum_add]
        exact MF.Fq.finSum_ext (fun t => (MF.Fq.left_distrib _ _ _).symm)
      have hY : MF.Fq.add C_TA B_AT = MF.Fq.finSum m (fun t => MF.Fq.mul (yT t) (r t)) := by
        dsimp only [C_TA, B_AT, r]; rw [← MF.Fq.finSum_add]
        exact MF.Fq.finSum_ext (fun t => (MF.Fq.left_distrib _ _ _).symm)
      change MF.Fq.add (MF.Fq.add H_AA H_TA) (MF.Fq.add (MF.Fq.add C_AA C_TA) (MF.Fq.add B_AA (MF.Fq.add B_AT B_TA))) =
             MF.Fq.add (MF.Fq.add (MF.Fq.add H_AA (MF.Fq.add C_AA B_AA)) (MF.Fq.finSum m _)) (MF.Fq.finSum m _)
      rw [← hX, ← hY, MF.Fq.add_assoc (MF.Fq.add H_AA (MF.Fq.add C_AA B_AA)) (MF.Fq.add H_TA B_TA) (MF.Fq.add C_TA B_AT)]
      exact rearrange7 MF.Fq.toCommRingSpec _ _ _ _ _ _ _
    have hChiSum : ∀ {n : Nat} (g : Fin n → Fin q),
        UC.χ (MF.tr (MF.Fq.finSum n g)) = finProd UC.R n (fun j => UC.χ (MF.tr (g j))) := by
      intro n g; induction n with
      | zero => simp only [CommRingSpec.finSum, finProd]; rw [MF.tr_zero, UC.χ_zero]
      | succ n' ih => simp only [CommRingSpec.finSum, finProd]; rw [MF.tr_add, UC.χ_add, ih]
    rw [hFqEq, MF.tr_add (MF.Fq.add fqA _) _, UC.χ_add, MF.tr_add fqA _, UC.χ_add (MF.tr fqA) _,
        hChiSum (fun t => MF.Fq.mul (yT t) (r t))]
    have hg : signBit UC.R (fin2Ring.add
        (fin2Ring.add (upperTriQuad fin2Ring N D.G (s.joinVec xA xT))
                      (upperTriQuad fin2Ring N D.G (s.joinVec x'A xT)))
        (fin2Ring.add (fin2Ring.mul (s.joinVec xA xT ga) (fin2Ring.mul (s.joinVec xA xT gb) (s.joinVec xA xT gc)))
                      (fin2Ring.mul (s.joinVec x'A xT ga) (fin2Ring.mul (s.joinVec x'A xT gb) (s.joinVec x'A xT gc))))) =
      signBit UC.R (fin2Ring.add (upperTriQuad fin2Ring N D.G (s.joinVec xA xT))
        (fin2Ring.add (upperTriQuad fin2Ring N D.G (s.joinVec x'A xT))
          (fin2Ring.add (fin2Ring.mul (s.joinVec xA xT ga) (fin2Ring.mul (s.joinVec xA xT gb) (s.joinVec xA xT gc)))
                        (fin2Ring.mul (s.joinVec x'A xT ga) (fin2Ring.mul (s.joinVec x'A xT gb) (s.joinVec x'A xT gc)))))) :=
      congrArg (signBit UC.R) (fin2Ring.add_assoc _ _ _)
    rw [hg, ← UC.R.mul_assoc (signBit UC.R _) (UC.R.mul (UC.χ (MF.tr fqA)) _) _,
        ← UC.R.mul_assoc (signBit UC.R _) (UC.χ (MF.tr fqA)) _,
        UC.R.mul_comm (signBit UC.R _) (UC.χ (MF.tr fqA)), UC.R.mul_assoc (UC.χ (MF.tr fqA)) (signBit UC.R _) _]
  dsimp only [mixedPhaseGram]
  rw [vecSum_ext UC.R 2 m (fun xT =>
        (vecSum_ext UC.R q m (hFactorYTerm xT)).trans
        (vecSum_mul_left UC.R q m _ _)),
      vecSum_mul_right UC.R 2 m _ _,
      vecSum_mul_left UC.R 2 m (UC.χ (MF.tr fqA)) _,
      vecSum_finProd UC.R q m (fun t u => UC.χ (MF.tr (MF.Fq.mul u (r t))))]
  by_cases hrZero : ∀ t : Fin m, r t = MF.Fq.zero
  · have hxa_ne : xA ≠ x'A := by
      intro hx; subst hx
      have hβ0 : ∀ a : Fin k, β a = MF.Fq.zero := fun a => by
        dsimp only [β, CommRingSpec.sub]; rw [MF.Fq.add_comm _ (MF.Fq.neg _), MF.Fq.add_left_neg]
      have hrhs0 : ∀ t : Fin m, MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatC_TA D.Cmat s t a) (α a)) = MF.Fq.zero := by
        intro t; have := hrZero t; dsimp only [r, cutVecB_AT_T] at this
        have hb0 : MF.Fq.finSum k (fun a => MF.Fq.mul (D.B (s.toA a) (s.toT t)) (β a)) = MF.Fq.zero := by
          rw [MF.Fq.finSum_ext (fun a => by rw [hβ0 a, MF.Fq.mul_zero]), MF.Fq.finSum_zero_fn]
        rw [hb0, MF.Fq.add_zero] at this; exact this
      have hα0 := left_inv_ker_trivial MF.Fq.toCommRingSpec hLeftInv α hrhs0
      have hy_eq : yA = y'A := by
        funext a
        have ha : MF.Fq.add (yA a) (MF.Fq.neg (y'A a)) = MF.Fq.zero := hα0 a
        have h1 := congrArg (fun z => MF.Fq.add z (y'A a)) ha
        dsimp only at h1
        rw [MF.Fq.add_assoc, MF.Fq.add_left_neg, MF.Fq.add_comm (yA a) MF.Fq.zero, MF.Fq.zero_add, MF.Fq.zero_add] at h1
        exact h1
      exact hne.elim (fun h => h rfl) (fun h => h hy_eq)
    have hcycEq := hStep2G3 hrZero hxa_ne
    have hsum0 : vecSum UC.R 2 m (fun xT =>
        let x := s.joinVec xA xT
        let x' := s.joinVec x'A xT
        let gFull := fin2Ring.add (upperTriQuad fin2Ring N D.G x)
          (fin2Ring.add (upperTriQuad fin2Ring N D.G x')
            (fin2Ring.add (fin2Ring.mul (x ga) (fin2Ring.mul (x gb) (x gc)))
                          (fin2Ring.mul (x' ga) (fin2Ring.mul (x' gb) (x' gc)))))
        let rFull := MF.tr (MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t)))
        UC.R.mul (signBit UC.R gFull) (UC.χ rFull)) = UC.R.zero := by
      let stepF : Vec (Fin 2) m → Vec Int p := fun xT =>
        let x := s.joinVec xA xT
        let x' := s.joinVec x'A xT
        let gFull := fin2Ring.add (upperTriQuad fin2Ring N D.G x)
          (fin2Ring.add (upperTriQuad fin2Ring N D.G x')
            (fin2Ring.add (fin2Ring.mul (x ga) (fin2Ring.mul (x gb) (x gc)))
                          (fin2Ring.mul (x' ga) (fin2Ring.mul (x' gb) (x' gc)))))
        let rFull := MF.tr (MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t)))
        cycUnit p gFull rFull
      have hev : ∀ xT : Vec (Fin 2) m,
          (let x := s.joinVec xA xT
           let x' := s.joinVec x'A xT
           let gFull := fin2Ring.add (upperTriQuad fin2Ring N D.G x)
             (fin2Ring.add (upperTriQuad fin2Ring N D.G x')
               (fin2Ring.add (fin2Ring.mul (x ga) (fin2Ring.mul (x gb) (x gc)))
                             (fin2Ring.mul (x' ga) (fin2Ring.mul (x' gb) (x' gc)))))
           let rFull := MF.tr (MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t)))
           UC.R.mul (signBit UC.R gFull) (UC.χ rFull)) = evalCyclo UC (stepF xT) := fun xT =>
        (evalCyclo_cycUnit UC _ _).symm
      calc vecSum UC.R 2 m (fun xT =>
            let x := s.joinVec xA xT
            let x' := s.joinVec x'A xT
            let gFull := fin2Ring.add (upperTriQuad fin2Ring N D.G x)
              (fin2Ring.add (upperTriQuad fin2Ring N D.G x')
                (fin2Ring.add (fin2Ring.mul (x ga) (fin2Ring.mul (x gb) (x gc)))
                              (fin2Ring.mul (x' ga) (fin2Ring.mul (x' gb) (x' gc)))))
            let rFull := MF.tr (MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t)))
            UC.R.mul (signBit UC.R gFull) (UC.χ rFull))
        _ = vecSum UC.R 2 m (fun xT => evalCyclo UC (stepF xT)) := vecSum_ext UC.R 2 m hev
        _ = evalCyclo UC (vecSumCyc p m stepF) := (evalCyclo_vecSumCyc UC m stepF).symm
        _ = UC.R.zero := cyclo_equal_zero UC (by have := MF.hp3; omega) (vecSumCyc p m stepF) hcycEq
    rw [hsum0, UC.R.mul_zero, UC.R.zero_mul]
  · have hex : ∃ t0 : Fin m, r t0 ≠ MF.Fq.zero :=
      Classical.byContradiction (fun hnot => hrZero (fun t =>
        Classical.byContradiction (fun hne0 => hnot ⟨t, hne0⟩)))
    obtain ⟨t0, ht0⟩ := hex
    have hFactorY : finProd UC.R m (fun t => UC.R.finSum q (fun u => UC.χ (MF.tr (MF.Fq.mul u (r t))))) = UC.R.zero :=
      finProd_zero_of_mem UC.R _ t0 (orthogonal_trace_sum_zero MF UC (r t0) ht0)
    rw [hFactorY, UC.R.mul_zero]

/-! ## 6. Balanced Cut Generation, Matrix RREF Witness & Full Cut-Checking -/

def countBool : (n : Nat) → Vec Bool n → Nat
  | 0, _ => 0
  | n' + 1, mask =>
    countBool n' (fun i => mask ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
    (if mask ⟨n', Nat.lt_succ_self n'⟩ then 1 else 0)

def countFalse : (n : Nat) → Vec Bool n → Nat
  | 0, _ => 0
  | n' + 1, mask =>
    countFalse n' (fun i => mask ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
    (if mask ⟨n', Nat.lt_succ_self n'⟩ then 0 else 1)

theorem countBool_add_countFalse : ∀ (n : Nat) (mask : Vec Bool n),
    countBool n mask + countFalse n mask = n
  | 0, _ => rfl
  | n' + 1, mask => by
    simp only [countBool, countFalse]
    have ih := countBool_add_countFalse n' (fun i => mask ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    cases mask ⟨n', Nat.lt_succ_self n'⟩ <;> simp <;> omega

namespace SplitEmb

def snocTrue {N k m : Nat} (s : SplitEmb N k m) : SplitEmb (N + 1) (k + 1) m where
  toA a := if ha : a.val < k then ⟨(s.toA ⟨a.val, ha⟩).val, Nat.lt_succ_of_lt (s.toA _).isLt⟩ else ⟨N, Nat.lt_succ_self N⟩
  toT t := ⟨(s.toT t).val, Nat.lt_succ_of_lt (s.toT t).isLt⟩
  classify x :=
    if hx : x.val < N then
      match s.classify ⟨x.val, hx⟩ with
      | Sum.inl a => Sum.inl ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
      | Sum.inr t => Sum.inr t
    else Sum.inl ⟨k, Nat.lt_succ_self k⟩
  classify_A a := by
    by_cases ha : a.val < k
    · have ha' : (s.toA ⟨a.val, ha⟩).val < N := (s.toA ⟨a.val, ha⟩).isLt
      simp only [dif_pos ha, dif_pos ha']
      have hc := s.classify_A ⟨a.val, ha⟩
      have heq : (⟨(s.toA ⟨a.val, ha⟩).val, ha'⟩ : Fin N) = s.toA ⟨a.val, ha⟩ := Fin.ext rfl
      rw [heq, hc]
    · have hak : a.val = k := by have := a.isLt; omega
      simp only [dif_neg ha, dif_neg (Nat.lt_irrefl N)]
      exact congrArg Sum.inl (Fin.ext hak.symm)
  classify_T t := by
    have ht' : (s.toT t).val < N := (s.toT t).isLt
    simp only [dif_pos ht']
    have heq : (⟨(s.toT t).val, ht'⟩ : Fin N) = s.toT t := Fin.ext rfl
    rw [heq, s.classify_T t]
  to_classify x := by
    by_cases hx : x.val < N
    · simp only [dif_pos hx]
      have htc := s.to_classify ⟨x.val, hx⟩
      cases hc : s.classify ⟨x.val, hx⟩ with
      | inl a =>
        rw [hc] at htc; dsimp only at htc; dsimp only
        rw [dif_pos a.isLt]; apply Fin.ext; dsimp only
        have ha_eq : (⟨a.val, a.isLt⟩ : Fin k) = a := Fin.ext rfl
        rw [ha_eq]; exact congrArg Fin.val htc
      | inr t =>
        rw [hc] at htc; dsimp only at htc; dsimp only
        apply Fin.ext; dsimp only; exact congrArg Fin.val htc
    · have hxN : x.val = N := by have := x.isLt; omega
      simp only [dif_neg hx]
      rw [dif_neg (Nat.lt_irrefl k)]; exact Fin.ext hxN.symm

def snocFalse {N k m : Nat} (s : SplitEmb N k m) : SplitEmb (N + 1) k (m + 1) where
  toA a := ⟨(s.toA a).val, Nat.lt_succ_of_lt (s.toA a).isLt⟩
  toT t := if ht : t.val < m then ⟨(s.toT ⟨t.val, ht⟩).val, Nat.lt_succ_of_lt (s.toT _).isLt⟩ else ⟨N, Nat.lt_succ_self N⟩
  classify x :=
    if hx : x.val < N then
      match s.classify ⟨x.val, hx⟩ with
      | Sum.inl a => Sum.inl a
      | Sum.inr t => Sum.inr ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
    else Sum.inr ⟨m, Nat.lt_succ_self m⟩
  classify_A a := by
    have ha' : (s.toA a).val < N := (s.toA a).isLt
    simp only [dif_pos ha']
    have heq : (⟨(s.toA a).val, ha'⟩ : Fin N) = s.toA a := Fin.ext rfl
    rw [heq, s.classify_A a]
  classify_T t := by
    by_cases ht : t.val < m
    · have ht' : (s.toT ⟨t.val, ht⟩).val < N := (s.toT ⟨t.val, ht⟩).isLt
      simp only [dif_pos ht, dif_pos ht']
      have heq : (⟨(s.toT ⟨t.val, ht⟩).val, ht'⟩ : Fin N) = s.toT ⟨t.val, ht⟩ := Fin.ext rfl
      rw [heq, s.classify_T ⟨t.val, ht⟩]
    · have htm : t.val = m := by have := t.isLt; omega
      simp only [dif_neg ht, dif_neg (Nat.lt_irrefl N)]
      exact congrArg Sum.inr (Fin.ext htm.symm)
  to_classify x := by
    by_cases hx : x.val < N
    · simp only [dif_pos hx]
      have htc := s.to_classify ⟨x.val, hx⟩
      cases hc : s.classify ⟨x.val, hx⟩ with
      | inl a =>
        rw [hc] at htc; dsimp only at htc; dsimp only
        apply Fin.ext; dsimp only; exact congrArg Fin.val htc
      | inr t =>
        rw [hc] at htc; dsimp only at htc; dsimp only
        rw [dif_pos t.isLt]; apply Fin.ext; dsimp only
        have ht_eq : (⟨t.val, t.isLt⟩ : Fin m) = t := Fin.ext rfl
        rw [ht_eq]; exact congrArg Fin.val htc
    · have hxN : x.val = N := by have := x.isLt; omega
      simp only [dif_neg hx]
      rw [dif_neg (Nat.lt_irrefl m)]; exact Fin.ext hxN.symm

def cast {N k1 k2 m1 m2 : Nat} (hk : k1 = k2) (hm : m1 = m2) (s : SplitEmb N k1 m1) :
    SplitEmb N k2 m2 where
  toA a := s.toA ⟨a.val, by omega⟩
  toT t := s.toT ⟨t.val, by omega⟩
  classify x := match s.classify x with
    | Sum.inl a => Sum.inl ⟨a.val, by omega⟩
    | Sum.inr t => Sum.inr ⟨t.val, by omega⟩
  classify_A a := by
    dsimp only; rw [s.classify_A]
  classify_T t := by
    dsimp only; rw [s.classify_T]
  to_classify x := by
    dsimp only
    have htc := s.to_classify x
    cases hc : s.classify x with
    | inl a => rw [hc] at htc; dsimp only at htc; exact htc
    | inr t => rw [hc] at htc; dsimp only at htc; exact htc

def ofMaskStep (n' : Nat) (msk : Vec Bool (n' + 1))
    (sub : SplitEmb n' (countBool n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                        (countFalse n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))) :
    (b : Bool) → msk ⟨n', Nat.lt_succ_self n'⟩ = b →
    SplitEmb (n' + 1) (countBool (n' + 1) msk) (countFalse (n' + 1) msk)
  | true, hb =>
    have hk : countBool n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 1 = countBool (n' + 1) msk := by
      dsimp only [countBool]; rw [hb, if_pos rfl]
    have hm : countFalse n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = countFalse (n' + 1) msk := by
      dsimp only [countFalse]; rw [hb, if_pos rfl]; rfl
    (snocTrue sub).cast hk hm
  | false, hb =>
    have hk : countBool n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = countBool (n' + 1) msk := by
      dsimp only [countBool]; rw [hb, if_neg (fun h => Bool.noConfusion h)]; rfl
    have hm : countFalse n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 1 = countFalse (n' + 1) msk := by
      dsimp only [countFalse]; rw [hb, if_neg (fun h => Bool.noConfusion h)]
    (snocFalse sub).cast hk hm

def ofMaskAux : (N : Nat) → (mask : Vec Bool N) → SplitEmb N (countBool N mask) (countFalse N mask)
  | 0, _ =>
    { toA := Fin.elim0
      toT := Fin.elim0
      classify := Fin.elim0
      classify_A := fun a => Fin.elim0 a
      classify_T := fun t => Fin.elim0 t
      to_classify := fun x => Fin.elim0 x }
  | n' + 1, mask =>
    ofMaskStep n' mask (ofMaskAux n' (fun i => mask ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (mask ⟨n', Nat.lt_succ_self n'⟩) rfl

def ofMask {N k : Nat} (mask : Vec Bool N) (hk : countBool N mask = k) :
    SplitEmb N k (N - k) :=
  have hm : countFalse N mask = N - k := by
    have hsum := countBool_add_countFalse N mask
    omega
  (ofMaskAux N mask).cast hk hm

theorem ofMask_mem_A_iff {N k : Nat} (mask : Vec Bool N) (hk : countBool N mask = k) :
    ∀ x : Fin N, mask x = true ↔ ∃ a : Fin k, (ofMask mask hk).toA a = x := by
  suffices h : ∀ (n : Nat) (msk : Vec Bool n) (x : Fin n),
      msk x = true ↔ ∃ a : Fin (countBool n msk), (ofMaskAux n msk).toA a = x by
    intro x
    rw [h N mask x]
    constructor
    · intro ⟨a, ha⟩; exact ⟨⟨a.val, by omega⟩, ha⟩
    · intro ⟨a, ha⟩; exact ⟨⟨a.val, by omega⟩, ha⟩
  intro n
  induction n with
  | zero => intro _ x; exact Fin.elim0 x
  | succ n' ih =>
    intro msk x
    let sub := ofMaskAux n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hStep : ∀ (b : Bool) (hb : msk ⟨n', Nat.lt_succ_self n'⟩ = b),
        msk x = true ↔ ∃ a, (ofMaskStep n' msk sub b hb).toA a = x := by
      intro b hb
      have hkT : b = true → countBool (n' + 1) msk = countBool n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 1 := by
        intro hbt; subst hbt; dsimp only [countBool]; rw [hb, if_pos rfl]
      have hkF : b = false → countBool (n' + 1) msk = countBool n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        intro hbf; subst hbf; dsimp only [countBool]; rw [hb, if_neg (fun h => Bool.noConfusion h)]; rfl
      cases b with
      | true =>
        have hkEq := hkT rfl
        have ih_sub := ih (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        by_cases hx : x.val < n'
        · have hih := ih_sub ⟨x.val, hx⟩
          have hxeq : (⟨x.val, Nat.lt_succ_of_lt hx⟩ : Fin (n' + 1)) = x := Fin.ext rfl
          rw [hxeq] at hih
          rw [hih]
          constructor
          · intro ⟨a, ha⟩
            refine ⟨⟨a.val, by rw [hkEq]; exact Nat.lt_succ_of_lt a.isLt⟩, ?_⟩
            dsimp only [ofMaskStep, cast, snocTrue, sub]; rw [dif_pos a.isLt]
            apply Fin.ext; dsimp only
            have ha_eq : (⟨a.val, a.isLt⟩ : Fin _) = a := Fin.ext rfl
            rw [ha_eq]; exact congrArg Fin.val ha
          · intro ⟨a, ha⟩
            dsimp only [ofMaskStep, cast, snocTrue, sub] at ha
            by_cases ha_lt : a.val < countBool n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            · rw [dif_pos ha_lt] at ha
              have hxv : ((ofMaskAux n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).toA ⟨a.val, ha_lt⟩).val = x.val :=
                congrArg Fin.val ha
              exact ⟨⟨a.val, ha_lt⟩, Fin.ext hxv⟩
            · rw [dif_neg ha_lt] at ha
              have hxv := congrArg Fin.val ha
              dsimp only at hxv
              omega
        · have hxN : x.val = n' := by have := x.isLt; omega
          have hxe : x = ⟨n', Nat.lt_succ_self n'⟩ := Fin.ext hxN
          rw [hxe, hb]
          constructor
          · intro _
            refine ⟨⟨countBool n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
              by rw [hkEq]; exact Nat.lt_succ_self _⟩, ?_⟩
            dsimp only [ofMaskStep, cast, snocTrue]; rw [dif_neg (Nat.lt_irrefl _)]
          · intro _; rfl
      | false =>
        have hkEq := hkF rfl
        have ih_sub := ih (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        by_cases hx : x.val < n'
        · have hih := ih_sub ⟨x.val, hx⟩
          have hxeq : (⟨x.val, Nat.lt_succ_of_lt hx⟩ : Fin (n' + 1)) = x := Fin.ext rfl
          rw [hxeq] at hih; rw [hih]
          constructor
          · intro ⟨a, ha⟩
            refine ⟨⟨a.val, by rw [hkEq]; exact a.isLt⟩, ?_⟩
            dsimp only [ofMaskStep, cast, snocFalse, sub]
            apply Fin.ext; dsimp only
            have ha_eq : (⟨a.val, a.isLt⟩ : Fin _) = a := Fin.ext rfl
            rw [ha_eq]; exact congrArg Fin.val ha
          · intro ⟨a, ha⟩
            dsimp only [ofMaskStep, cast, snocFalse, sub] at ha
            have ha_lt : a.val < countBool n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
              rw [← hkEq]; exact a.isLt
            have hxv : ((ofMaskAux n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).toA ⟨a.val, ha_lt⟩).val = x.val :=
              congrArg Fin.val ha
            exact ⟨⟨a.val, ha_lt⟩, Fin.ext hxv⟩
        · have hxN : x.val = n' := by have := x.isLt; omega
          have hxe : x = ⟨n', Nat.lt_succ_self n'⟩ := Fin.ext hxN
          rw [hxe, hb]
          constructor
          · intro h; contradiction
          · intro ⟨a, ha⟩
            dsimp only [ofMaskStep, cast, snocFalse, sub] at ha
            have ha_lt := (ofMaskAux n' (fun i => msk ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) |>.toA ⟨a.val, by rw [← hkEq]; exact a.isLt⟩).isLt
            have hval := congrArg Fin.val ha
            dsimp only at hval
            omega
    exact hStep (msk ⟨n', Nat.lt_succ_self n'⟩) rfl

end SplitEmb

def combMasks : (n k : Nat) → List (Vec Bool n)
  | 0, 0 => [Fin.elim0]
  | 0, _ + 1 => []
  | _ + 1, 0 => [fun _ => false]
  | n' + 1, k' + 1 =>
    (combMasks n' (k' + 1)).map (fun v j => if hj : j.val < n' then v ⟨j.val, hj⟩ else false) ++
    (combMasks n' k').map (fun v j => if hj : j.val < n' then v ⟨j.val, hj⟩ else true)

private theorem countBool_zero_all_false : ∀ (n : Nat) (v : Vec Bool n),
    countBool n v = 0 → ∀ x : Fin n, v x = false
  | 0, _, _, x => Fin.elim0 x
  | n' + 1, v, h, x => by
    dsimp only [countBool] at h
    have htop : v ⟨n', Nat.lt_succ_self n'⟩ = false := by
      cases hb : v ⟨n', Nat.lt_succ_self n'⟩
      · rfl
      · rw [hb, if_pos rfl] at h; omega
    have hsub : countBool n' (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
      rw [htop, if_neg (fun h0 => Bool.noConfusion h0)] at h; omega
    by_cases hx : x.val < n'
    · have := countBool_zero_all_false n' (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hsub ⟨x.val, hx⟩
      exact this
    · have hxN : x.val = n' := by have := x.isLt; omega
      have heq : x = ⟨n', Nat.lt_succ_self n'⟩ := Fin.ext hxN
      rw [heq, htop]

theorem combMasks_complete : ∀ (n k : Nat) (v : Vec Bool n),
    countBool n v = k → ∃ w ∈ combMasks n k, ∀ i, w i = v i
  | 0, 0, _, _ => ⟨Fin.elim0, List.Mem.head _, fun i => Fin.elim0 i⟩
  | 0, k' + 1, v, h => by dsimp only [countBool] at h; omega
  | n' + 1, 0, v, h =>
    ⟨fun _ => false, List.Mem.head _, fun i => (countBool_zero_all_false (n' + 1) v h i).symm⟩
  | n' + 1, k' + 1, v, h => by
    let v' : Vec Bool n' := fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    cases hb : v ⟨n', Nat.lt_succ_self n'⟩ with
    | false =>
      have hk' : countBool n' v' = k' + 1 := by
        dsimp only [countBool] at h; rw [hb, if_neg (fun h0 => Bool.noConfusion h0)] at h
        dsimp only [v']; omega
      obtain ⟨w, hwMem, hwEq⟩ := combMasks_complete n' (k' + 1) v' hk'
      refine ⟨fun j => if hj : j.val < n' then w ⟨j.val, hj⟩ else false,
        List.mem_append_left _ (List.mem_map_of_mem _ hwMem), fun i => ?_⟩
      by_cases hi : i.val < n'
      · dsimp only; rw [dif_pos hi, hwEq ⟨i.val, hi⟩]
      · have hiN : i.val = n' := by have := i.isLt; omega
        dsimp only; rw [dif_neg hi]
        have : i = ⟨n', Nat.lt_succ_self n'⟩ := Fin.ext hiN
        rw [this, hb]
    | true =>
      have hk' : countBool n' v' = k' := by
        dsimp only [countBool] at h; rw [hb, if_pos rfl] at h
        dsimp only [v']; omega
      obtain ⟨w, hwMem, hwEq⟩ := combMasks_complete n' k' v' hk'
      refine ⟨fun j => if hj : j.val < n' then w ⟨j.val, hj⟩ else true,
        List.mem_append_right _ (List.mem_map_of_mem _ hwMem), fun i => ?_⟩
      by_cases hi : i.val < n'
      · dsimp only; rw [dif_pos hi, hwEq ⟨i.val, hi⟩]
      · have hiN : i.val = n' := by have := i.isLt; omega
        dsimp only; rw [dif_neg hi]
        have : i = ⟨n', Nat.lt_succ_self n'⟩ := Fin.ext hiN
        rw [this, hb]

/-- Gauss-Jordan RREF returning transformation matrix `R : Mat (Fin q) m m` on `[M | I_m]`. -/
private def vecToListAux {α : Type} (n : Nat) (g : Fin n → α) : Nat → Nat → List α
  | 0, _ => []
  | fuel + 1, idx =>
    if h : idx < n then g ⟨idx, h⟩ :: vecToListAux n g fuel (idx + 1) else []

private def matToListsAux {α : Type} (m n : Nat) (M : Mat α m n) : Nat → Nat → List (List α)
  | 0, _ => []
  | fuel + 1, r =>
    if hr : r < m then
      vecToListAux n (fun c => M ⟨r, hr⟩ c) n 0 :: matToListsAux m n M fuel (r + 1)
    else []

private def swapListRows {α : Type} (rows : List (List α)) (i j : Nat) : List (List α) :=
  if i == j then rows
  else
    let ri := rows.getD i []
    let rj := rows.getD j []
    let rec go : Nat → List (List α) → List (List α)
      | _, [] => []
      | idx, x :: xs =>
        let v := if idx == i then rj else if idx == j then ri else x
        v :: go (idx + 1) xs
    go 0 rows

private def rowSubScaled {q : Nat} (Fq : FieldSpec (Fin q)) (s : Fin q) :
    List (Fin q) → List (Fin q) → List (Fin q)
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys => Fq.sub x (Fq.mul s y) :: rowSubScaled Fq s xs ys

private def rrefList {q : Nat} (Fq : FieldSpec (Fin q)) (m k : Nat)
    (W0 : List (List (Fin q))) : Option (List (List (Fin q))) :=
  let rec elimRows (col r0 : Nat) (normW0 normR0 : List (Fin q)) :
      Nat → List (List (Fin q)) → List (List (Fin q)) → List (List (Fin q)) × List (List (Fin q))
    | _, [], _ => ([], [])
    | _, _, [] => ([], [])
    | idx, rw :: rws, rr :: rrs =>
      let (wRest, rRest) := elimRows col r0 normW0 normR0 (idx + 1) rws rrs
      if idx == r0 then
        (normW0 :: wRest, normR0 :: rRest)
      else
        let f := rw.getD col Fq.zero
        if f == Fq.zero then
          (rw :: wRest, rr :: rRest)
        else
          (rowSubScaled Fq f rw normW0 :: wRest, rowSubScaled Fq f rr normR0 :: rRest)
  let rec step : Nat → List (List (Fin q)) → List (List (Fin q)) → Option (List (List (Fin q)))
    | 0, _, R => some R
    | fuel + 1, W, R =>
      let col := k - (fuel + 1)
      if col < k ∧ col < m then
        let pivOpt := (List.range (m - col)).find? (fun off =>
          (W.getD (col + off) []).getD col Fq.zero != Fq.zero)
        match pivOpt with
        | none => none
        | some off =>
          let r0 := col
          let rp := col + off
          let W1 := swapListRows W r0 rp
          let R1 := swapListRows R r0 rp
          let rowW0 := W1.getD r0 []
          let rowR0 := R1.getD r0 []
          let piv := rowW0.getD col Fq.zero
          let invPiv := Fq.inv piv
          let normW0 := rowW0.map (Fq.mul invPiv)
          let normR0 := rowR0.map (Fq.mul invPiv)
          let (W2, R2) := elimRows col r0 normW0 normR0 0 W1 R1
          step fuel W2 R2
      else some R
  let R0 := matToListsAux m m (matId Fq.toCommRingSpec m) m 0
  if k ≤ m then step k W0 R0 else none

def rrefTransform {q : Nat} (Fq : FieldSpec (Fin q)) (m k : Nat) (M : Mat (Fin q) m k) :
    Option (Mat (Fin q) m m) :=
  match rrefList Fq m k (matToListsAux m k M m 0) with
  | none => none
  | some Rfin => some (fun r c => (Rfin.getD r.val []).getD c.val Fq.zero)

def checkCutRrefMatrix {q : Nat} (Fq : FieldSpec (Fin q)) {m k : Nat}
    (R : Mat (Fin q) m m) (C_TA : Mat (Fin q) m k) : Bool :=
  decide (k ≤ m) &&
  allFinBool m (fun t =>
    if ht : t < m then
      allFinBool k (fun a =>
        if ha : a < k then
          let prod := Fq.finSum m (fun i => Fq.mul (R ⟨t, ht⟩ i) (C_TA i ⟨a, ha⟩))
          let expected := if t < k then (if t == a then Fq.one else Fq.zero) else Fq.zero
          prod == expected
        else true)
    else true)

def ternPairs {p q : Nat} (MF : MixedFieldSpec p q) : (k : Nat) → List (Vec (Fin 2 × Fin q) k)
  | 0 => [Fin.elim0]
  | k' + 1 =>
    let rest := ternPairs MF k'
    let e0 : Fin 2 × Fin q := (⟨0, by omega⟩, MF.Fq.zero)
    let e1 : Fin 2 × Fin q := (⟨1, by omega⟩, MF.Fq.one)
    let e2 : Fin 2 × Fin q := (⟨1, by omega⟩, MF.Fq.neg MF.Fq.one)
    rest.flatMap (fun v => [e0, e1, e2].map (fun e j => if hj : j.val < k' then v ⟨j.val, hj⟩ else e))

def boolVecs (k : Nat) : List (Vec (Fin 2) k) :=
  match k with
  | 0 => [Fin.elim0]
  | k' + 1 =>
    let rest := boolVecs k'
    rest.map (fun v j => if hj : j.val < k' then v ⟨j.val, hj⟩ else ⟨0, by omega⟩) ++
    rest.map (fun v j => if hj : j.val < k' then v ⟨j.val, hj⟩ else ⟨1, by omega⟩)

private def dotList {α : Type} [DecidableEq α] (R : CommRingSpec α) : List α → List α → α
  | x :: xs, y :: ys =>
    if x == R.zero || y == R.zero then dotList R xs ys
    else R.add (R.mul x y) (dotList R xs ys)
  | _, _ => R.zero

private def checkCutRrefCols {q : Nat} (Fq : FieldSpec (Fin q)) (k t : Nat) (rowR : List (Fin q)) :
    Nat → List (List (Fin q)) → Bool
  | _, [] => true
  | a, colC :: cols =>
    let expected := if t < k then (if t == a then Fq.one else Fq.zero) else Fq.zero
    (dotList Fq.toCommRingSpec rowR colC == expected) && checkCutRrefCols Fq k t rowR (a + 1) cols

private def checkCutRrefRows {q : Nat} (Fq : FieldSpec (Fin q)) (k : Nat)
    (cTA_cols : List (List (Fin q))) : Nat → List (List (Fin q)) → Bool
  | _, [] => true
  | t, rowR :: rest =>
    checkCutRrefCols Fq k t rowR 0 cTA_cols && checkCutRrefRows Fq k cTA_cols (t + 1) rest

private def checkCutRrefList {q : Nat} (Fq : FieldSpec (Fin q)) (m k : Nat)
    (R_L cTA_cols : List (List (Fin q))) : Bool :=
  decide (k ≤ m) && (R_L.length == m) &&
  R_L.all (fun row => row.length == m) &&
  checkCutRrefRows Fq k cTA_cols 0 R_L

def ternPairLists {p q : Nat} (MF : MixedFieldSpec p q) : Nat → List (List (Fin 2) × List (Fin q))
  | 0 => [([], [])]
  | k' + 1 =>
    let rest := ternPairLists MF k'
    let e0 : Fin 2 := ⟨0, by omega⟩
    let e1 : Fin 2 := ⟨1, by omega⟩
    let zq : Fin q := MF.Fq.zero
    let oq : Fin q := MF.Fq.one
    let nq : Fin q := MF.Fq.neg MF.Fq.one
    rest.flatMap (fun (a, b) => [(e0 :: a, zq :: b), (e1 :: a, oq :: b), (e1 :: a, nq :: b)])

def canonTernPairLists {p q : Nat} (MF : MixedFieldSpec p q) : Nat → List (List (Fin 2) × List (Fin q))
  | 0 => []
  | k' + 1 =>
    let e0 : Fin 2 := ⟨0, by omega⟩
    let e1 : Fin 2 := ⟨1, by omega⟩
    let zq : Fin q := MF.Fq.zero
    let oq : Fin q := MF.Fq.one
    (canonTernPairLists MF k').map (fun (a, b) => (e0 :: a, zq :: b)) ++
    (ternPairLists MF k').map (fun (a, b) => (e1 :: a, oq :: b))

private def anyRowTriple {p q : Nat} (MF : MixedFieldSpec p q)
    (βAbsL : List (Fin 2)) (βL δL : List (Fin q)) :
    List (List (Fin 2)) → List (List (Fin q)) → List (List (Fin q)) → Bool
  | g :: gs, h :: hs, b :: bs =>
    let σ := dotList fin2Ring g βAbsL
    let cVal := MF.Fq.add (dotList MF.Fq.toCommRingSpec h βL)
                          (dotList MF.Fq.toCommRingSpec b δL)
    if (σ.val == 1) && (MF.tr cVal == MF.Fp.zero) then true
    else anyRowTriple MF βAbsL βL δL gs hs bs
  | _, _, _ => false

def checkMixedPhaseCutNoG3Pairs {p q N k : Nat} (MF : MixedFieldSpec p q)
    (G : Mat (Fin 2) N N) (H Cmat B : Mat (Fin q) N N)
    (pairs : List (List (Fin 2) × List (Fin q)))
    (mask : Vec Bool N) (hm : countBool N mask = k) : Bool :=
  let m := N - k
  let s := SplitEmb.ofMask mask hm
  let aList := vecToListAux k s.toA k 0
  let tList := vecToListAux m s.toT m 0
  let cTA_L : List (List (Fin q)) := tList.map (fun t => aList.map (fun a => Cmat t a))
  let cTA_cols : List (List (Fin q)) := aList.map (fun a => tList.map (fun t => Cmat t a))
  let bAT_T_L : List (List (Fin q)) := tList.map (fun t => aList.map (fun a => B a t))
  let gTA_L : List (List (Fin 2)) := tList.map (fun t => aList.map (fun a => G t a))
  let hTA_L : List (List (Fin q)) := tList.map (fun t => aList.map (fun a => H t a))
  let bTA_L : List (List (Fin q)) := tList.map (fun t => aList.map (fun a => B t a))
  match rrefList MF.Fq m k cTA_L with
  | none => false
  | some R_L =>
    checkCutRrefList MF.Fq m k R_L cTA_cols &&
    allListBool pairs (fun pr =>
      let βAbsL := pr.1
      let βL := pr.2
      let rhsL : List (Fin q) :=
        bAT_T_L.map (fun row => MF.Fq.neg (dotList MF.Fq.toCommRingSpec row βL))
      let nullOk := (R_L.drop k).all (fun rowR => dotList MF.Fq.toCommRingSpec rowR rhsL == MF.Fq.zero)
      if !nullOk then true
      else
        let δL : List (Fin q) := (R_L.take k).map (fun rowR => dotList MF.Fq.toCommRingSpec rowR rhsL)
        anyRowTriple MF βAbsL βL δL gTA_L hTA_L bTA_L)

def checkMixedPhaseCutNoG3 {p q N k : Nat} (MF : MixedFieldSpec p q)
    (G : Mat (Fin 2) N N) (H Cmat B : Mat (Fin q) N N)
    (mask : Vec Bool N) (hm : countBool N mask = k) : Bool :=
  checkMixedPhaseCutNoG3Pairs MF G H Cmat B (canonTernPairLists MF k) mask hm

def checkMixedPhaseCutWithG3 {p q N k : Nat} (MF : MixedFieldSpec p q)
    (G : Mat (Fin 2) N N) (H Cmat B : Mat (Fin q) N N)
    (ga gb gc : Fin N) (mask : Vec Bool N) (hm : countBool N mask = k) : Bool :=
  let m := N - k
  let s := SplitEmb.ofMask mask hm
  let C_TA : Mat (Fin q) m k := fun t a => Cmat (s.toT t) (s.toA a)
  match rrefTransform MF.Fq m k C_TA with
  | none => false
  | some R =>
    checkCutRrefMatrix MF.Fq R C_TA &&
    let bvs := boolVecs k
    allListBool bvs (fun xA =>
      allListBool bvs (fun x'A =>
        let sameX := allFinBool k (fun a => if ha : a < k then xA ⟨a, ha⟩ == x'A ⟨a, ha⟩ else true)
        if sameX then true
        else
          let β : Vec (Fin q) k := fun a => MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))
          let rhs : Vec (Fin q) m := fun t =>
            MF.Fq.neg (MF.Fq.finSum k (fun a => MF.Fq.mul (B (s.toA a) (s.toT t)) (β a)))
          let nullOk := allFinBool (m - k) (fun u =>
            if hu : k + u < m then
              MF.Fq.finSum m (fun t => MF.Fq.mul (R ⟨k + u, hu⟩ t) (rhs t)) == MF.Fq.zero
            else true)
          if !nullOk then true
          else
            let δ : Vec (Fin q) k := fun a =>
              if ha : a.val < m then
                MF.Fq.finSum m (fun t => MF.Fq.mul (R ⟨a.val, ha⟩ t) (rhs t))
              else MF.Fq.zero
            let cVec : Vec (Fin q) m := fun t =>
              MF.Fq.add (MF.Fq.finSum k (fun a => MF.Fq.mul (H (s.toT t) (s.toA a)) (β a)))
                        (MF.Fq.finSum k (fun a => MF.Fq.mul (B (s.toT t) (s.toA a)) (δ a)))
            let cyc := vecSumCyc p m (fun xT =>
              let x := s.joinVec xA xT
              let x' := s.joinVec x'A xT
              let gFull := fin2Ring.add (upperTriQuad fin2Ring N G x)
                (fin2Ring.add (upperTriQuad fin2Ring N G x')
                  (fin2Ring.add (fin2Ring.mul (x ga) (fin2Ring.mul (x gb) (x gc)))
                                (fin2Ring.mul (x' ga) (fin2Ring.mul (x' gb) (x' gc)))))
              let rFull := MF.tr (MF.Fq.finSum m (fun t => MF.Fq.mul (emb2 MF (xT t)) (cVec t)))
              cycUnit p gFull rFull)
            allFinBool p (fun u => if hu : u < p then cyc ⟨u, hu⟩ == cyc ⟨0, by have := MF.hp3; omega⟩ else true)))

def checkSymZeroDiag {α : Type} [DecidableEq α] (R : CommRingSpec α) (N : Nat) (M : Mat α N N) : Bool :=
  allFinBool N (fun i =>
    if hi : i < N then
      (M ⟨i, hi⟩ ⟨i, hi⟩ == R.zero) &&
      allFinBool N (fun j =>
        if hj : j < N then M ⟨i, hi⟩ ⟨j, hj⟩ == M ⟨j, hj⟩ ⟨i, hi⟩ else true)
    else true)

def checkMixedPhaseCertHeader {p q N : Nat} (MF : MixedFieldSpec p q)
    (G : Mat (Fin 2) N N) (H Cmat : Mat (Fin q) N N) : Bool :=
  (2 ≤ N) &&
  checkSymZeroDiag fin2Ring N G &&
  checkSymZeroDiag MF.Fq.toCommRingSpec N H &&
  checkSymZeroDiag MF.Fq.toCommRingSpec N Cmat

def checkMixedPhaseCertSlice {p q N : Nat} (MF : MixedFieldSpec p q)
    (G : Mat (Fin 2) N N) (H Cmat B : Mat (Fin q) N N) (G3 : Option (Fin N × Fin N × Fin N))
    (start count : Nat) : Bool :=
  let k := N / 2
  let pairs := match G3 with | none => canonTernPairLists MF k | some _ => []
  allListBool (((combMasks N k).drop start).take count) (fun mask =>
    if hm : countBool N mask = k then
      match G3 with
      | none => checkMixedPhaseCutNoG3Pairs MF G H Cmat B pairs mask hm
      | some (ga, gb, gc) => checkMixedPhaseCutWithG3 MF G H Cmat B ga gb gc mask hm
    else false)

def checkSliceRangesCover : Nat → Nat → List (Nat × Nat) → Bool
  | len, pos, [] => decide (len ≤ pos)
  | len, pos, (s, c) :: rest => decide (s ≤ pos) && checkSliceRangesCover len (s + c) rest

def checkMixedPhaseCert {p q N : Nat} (MF : MixedFieldSpec p q)
    (G : Mat (Fin 2) N N) (H Cmat B : Mat (Fin q) N N) (G3 : Option (Fin N × Fin N × Fin N)) : Bool :=
  let k := N / 2
  let pairs := match G3 with | none => canonTernPairLists MF k | some _ => []
  checkMixedPhaseCertHeader MF G H Cmat &&
  allListBool (combMasks N k) (fun mask =>
    if hm : countBool N mask = k then
      match G3 with
      | none => checkMixedPhaseCutNoG3Pairs MF G H Cmat B pairs mask hm
      | some (ga, gb, gc) => checkMixedPhaseCutWithG3 MF G H Cmat B ga gb gc mask hm
    else false)

def IsMixedPhaseAme {p q N : Nat} (MF : MixedFieldSpec p q) (D : MixedPhaseData p q N MF) : Prop :=
  ∀ {C : Type} (UC : UnitaryCharSpec MF.Fp C) (mask : Vec Bool N) (hm : countBool N mask = N / 2)
    (xA x'A : Vec (Fin 2) (N / 2)) (yA y'A : Vec (Fin q) (N / 2)),
    (xA ≠ x'A ∨ yA ≠ y'A) →
    mixedPhaseGram D (SplitEmb.ofMask mask hm) UC xA x'A yA y'A = UC.R.zero

private theorem allFinBool_of_forall {n : Nat} {f : Nat → Bool}
    (h : ∀ i, i < n → f i = true) : allFinBool n f = true := by
  unfold allFinBool
  suffices ∀ cnt start, (∀ i, start ≤ i → i < start + cnt → f i = true) →
      allFinBool.loop f cnt start = true by
    exact this n 0 (fun i _ hi => h i (by omega))
  intro cnt
  induction cnt with
  | zero => intro start _; rfl
  | succ k ih =>
    intro start hs
    unfold allFinBool.loop
    have hst : f start = true := hs start (Nat.le_refl _) (by omega)
    rw [hst]
    exact ih (start + 1) (fun i h1 h2 => hs i (by omega) (by omega))

private theorem list_any_true {α : Type} {f : α → Bool} : ∀ {l : List α},
    l.any f = true → ∃ x ∈ l, f x = true
  | [], h => Bool.noConfusion h
  | x :: xs, h => by
    dsimp only [List.any] at h
    cases hx : f x with
    | true => exact ⟨x, List.Mem.head _, hx⟩
    | false =>
      rw [hx, Bool.false_or] at h
      obtain ⟨y, hyMem, hy⟩ := list_any_true h
      exact ⟨y, List.Mem.tail _ hyMem, hy⟩

private theorem mem_range_lt : ∀ {n k : Nat}, k ∈ List.range n → k < n := by
  intro n k hk
  exact List.mem_range.mp hk

theorem ternPairs_complete {p q : Nat} (MF : MixedFieldSpec p q) :
    ∀ (k : Nat) (xA x'A : Vec (Fin 2) k),
      ∃ bv ∈ ternPairs MF k, ∀ a : Fin k,
        bv a = (fin2Ring.add (xA a) (x'A a), MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a)))
  | 0, _, _ => ⟨Fin.elim0, List.Mem.head _, fun a => Fin.elim0 a⟩
  | k' + 1, xA, x'A => by
    let xsub : Vec (Fin 2) k' := fun i => xA ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let x'sub : Vec (Fin 2) k' := fun i => x'A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    obtain ⟨w, hwMem, hwEq⟩ := ternPairs_complete MF k' xsub x'sub
    let e0 : Fin 2 × Fin q := (⟨0, by omega⟩, MF.Fq.zero)
    let e1 : Fin 2 × Fin q := (⟨1, by omega⟩, MF.Fq.one)
    let e2 : Fin 2 × Fin q := (⟨1, by omega⟩, MF.Fq.neg MF.Fq.one)
    let u := xA ⟨k', Nat.lt_succ_self k'⟩
    let u' := x'A ⟨k', Nat.lt_succ_self k'⟩
    let targetTop : Fin 2 × Fin q :=
      (fin2Ring.add u u', MF.Fq.sub (emb2 MF u) (emb2 MF u'))
    have hMemE : targetTop ∈ [e0, e1, e2] := by
      have hu : u.val = 0 ∨ u.val = 1 := by omega
      have hu' : u'.val = 0 ∨ u'.val = 1 := by omega
      have hsubZero : MF.Fq.sub MF.Fq.zero MF.Fq.zero = MF.Fq.zero := by
        dsimp only [CommRingSpec.sub]; rw [MF.Fq.zero_add, MF.Fq.toCommRingSpec.neg_zero]
      have hsubOneOne : MF.Fq.sub MF.Fq.one MF.Fq.one = MF.Fq.zero := by
        dsimp only [CommRingSpec.sub]; rw [MF.Fq.add_comm MF.Fq.one _, MF.Fq.add_left_neg]
      have hsubOneZero : MF.Fq.sub MF.Fq.one MF.Fq.zero = MF.Fq.one := by
        dsimp only [CommRingSpec.sub]; rw [MF.Fq.toCommRingSpec.neg_zero, MF.Fq.add_comm MF.Fq.one _, MF.Fq.zero_add]
      have hsubZeroOne : MF.Fq.sub MF.Fq.zero MF.Fq.one = MF.Fq.neg MF.Fq.one := by
        dsimp only [CommRingSpec.sub]; rw [MF.Fq.zero_add]
      have emb0 : ∀ z : Fin 2, z.val = 0 → emb2 MF z = MF.Fq.zero := fun z hz => by
        dsimp only [emb2]; rw [beq_iff_eq.mpr hz]; exact if_pos rfl
      have emb1 : ∀ z : Fin 2, z.val = 1 → emb2 MF z = MF.Fq.one := fun z hz => by
        dsimp only [emb2]; rw [beq_false_of_ne (by omega)]; exact if_neg (fun h => Bool.noConfusion h)
      rcases hu with hu0 | hu1 <;> rcases hu' with hu'0 | hu'1
      · have hfst : fin2Ring.add u u' = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp only [fin2Ring]; rw [hu0, hu'0]
        have hsnd : MF.Fq.sub (emb2 MF u) (emb2 MF u') = MF.Fq.zero := by
          rw [emb0 u hu0, emb0 u' hu'0, hsubZero]
        have heq : targetTop = e0 := Prod.ext hfst hsnd
        rw [heq]; exact List.Mem.head _
      · have hfst : fin2Ring.add u u' = ⟨1, by omega⟩ := by
          apply Fin.ext; dsimp only [fin2Ring]; rw [hu0, hu'1]
        have hsnd : MF.Fq.sub (emb2 MF u) (emb2 MF u') = MF.Fq.neg MF.Fq.one := by
          rw [emb0 u hu0, emb1 u' hu'1, hsubZeroOne]
        have heq : targetTop = e2 := Prod.ext hfst hsnd
        rw [heq]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      · have hfst : fin2Ring.add u u' = ⟨1, by omega⟩ := by
          apply Fin.ext; dsimp only [fin2Ring]; rw [hu1, hu'0]
        have hsnd : MF.Fq.sub (emb2 MF u) (emb2 MF u') = MF.Fq.one := by
          rw [emb1 u hu1, emb0 u' hu'0, hsubOneZero]
        have heq : targetTop = e1 := Prod.ext hfst hsnd
        rw [heq]; exact List.Mem.tail _ (List.Mem.head _)
      · have hfst : fin2Ring.add u u' = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp only [fin2Ring]; rw [hu1, hu'1]
        have hsnd : MF.Fq.sub (emb2 MF u) (emb2 MF u') = MF.Fq.zero := by
          rw [emb1 u hu1, emb1 u' hu'1, hsubOneOne]
        have heq : targetTop = e0 := Prod.ext hfst hsnd
        rw [heq]; exact List.Mem.head _
    refine ⟨fun j => if hj : j.val < k' then w ⟨j.val, hj⟩ else targetTop, ?_, fun a => ?_⟩
    · dsimp only [ternPairs]
      exact List.mem_flatMap.mpr ⟨w, hwMem, List.mem_map.mpr ⟨targetTop, hMemE, rfl⟩⟩
    · by_cases ha : a.val < k'
      · dsimp only; rw [dif_pos ha, hwEq ⟨a.val, ha⟩]
      · have hak : a.val = k' := by have := a.isLt; omega
        dsimp only; rw [dif_neg ha]
        have haeq : a = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext hak
        rw [haeq]

theorem boolVecs_complete : ∀ (k : Nat) (v : Vec (Fin 2) k),
    ∃ w ∈ boolVecs k, ∀ a : Fin k, w a = v a
  | 0, _ => ⟨Fin.elim0, List.Mem.head _, fun a => Fin.elim0 a⟩
  | k' + 1, v => by
    let vsub : Vec (Fin 2) k' := fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    obtain ⟨w, hwMem, hwEq⟩ := boolVecs_complete k' vsub
    have htop : (v ⟨k', Nat.lt_succ_self k'⟩).val = 0 ∨ (v ⟨k', Nat.lt_succ_self k'⟩).val = 1 := by omega
    rcases htop with h0 | h1
    · refine ⟨fun j => if hj : j.val < k' then w ⟨j.val, hj⟩ else ⟨0, by omega⟩,
        List.mem_append_left _ (List.mem_map_of_mem _ hwMem), fun a => ?_⟩
      by_cases ha : a.val < k'
      · dsimp only; rw [dif_pos ha, hwEq ⟨a.val, ha⟩]
      · have hak : a.val = k' := by have := a.isLt; omega
        dsimp only; rw [dif_neg ha]
        have haeq : a = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext hak
        rw [haeq]; exact (Fin.ext h0).symm
    · refine ⟨fun j => if hj : j.val < k' then w ⟨j.val, hj⟩ else ⟨1, by omega⟩,
        List.mem_append_right _ (List.mem_map_of_mem _ hwMem), fun a => ?_⟩
      by_cases ha : a.val < k'
      · dsimp only; rw [dif_pos ha, hwEq ⟨a.val, ha⟩]
      · have hak : a.val = k' := by have := a.isLt; omega
        dsimp only; rw [dif_neg ha]
        have haeq : a = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext hak
        rw [haeq]; exact (Fin.ext h1).symm

private theorem checkSymZeroDiag_sym {α : Type} [DecidableEq α] (R : CommRingSpec α) (N : Nat)
    (M : Mat α N N) (hsym : checkSymZeroDiag R N M = true) :
    ∀ i j : Fin N, M i j = M j i := by
  intro i j
  have hi := allFinBool_sound hsym i.val i.isLt
  rw [dif_pos i.isLt] at hi
  have hj := allFinBool_sound (boolAndR hi) j.val j.isLt
  rw [dif_pos j.isLt] at hj
  have hij := beq_iff_eq.mp hj
  have hieq : (⟨i.val, i.isLt⟩ : Fin N) = i := Fin.ext rfl
  have hjeq : (⟨j.val, j.isLt⟩ : Fin N) = j := Fin.ext rfl
  rw [hieq, hjeq] at hij
  exact hij

private theorem rref_matrix_sound {q m k : Nat} (Fq : FieldSpec (Fin q))
    (R : Mat (Fin q) m m) (C_TA : Mat (Fin q) m k)
    (hrref : checkCutRrefMatrix Fq R C_TA = true) :
    ∃ hkm : k ≤ m,
      matMul Fq.toCommRingSpec (fun (a : Fin k) (t : Fin m) => R ⟨a.val, Nat.lt_of_lt_of_le a.isLt hkm⟩ t) C_TA =
        matId Fq.toCommRingSpec k ∧
      (∀ (t : Fin m) (a : Fin k), k ≤ t.val →
        Fq.finSum m (fun i => Fq.mul (R t i) (C_TA i a)) = Fq.zero) := by
  have hkm : k ≤ m := of_decide_eq_true (boolAndL hrref)
  have hall := allFinBool_sound (boolAndR hrref)
  refine ⟨hkm, ?_, ?_⟩
  · funext a b
    dsimp only [matMul]
    have ht := hall a.val (Nat.lt_of_lt_of_le a.isLt hkm)
    dsimp only at ht; rw [dif_pos (Nat.lt_of_lt_of_le a.isLt hkm)] at ht
    have ha := allFinBool_sound ht b.val b.isLt
    rw [dif_pos b.isLt, if_pos a.isLt] at ha
    have heq := beq_iff_eq.mp ha
    have hbe : (⟨b.val, b.isLt⟩ : Fin k) = b := Fin.ext rfl
    rw [hbe] at heq
    by_cases hab : a.val = b.val
    · have hb1 : (a.val == b.val) = true := beq_iff_eq.mpr hab
      rw [hb1, if_pos rfl] at heq
      dsimp only [matId]; rw [if_pos hab]; exact heq
    · have hb0 : (a.val == b.val) = false := beq_false_of_ne hab
      rw [hb0, if_neg (fun h => Bool.noConfusion h)] at heq
      dsimp only [matId]; rw [if_neg hab]; exact heq
  · intro t a hkt
    have ht := hall t.val t.isLt
    dsimp only at ht; rw [dif_pos t.isLt] at ht
    have ha := allFinBool_sound ht a.val a.isLt
    rw [dif_pos a.isLt, if_neg (by omega)] at ha
    have heq := beq_iff_eq.mp ha
    have hte : (⟨t.val, t.isLt⟩ : Fin m) = t := Fin.ext rfl
    have hae : (⟨a.val, a.isLt⟩ : Fin k) = a := Fin.ext rfl
    rw [hte, hae] at heq
    exact heq

private theorem rref_solve_alpha {q m k : Nat} (Fq : FieldSpec (Fin q))
    (R : Mat (Fin q) m m) (C_TA : Mat (Fin q) m k) (hkm : k ≤ m)
    (hLeftInv : matMul Fq.toCommRingSpec
      (fun (a : Fin k) (t : Fin m) => R ⟨a.val, Nat.lt_of_lt_of_le a.isLt hkm⟩ t) C_TA =
      matId Fq.toCommRingSpec k)
    (hNull : ∀ (t : Fin m) (a : Fin k), k ≤ t.val →
      Fq.finSum m (fun i => Fq.mul (R t i) (C_TA i a)) = Fq.zero)
    (α : Vec (Fin q) k) (rhs : Vec (Fin q) m)
    (hrEq : ∀ t : Fin m, Fq.finSum k (fun a => Fq.mul (C_TA t a) (α a)) = rhs t) :
    (∀ (u : Nat) (hu : k + u < m),
      Fq.finSum m (fun t => Fq.mul (R ⟨k + u, hu⟩ t) (rhs t)) = Fq.zero) ∧
    (∀ a : Fin k, α a = Fq.finSum m (fun t => Fq.mul (R ⟨a.val, Nat.lt_of_lt_of_le a.isLt hkm⟩ t) (rhs t))) := by
  have hMulRow : ∀ t0 : Fin m,
      Fq.finSum m (fun t => Fq.mul (R t0 t) (rhs t)) =
      Fq.finSum k (fun a => Fq.mul (Fq.finSum m (fun t => Fq.mul (R t0 t) (C_TA t a))) (α a)) := by
    intro t0
    calc Fq.finSum m (fun t => Fq.mul (R t0 t) (rhs t))
      _ = Fq.finSum m (fun t => Fq.mul (R t0 t) (Fq.finSum k (fun a => Fq.mul (C_TA t a) (α a)))) :=
        Fq.finSum_ext (fun t => by rw [hrEq t])
      _ = Fq.finSum m (fun t => Fq.finSum k (fun a => Fq.mul (R t0 t) (Fq.mul (C_TA t a) (α a)))) :=
        Fq.finSum_ext (fun t => Fq.finSum_mul_left k _ _)
      _ = Fq.finSum k (fun a => Fq.finSum m (fun t => Fq.mul (Fq.mul (R t0 t) (C_TA t a)) (α a))) := by
        rw [Fq.finSum_swap]
        apply Fq.finSum_ext; intro a; apply Fq.finSum_ext; intro t
        exact (Fq.mul_assoc _ _ _).symm
      _ = Fq.finSum k (fun a => Fq.mul (Fq.finSum m (fun t => Fq.mul (R t0 t) (C_TA t a))) (α a)) :=
        Fq.finSum_ext (fun a => (Fq.finSum_mul_right m _ _).symm)
  constructor
  · intro u hu
    rw [hMulRow ⟨k + u, hu⟩]
    rw [Fq.finSum_ext (fun a => by rw [hNull ⟨k + u, hu⟩ a (by dsimp only; omega), Fq.zero_mul]), Fq.finSum_zero_fn]
  · intro a
    rw [hMulRow ⟨a.val, Nat.lt_of_lt_of_le a.isLt hkm⟩]
    symm
    apply Fq.finSum_single a
    · have hid := congrFun (congrFun hLeftInv a) a
      dsimp only [matMul, matId] at hid
      rw [if_pos rfl] at hid
      rw [hid, Fq.one_mul]
    · intro b hne
      have hid := congrFun (congrFun hLeftInv a) b
      dsimp only [matMul, matId] at hid
      have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h.symm)
      rw [if_neg hne'] at hid
      rw [hid, Fq.zero_mul]

private theorem vecToListAux_length {α : Type} (n : Nat) (g : Fin n → α) :
    ∀ (fuel idx : Nat), idx + fuel ≤ n → (vecToListAux n g fuel idx).length = fuel
  | 0, _, _ => rfl
  | fuel + 1, idx, h => by
    unfold vecToListAux
    rw [dif_pos (by omega), List.length_cons, vecToListAux_length n g fuel (idx + 1) (by omega)]

private theorem vecToListAux_getD {α : Type} (n : Nat) (g : Fin n → α) (defv : α) :
    ∀ (fuel idx j : Nat), j < fuel → ∀ (hjn : idx + j < n),
      (vecToListAux n g fuel idx).getD j defv = g ⟨idx + j, hjn⟩
  | 0, _, j, hj, _ => absurd hj (Nat.not_lt_zero j)
  | fuel + 1, idx, 0, _, hjn => by
    unfold vecToListAux
    have hi : idx < n := by omega
    rw [dif_pos hi]
    rfl
  | fuel + 1, idx, j + 1, hj, hjn => by
    unfold vecToListAux
    have hi : idx < n := by omega
    rw [dif_pos hi]
    have hstep : (g ⟨idx, hi⟩ :: vecToListAux n g fuel (idx + 1)).getD (j + 1) defv =
        (vecToListAux n g fuel (idx + 1)).getD j defv := rfl
    have hidx : idx + 1 + j < n := by omega
    have hfin : (⟨idx + 1 + j, hidx⟩ : Fin n) = ⟨idx + (j + 1), hjn⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hstep, vecToListAux_getD n g defv fuel (idx + 1) j (Nat.lt_of_succ_lt_succ hj) hidx, hfin]

private theorem list_getD_getElem {α : Type} (da : α) :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length), xs.getD i da = xs[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => list_getD_getElem da xs i (by simp at hi; omega)

private theorem list_getD_map {α β : Type} (f : α → β) (da : α) (db : β) :
    ∀ (xs : List α) (i : Nat), i < xs.length → (xs.map f).getD i db = f (xs.getD i da)
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => list_getD_map f da db xs i (by simp at hi; omega)

private theorem list_all_getD {α : Type} (p : α → Bool) (da : α) :
    ∀ (xs : List α), xs.all p = true → ∀ i, i < xs.length → p (xs.getD i da) = true
  | [], _, _, hi => by simp at hi
  | _ :: _, hall, 0, _ => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact hall.1
  | _ :: xs, hall, i + 1, hi => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact list_all_getD p da xs hall.2 i (by simp at hi; omega)

private theorem list_getD_drop {α : Type} (da : α) :
    ∀ (k i : Nat) (xs : List α), (xs.drop k).getD i da = xs.getD (k + i) da
  | 0, i, xs => by simp
  | _ + 1, i, [] => by simp [List.getD]
  | k' + 1, i, _ :: xs => by
    dsimp only [List.drop]
    rw [list_getD_drop da k' i xs]
    have hEq : k' + 1 + i = k' + i + 1 := by omega
    rw [hEq]
    rfl

private theorem list_getD_take {α : Type} (da : α) :
    ∀ (k i : Nat) (xs : List α), i < k → (xs.take k).getD i da = xs.getD i da
  | 0, _, _, hik => absurd hik (Nat.not_lt_zero _)
  | _ + 1, _, [], _ => by simp [List.getD]
  | _ + 1, 0, _ :: _, _ => rfl
  | k' + 1, i + 1, _ :: xs, hik => list_getD_take da k' i xs (Nat.lt_of_succ_lt_succ hik)

private theorem finSum_succ_first {α : Type} (R : CommRingSpec α) :
    ∀ (n : Nat) (f : Fin (n + 1) → α),
      R.finSum (n + 1) f = R.add (f ⟨0, Nat.zero_lt_succ n⟩) (R.finSum n (fun i => f i.succ))
  | 0, f => by
    dsimp only [CommRingSpec.finSum]
    rw [R.zero_add, R.add_comm, R.zero_add]
  | n' + 1, f => by
    change R.add (R.finSum (n' + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                 (f ⟨n' + 1, Nat.lt_succ_self (n' + 1)⟩) = _
    rw [finSum_succ_first R n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), R.add_assoc]
    rfl

private theorem dotList_eq_finSum {α : Type} [DecidableEq α] (R : CommRingSpec α) (da : α) :
    ∀ (n : Nat) (xs ys : List α), xs.length = n → ys.length = n →
      dotList R xs ys = R.finSum n (fun i => R.mul (xs.getD i.val da) (ys.getD i.val da))
  | 0, [], [], _, _ => rfl
  | 0, _ :: _, _, hx, _ => by simp at hx
  | 0, [], _ :: _, _, hy => by simp at hy
  | n' + 1, x :: xs, y :: ys, hx, hy => by
    dsimp only [dotList]
    have ih := dotList_eq_finSum R da n' xs ys (by simp at hx; exact hx) (by simp at hy; exact hy)
    have hSplit :
        R.add (R.mul x y) (R.finSum n' (fun i => R.mul (xs.getD i.val da) (ys.getD i.val da))) =
        R.finSum (n' + 1) (fun i => R.mul ((x :: xs).getD i.val da) ((y :: ys).getD i.val da)) :=
      (finSum_succ_first R n' (fun i => R.mul ((x :: xs).getD i.val da) ((y :: ys).getD i.val da))).symm
    by_cases hx0 : x = R.zero
    · have hc : (x == R.zero || y == R.zero) = true := by rw [beq_iff_eq.mpr hx0]; rfl
      rw [if_pos hc, ih, ← hSplit, hx0, R.zero_mul, R.zero_add]
    · by_cases hy0 : y = R.zero
      · have hc : (x == R.zero || y == R.zero) = true := by
          rw [beq_false_of_ne hx0, beq_iff_eq.mpr hy0]; rfl
        rw [if_pos hc, ih, ← hSplit, hy0, R.mul_zero, R.zero_add]
      · have hc : (x == R.zero || y == R.zero) = false := by
          rw [beq_false_of_ne hx0, beq_false_of_ne hy0]; rfl
        rw [if_neg (by rw [hc]; exact Bool.noConfusion), ih, ← hSplit]
  | _ + 1, [], _, hx, _ => by simp at hx
  | _ + 1, _, [], _, hy => by simp at hy

private theorem checkCutRrefCols_sound {q : Nat} (Fq : FieldSpec (Fin q)) (k t : Nat) (rowR : List (Fin q)) :
    ∀ (baseA : Nat) (cols : List (List (Fin q))),
      checkCutRrefCols Fq k t rowR baseA cols = true →
      ∀ (off : Nat) (_ : off < cols.length),
        dotList Fq.toCommRingSpec rowR (cols.getD off []) =
          if t < k then (if t == baseA + off then Fq.one else Fq.zero) else Fq.zero
  | _, [], _, _, hlt => by simp at hlt
  | baseA, colC :: cols, hchk, 0, _ => by
    dsimp only [checkCutRrefCols] at hchk
    exact beq_iff_eq.mp (boolAndL hchk)
  | baseA, _ :: cols, hchk, off + 1, hlt => by
    dsimp only [checkCutRrefCols] at hchk
    have ih := checkCutRrefCols_sound Fq k t rowR (baseA + 1) cols (boolAndR hchk) off (by simp at hlt; omega)
    have hEq : baseA + 1 + off = baseA + (off + 1) := by omega
    rw [hEq] at ih
    exact ih

private theorem checkCutRrefRows_sound {q : Nat} (Fq : FieldSpec (Fin q)) (k : Nat)
    (cTA_cols : List (List (Fin q))) :
    ∀ (baseT : Nat) (rows : List (List (Fin q))),
      checkCutRrefRows Fq k cTA_cols baseT rows = true →
      ∀ (tOff : Nat) (_ : tOff < rows.length) (a : Nat) (_ : a < cTA_cols.length),
        dotList Fq.toCommRingSpec (rows.getD tOff []) (cTA_cols.getD a []) =
          if baseT + tOff < k then (if baseT + tOff == a then Fq.one else Fq.zero) else Fq.zero
  | _, [], _, _, hlt, _, _ => by simp at hlt
  | baseT, rowR :: _, hchk, 0, _, a, ha => by
    dsimp only [checkCutRrefRows] at hchk
    have h0 := checkCutRrefCols_sound Fq k baseT rowR 0 cTA_cols (boolAndL hchk) a ha
    simpa using h0
  | baseT, _ :: rows, hchk, tOff + 1, ht, a, ha => by
    dsimp only [checkCutRrefRows] at hchk
    have ih := checkCutRrefRows_sound Fq k cTA_cols (baseT + 1) rows (boolAndR hchk) tOff (by simp at ht; omega) a ha
    have hEq : baseT + 1 + tOff = baseT + (tOff + 1) := by omega
    rw [hEq] at ih
    exact ih

private theorem checkCutRrefList_sound {q m k : Nat} (Fq : FieldSpec (Fin q))
    (R_L cTA_cols : List (List (Fin q))) (C_TA : Mat (Fin q) m k)
    (hcLen : cTA_cols.length = k)
    (hcColLen : ∀ (a : Nat), a < k → (cTA_cols.getD a []).length = m)
    (hcEntry : ∀ (a : Fin k) (t : Fin m), (cTA_cols.getD a.val []).getD t.val Fq.zero = C_TA t a)
    (hchk : checkCutRrefList Fq m k R_L cTA_cols = true) :
    ∃ hkm : k ≤ m,
      let R : Mat (Fin q) m m := fun r c => (R_L.getD r.val []).getD c.val Fq.zero
      R_L.length = m ∧
      (∀ (r : Nat), r < m → (R_L.getD r []).length = m) ∧
      matMul Fq.toCommRingSpec (fun (a : Fin k) (t : Fin m) => R ⟨a.val, Nat.lt_of_lt_of_le a.isLt hkm⟩ t) C_TA =
        matId Fq.toCommRingSpec k ∧
      (∀ (t : Fin m) (a : Fin k), k ≤ t.val →
        Fq.finSum m (fun i => Fq.mul (R t i) (C_TA i a)) = Fq.zero) := by
  dsimp only [checkCutRrefList] at hchk
  have h1 := boolAndL hchk
  have hRows := boolAndR hchk
  have h11 := boolAndL h1
  have hAllLen := boolAndR h1
  have hkm : k ≤ m := of_decide_eq_true (boolAndL h11)
  have hRLen : R_L.length = m := beq_iff_eq.mp (boolAndR h11)
  have hRowLen : ∀ (r : Nat), r < m → (R_L.getD r []).length = m := by
    intro r hr
    exact beq_iff_eq.mp (list_all_getD (fun row => row.length == m) [] R_L hAllLen r (hRLen.symm ▸ hr))
  refine ⟨hkm, hRLen, hRowLen, ?_, ?_⟩
  · funext a b
    dsimp only [matMul, matId]
    have hDot := checkCutRrefRows_sound Fq k cTA_cols 0 R_L hRows a.val (by omega) b.val (by omega)
    simp only [Nat.zero_add] at hDot
    have hDotSum : dotList Fq.toCommRingSpec (R_L.getD a.val []) (cTA_cols.getD b.val []) =
        Fq.finSum m (fun i => Fq.mul ((R_L.getD a.val []).getD i.val Fq.zero) (C_TA i b)) := by
      rw [dotList_eq_finSum Fq.toCommRingSpec Fq.zero m _ _ (hRowLen a.val (by omega)) (hcColLen b.val b.isLt)]
      exact Fq.finSum_ext (fun i => by rw [hcEntry b i])
    rw [hDotSum] at hDot
    rw [if_pos a.isLt] at hDot
    by_cases hab : a.val = b.val
    · have hb : (a.val == b.val) = true := beq_iff_eq.mpr hab
      rw [hb, if_pos rfl] at hDot
      rw [if_pos hab]; exact hDot
    · have hb : (a.val == b.val) = false := beq_false_of_ne hab
      rw [hb, if_neg (fun h => Bool.noConfusion h)] at hDot
      rw [if_neg hab]; exact hDot
  · intro t a hkt
    have hDot := checkCutRrefRows_sound Fq k cTA_cols 0 R_L hRows t.val (by omega) a.val (by omega)
    simp only [Nat.zero_add] at hDot
    have hDotSum : dotList Fq.toCommRingSpec (R_L.getD t.val []) (cTA_cols.getD a.val []) =
        Fq.finSum m (fun i => Fq.mul ((R_L.getD t.val []).getD i.val Fq.zero) (C_TA i a)) := by
      rw [dotList_eq_finSum Fq.toCommRingSpec Fq.zero m _ _ (hRowLen t.val t.isLt) (hcColLen a.val a.isLt)]
      exact Fq.finSum_ext (fun i => by rw [hcEntry a i])
    rw [hDotSum] at hDot
    rw [if_neg (by omega)] at hDot
    exact hDot

private theorem ternPairLists_complete {p q : Nat} (MF : MixedFieldSpec p q) :
    ∀ (k : Nat) (xA x'A : Vec (Fin 2) k),
      ∃ pr ∈ ternPairLists MF k,
        pr.1.length = k ∧ pr.2.length = k ∧
        (∀ a : Fin k, pr.1.getD a.val ⟨0, by omega⟩ = fin2Ring.add (xA a) (x'A a)) ∧
        (∀ a : Fin k, pr.2.getD a.val MF.Fq.zero = MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a)))
  | 0, _, _ => ⟨([], []), List.Mem.head _, rfl, rfl, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | k' + 1, xA, x'A => by
    let xsub : Vec (Fin 2) k' := fun i => xA i.succ
    let x'sub : Vec (Fin 2) k' := fun i => x'A i.succ
    obtain ⟨w, hwMem, hwLen1, hwLen2, hw1, hw2⟩ := ternPairLists_complete MF k' xsub x'sub
    let e0 : Fin 2 := ⟨0, by omega⟩
    let e1 : Fin 2 := ⟨1, by omega⟩
    let zq : Fin q := MF.Fq.zero
    let oq : Fin q := MF.Fq.one
    let nq : Fin q := MF.Fq.neg MF.Fq.one
    let u := xA ⟨0, Nat.zero_lt_succ k'⟩
    let u' := x'A ⟨0, Nat.zero_lt_succ k'⟩
    have hu : u.val = 0 ∨ u.val = 1 := by omega
    have hu' : u'.val = 0 ∨ u'.val = 1 := by omega
    have hsubZero : MF.Fq.sub MF.Fq.zero MF.Fq.zero = MF.Fq.zero := by
      dsimp only [CommRingSpec.sub]; rw [MF.Fq.zero_add, MF.Fq.toCommRingSpec.neg_zero]
    have hsubOneOne : MF.Fq.sub MF.Fq.one MF.Fq.one = MF.Fq.zero := by
      dsimp only [CommRingSpec.sub]; rw [MF.Fq.add_comm MF.Fq.one _, MF.Fq.add_left_neg]
    have hsubOneZero : MF.Fq.sub MF.Fq.one MF.Fq.zero = MF.Fq.one := by
      dsimp only [CommRingSpec.sub]; rw [MF.Fq.toCommRingSpec.neg_zero, MF.Fq.add_comm MF.Fq.one _, MF.Fq.zero_add]
    have hsubZeroOne : MF.Fq.sub MF.Fq.zero MF.Fq.one = MF.Fq.neg MF.Fq.one := by
      dsimp only [CommRingSpec.sub]; rw [MF.Fq.zero_add]
    have emb0 : ∀ z : Fin 2, z.val = 0 → emb2 MF z = MF.Fq.zero := fun z hz => by
      dsimp only [emb2]; rw [beq_iff_eq.mpr hz]; exact if_pos rfl
    have emb1 : ∀ z : Fin 2, z.val = 1 → emb2 MF z = MF.Fq.one := fun z hz => by
      dsimp only [emb2]; rw [beq_false_of_ne (by omega)]; exact if_neg (fun h => Bool.noConfusion h)
    let cands : List (List (Fin 2) × List (Fin q)) :=
      [(e0 :: w.1, zq :: w.2), (e1 :: w.1, oq :: w.2), (e1 :: w.1, nq :: w.2)]
    have finish : ∀ (h1 : Fin 2) (h2 : Fin q),
        (h1 :: w.1, h2 :: w.2) ∈ cands →
        h1 = fin2Ring.add u u' →
        h2 = MF.Fq.sub (emb2 MF u) (emb2 MF u') →
        ∃ pr ∈ ternPairLists MF (k' + 1),
          pr.1.length = k' + 1 ∧ pr.2.length = k' + 1 ∧
          (∀ a : Fin (k' + 1), pr.1.getD a.val ⟨0, by omega⟩ = fin2Ring.add (xA a) (x'A a)) ∧
          (∀ a : Fin (k' + 1), pr.2.getD a.val MF.Fq.zero = MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))) := by
      intro h1 h2 hMemC hh1 hh2
      refine ⟨(h1 :: w.1, h2 :: w.2), ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [ternPairLists]
        exact List.mem_flatMap.mpr ⟨w, hwMem, hMemC⟩
      · simp [hwLen1]
      · simp [hwLen2]
      · intro a
        rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
        · have haeq : a = ⟨0, Nat.zero_lt_succ k'⟩ := Fin.ext ha0
          rw [haeq]; exact hh1
        · let a' : Fin k' := ⟨a.val - 1, by omega⟩
          have haeq : a = a'.succ := Fin.ext (by dsimp only [Fin.succ, a']; omega)
          rw [haeq]; exact hw1 a'
      · intro a
        rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
        · have haeq : a = ⟨0, Nat.zero_lt_succ k'⟩ := Fin.ext ha0
          rw [haeq]; exact hh2
        · let a' : Fin k' := ⟨a.val - 1, by omega⟩
          have haeq : a = a'.succ := Fin.ext (by dsimp only [Fin.succ, a']; omega)
          rw [haeq]; exact hw2 a'
    rcases hu with hu0 | hu1 <;> rcases hu' with hu'0 | hu'1
    · exact finish e0 zq (List.Mem.head _)
        (Fin.ext (by dsimp only [fin2Ring, e0]; rw [hu0, hu'0]))
        (by rw [emb0 u hu0, emb0 u' hu'0, hsubZero])
    · exact finish e1 nq (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
        (Fin.ext (by dsimp only [fin2Ring, e1]; rw [hu0, hu'1]))
        (by rw [emb0 u hu0, emb1 u' hu'1, hsubZeroOne])
    · exact finish e1 oq (List.Mem.tail _ (List.Mem.head _))
        (Fin.ext (by dsimp only [fin2Ring, e1]; rw [hu1, hu'0]))
        (by rw [emb1 u hu1, emb0 u' hu'0, hsubOneZero])
    · exact finish e0 zq (List.Mem.head _)
        (Fin.ext (by dsimp only [fin2Ring, e0]; rw [hu1, hu'1]))
        (by rw [emb1 u hu1, emb1 u' hu'1, hsubOneOne])

private theorem canonTernPairLists_complete {p q : Nat} (MF : MixedFieldSpec p q) :
    ∀ (k : Nat) (xA x'A : Vec (Fin 2) k), xA ≠ x'A →
      ∃ (sgn : Bool) (pr : List (Fin 2) × List (Fin q)),
        pr ∈ canonTernPairLists MF k ∧
        pr.1.length = k ∧ pr.2.length = k ∧
        (∀ a : Fin k, pr.1.getD a.val ⟨0, by omega⟩ = fin2Ring.add (xA a) (x'A a)) ∧
        (∀ a : Fin k, pr.2.getD a.val MF.Fq.zero =
          if sgn then MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))
          else MF.Fq.neg (MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))))
  | 0, xA, x'A, hne => by
    exfalso; exact hne (funext (fun a => Fin.elim0 a))
  | k' + 1, xA, x'A, hne => by
    let xsub : Vec (Fin 2) k' := fun i => xA i.succ
    let x'sub : Vec (Fin 2) k' := fun i => x'A i.succ
    let e0 : Fin 2 := ⟨0, by omega⟩
    let e1 : Fin 2 := ⟨1, by omega⟩
    let zq : Fin q := MF.Fq.zero
    let oq : Fin q := MF.Fq.one
    let u := xA ⟨0, Nat.zero_lt_succ k'⟩
    let u' := x'A ⟨0, Nat.zero_lt_succ k'⟩
    have hu : u.val = 0 ∨ u.val = 1 := by omega
    have hu' : u'.val = 0 ∨ u'.val = 1 := by omega
    have emb0 : ∀ z : Fin 2, z.val = 0 → emb2 MF z = MF.Fq.zero := fun z hz => by
      dsimp only [emb2]; rw [beq_iff_eq.mpr hz]; exact if_pos rfl
    have emb1 : ∀ z : Fin 2, z.val = 1 → emb2 MF z = MF.Fq.one := fun z hz => by
      dsimp only [emb2]; rw [beq_false_of_ne (by omega)]; exact if_neg (fun h => Bool.noConfusion h)
    have hsubZero : MF.Fq.sub MF.Fq.zero MF.Fq.zero = MF.Fq.zero := by
      dsimp only [CommRingSpec.sub]; rw [MF.Fq.zero_add, MF.Fq.toCommRingSpec.neg_zero]
    have hsubOneOne : MF.Fq.sub MF.Fq.one MF.Fq.one = MF.Fq.zero := by
      dsimp only [CommRingSpec.sub]; rw [MF.Fq.add_comm MF.Fq.one _, MF.Fq.add_left_neg]
    have hsubOneZero : MF.Fq.sub MF.Fq.one MF.Fq.zero = MF.Fq.one := by
      dsimp only [CommRingSpec.sub]; rw [MF.Fq.toCommRingSpec.neg_zero, MF.Fq.add_comm MF.Fq.one _, MF.Fq.zero_add]
    have hsubZeroOne : MF.Fq.sub MF.Fq.zero MF.Fq.one = MF.Fq.neg MF.Fq.one := by
      dsimp only [CommRingSpec.sub]; rw [MF.Fq.zero_add]
    have hnegSub : ∀ x y : Fin q, MF.Fq.sub y x = MF.Fq.neg (MF.Fq.sub x y) := fun x y => by
      dsimp only [CommRingSpec.sub]
      rw [MF.Fq.toCommRingSpec.neg_add, MF.Fq.toCommRingSpec.neg_neg, MF.Fq.add_comm]
    by_cases huEq : u = u'
    · have hsubNe : xsub ≠ x'sub := by
        intro hEqSub
        apply hne; funext a
        rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
        · have ha0' : a = ⟨0, Nat.zero_lt_succ k'⟩ := Fin.ext ha0
          rw [ha0']; exact huEq
        · let a' : Fin k' := ⟨a.val - 1, by omega⟩
          have haeq : a = a'.succ := Fin.ext (by dsimp only [Fin.succ, a']; omega)
          rw [haeq]; exact congrFun hEqSub a'
      obtain ⟨sgn, w, hwMem, hwLen1, hwLen2, hw1, hw2⟩ := canonTernPairLists_complete MF k' xsub x'sub hsubNe
      refine ⟨sgn, (e0 :: w.1, zq :: w.2), ?_, by simp [hwLen1], by simp [hwLen2], ?_, ?_⟩
      · dsimp only [canonTernPairLists]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨w, hwMem, rfl⟩)
      · intro a
        rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
        · have haeq : a = ⟨0, Nat.zero_lt_succ k'⟩ := Fin.ext ha0
          rw [haeq]
          rcases hu with h0 | h1
          · have h0' : u'.val = 0 := by rw [← huEq]; exact h0
            exact Fin.ext (by dsimp only [fin2Ring, e0]; change 0 = (u.val + u'.val) % 2; rw [h0, h0'])
          · have h1' : u'.val = 1 := by rw [← huEq]; exact h1
            exact Fin.ext (by dsimp only [fin2Ring, e0]; change 0 = (u.val + u'.val) % 2; rw [h1, h1'])
        · let a' : Fin k' := ⟨a.val - 1, by omega⟩
          have haeq : a = a'.succ := Fin.ext (by dsimp only [Fin.succ, a']; omega)
          rw [haeq]; exact hw1 a'
      · intro a
        rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
        · have haeq : a = ⟨0, Nat.zero_lt_succ k'⟩ := Fin.ext ha0
          rw [haeq]
          have heq0 : MF.Fq.sub (emb2 MF u) (emb2 MF u') = MF.Fq.zero := by
            rcases hu with h0 | h1
            · rw [emb0 u h0, emb0 u' (by rw [← huEq]; exact h0), hsubZero]
            · rw [emb1 u h1, emb1 u' (by rw [← huEq]; exact h1), hsubOneOne]
          cases sgn
          · simp only [Bool.false_eq_true, if_neg Bool.false_ne_true]
            change zq = MF.Fq.neg (MF.Fq.sub (emb2 MF u) (emb2 MF u'))
            rw [heq0, MF.Fq.toCommRingSpec.neg_zero]
          · simp only [if_pos rfl]
            exact heq0.symm
        · let a' : Fin k' := ⟨a.val - 1, by omega⟩
          have haeq : a = a'.succ := Fin.ext (by dsimp only [Fin.succ, a']; omega)
          rw [haeq]; exact hw2 a'
    · rcases hu with hu0 | hu1 <;> rcases hu' with hu'0 | hu'1
      · exfalso; exact huEq (Fin.ext (by omega))
      · obtain ⟨w, hwMem, hwLen1, hwLen2, hw1, hw2⟩ := ternPairLists_complete MF k' x'sub xsub
        refine ⟨false, (e1 :: w.1, oq :: w.2), ?_, by simp [hwLen1], by simp [hwLen2], ?_, ?_⟩
        · dsimp only [canonTernPairLists]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨w, hwMem, rfl⟩)
        · intro a
          rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
          · have haeq : a = ⟨0, Nat.zero_lt_succ k'⟩ := Fin.ext ha0
            rw [haeq]
            exact Fin.ext (by dsimp only [fin2Ring, e1]; change 1 = (u.val + u'.val) % 2; rw [hu0, hu'1])
          · let a' : Fin k' := ⟨a.val - 1, by omega⟩
            have haeq : a = a'.succ := Fin.ext (by dsimp only [Fin.succ, a']; omega)
            have hstep : (e1 :: w.1).getD a'.succ.val ⟨0, by omega⟩ = w.1.getD a'.val ⟨0, by omega⟩ := rfl
            rw [haeq]; dsimp only; rw [hstep, hw1 a', fin2Ring.add_comm]
        · intro a
          simp only [Bool.false_eq_true, if_neg Bool.false_ne_true]
          rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
          · have haeq : a = ⟨0, Nat.zero_lt_succ k'⟩ := Fin.ext ha0
            rw [haeq]
            change oq = MF.Fq.neg (MF.Fq.sub (emb2 MF u) (emb2 MF u'))
            rw [emb0 u hu0, emb1 u' hu'1, hsubZeroOne, MF.Fq.toCommRingSpec.neg_neg]
          · let a' : Fin k' := ⟨a.val - 1, by omega⟩
            have haeq : a = a'.succ := Fin.ext (by dsimp only [Fin.succ, a']; omega)
            have hstep : (oq :: w.2).getD a'.succ.val MF.Fq.zero = w.2.getD a'.val MF.Fq.zero := rfl
            rw [haeq, hstep, hw2 a', hnegSub]; rfl
      · obtain ⟨w, hwMem, hwLen1, hwLen2, hw1, hw2⟩ := ternPairLists_complete MF k' xsub x'sub
        refine ⟨true, (e1 :: w.1, oq :: w.2), ?_, by simp [hwLen1], by simp [hwLen2], ?_, ?_⟩
        · dsimp only [canonTernPairLists]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨w, hwMem, rfl⟩)
        · intro a
          rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
          · have haeq : a = ⟨0, Nat.zero_lt_succ k'⟩ := Fin.ext ha0
            rw [haeq]
            exact Fin.ext (by dsimp only [fin2Ring, e1]; change 1 = (u.val + u'.val) % 2; rw [hu1, hu'0])
          · let a' : Fin k' := ⟨a.val - 1, by omega⟩
            have haeq : a = a'.succ := Fin.ext (by dsimp only [Fin.succ, a']; omega)
            rw [haeq]; exact hw1 a'
        · intro a
          simp only [if_pos rfl]
          rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
          · have haeq : a = ⟨0, Nat.zero_lt_succ k'⟩ := Fin.ext ha0
            rw [haeq]
            change oq = MF.Fq.sub (emb2 MF u) (emb2 MF u')
            rw [emb1 u hu1, emb0 u' hu'0, hsubOneZero]
          · let a' : Fin k' := ⟨a.val - 1, by omega⟩
            have haeq : a = a'.succ := Fin.ext (by dsimp only [Fin.succ, a']; omega)
            rw [haeq]; exact hw2 a'
      · exfalso; exact huEq (Fin.ext (by omega))

private theorem anyRowTriple_sound {p q : Nat} (MF : MixedFieldSpec p q)
    (βAbsL : List (Fin 2)) (βL δL : List (Fin q)) :
    ∀ (gs : List (List (Fin 2))) (hs bs : List (List (Fin q))),
      gs.length = hs.length → hs.length = bs.length →
      anyRowTriple MF βAbsL βL δL gs hs bs = true →
      ∃ i : Nat, ∃ _ : i < gs.length,
        (dotList fin2Ring (gs.getD i []) βAbsL).val = 1 ∧
        MF.tr (MF.Fq.add (dotList MF.Fq.toCommRingSpec (hs.getD i []) βL)
                         (dotList MF.Fq.toCommRingSpec (bs.getD i []) δL)) = MF.Fp.zero
  | [], _, _, _, _, h => by simp [anyRowTriple] at h
  | _ :: _, [], _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2, _ => by simp at h2
  | g :: gs, h :: hs, b :: bs, h1, h2, hchk => by
    dsimp only [anyRowTriple] at hchk
    split at hchk
    · rename_i hcond
      refine ⟨0, Nat.zero_lt_succ _, beq_iff_eq.mp (boolAndL hcond), beq_iff_eq.mp (boolAndR hcond)⟩
    · have ih := anyRowTriple_sound MF βAbsL βL δL gs hs bs
        (by simp at h1; exact h1) (by simp at h2; exact h2) hchk
      obtain ⟨i', hi', hSig, hTr⟩ := ih
      exact ⟨i' + 1, Nat.succ_lt_succ hi', hSig, hTr⟩

private theorem checkMixedPhaseCutNoG3Pairs_sound {p q N k : Nat} {MF : MixedFieldSpec p q}
    (D : MixedPhaseData p q N MF) (hG3 : D.G3 = none)
    (pairs : List (List (Fin 2) × List (Fin q)))
    (hPairs : ∀ xA x'A : Vec (Fin 2) k, xA ≠ x'A →
      ∃ (sgn : Bool) (pr : List (Fin 2) × List (Fin q)),
        pr ∈ pairs ∧
        pr.1.length = k ∧ pr.2.length = k ∧
        (∀ a : Fin k, pr.1.getD a.val ⟨0, by omega⟩ = fin2Ring.add (xA a) (x'A a)) ∧
        (∀ a : Fin k, pr.2.getD a.val MF.Fq.zero =
          if sgn then MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))
          else MF.Fq.neg (MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a)))))
    (mask : Vec Bool N) (hm : countBool N mask = k)
    (hcut : checkMixedPhaseCutNoG3Pairs MF D.G D.H D.Cmat D.B pairs mask hm = true)
    {C : Type} (UC : UnitaryCharSpec MF.Fp C)
    (xA x'A : Vec (Fin 2) k) (yA y'A : Vec (Fin q) k)
    (hne : xA ≠ x'A ∨ yA ≠ y'A) :
    mixedPhaseGram D (SplitEmb.ofMask mask hm) UC xA x'A yA y'A = UC.R.zero := by
  dsimp only [checkMixedPhaseCutNoG3Pairs] at hcut
  let m := N - k
  let s := SplitEmb.ofMask mask hm
  let aList := vecToListAux k s.toA k 0
  let tList := vecToListAux m s.toT m 0
  let C_TA : Mat (Fin q) m k := fun t a => D.Cmat (s.toT t) (s.toA a)
  let cTA_L : List (List (Fin q)) := tList.map (fun t => aList.map (fun a => D.Cmat t a))
  let cTA_cols : List (List (Fin q)) := aList.map (fun a => tList.map (fun t => D.Cmat t a))
  let bAT_T_L : List (List (Fin q)) := tList.map (fun t => aList.map (fun a => D.B a t))
  let gTA_L : List (List (Fin 2)) := tList.map (fun t => aList.map (fun a => D.G t a))
  let hTA_L : List (List (Fin q)) := tList.map (fun t => aList.map (fun a => D.H t a))
  let bTA_L : List (List (Fin q)) := tList.map (fun t => aList.map (fun a => D.B t a))
  have haLen : aList.length = k := vecToListAux_length k s.toA k 0 (by omega)
  have htLen : tList.length = m := vecToListAux_length m s.toT m 0 (by omega)
  have haGet : ∀ a : Fin k, aList.getD a.val (s.toA a) = s.toA a := fun a => by
    have hg := vecToListAux_getD k s.toA (s.toA a) k 0 a.val a.isLt (by omega)
    simpa using hg
  have htGet : ∀ t : Fin m, tList.getD t.val (s.toT t) = s.toT t := fun t => by
    have hg := vecToListAux_getD m s.toT (s.toT t) m 0 t.val t.isLt (by omega)
    simpa using hg
  have hcLen : cTA_cols.length = k := by simp [cTA_cols, haLen]
  have hcColLen : ∀ a : Nat, a < k → (cTA_cols.getD a []).length = m := fun a ha => by
    dsimp only [cTA_cols]
    rw [list_getD_map _ (s.toA ⟨a, ha⟩) [] aList a (by rw [haLen]; exact ha)]
    simp [htLen]
  have hcEntry : ∀ (a : Fin k) (t : Fin m), (cTA_cols.getD a.val []).getD t.val MF.Fq.zero = C_TA t a := by
    intro a t
    dsimp only [cTA_cols, C_TA]
    rw [list_getD_map _ (s.toA a) [] aList a.val (by rw [haLen]; exact a.isLt)]
    rw [list_getD_map _ (s.toT t) MF.Fq.zero tList t.val (by rw [htLen]; exact t.isLt)]
    rw [haGet a, htGet t]
  cases hrrefOpt : rrefList MF.Fq m k cTA_L with
  | none =>
    change (match rrefList MF.Fq m k cTA_L with | none => false | some _ => _) = true at hcut
    rw [hrrefOpt] at hcut; exact Bool.noConfusion hcut
  | some R_L =>
    change (match rrefList MF.Fq m k cTA_L with | none => false | some _ => _) = true at hcut
    rw [hrrefOpt] at hcut; dsimp only at hcut
    obtain ⟨hkm, hRLen, hRowLen, hLeftInv, hNull⟩ :=
      checkCutRrefList_sound MF.Fq R_L cTA_cols C_TA hcLen hcColLen hcEntry (boolAndL hcut)
    let R : Mat (Fin q) m m := fun r c => (R_L.getD r.val []).getD c.val MF.Fq.zero
    have hallBv := allListBool_sound (boolAndR hcut)
    let R_plus : Mat (Fin q) k m := fun a t => R ⟨a.val, Nat.lt_of_lt_of_le a.isLt hkm⟩ t
    apply pandya_two_step_cancellation D hG3 s R_plus hLeftInv UC xA x'A yA y'A hne
    dsimp only
    intro hrZero hxa_ne
    let β : Vec (Fin q) k := fun a => MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))
    let α : Vec (Fin q) k := fun a => MF.Fq.sub (yA a) (y'A a)
    obtain ⟨sgn, pr, hprMem, hprLen1, hprLen2, hpr1, hpr2⟩ := hPairs xA x'A hxa_ne
    have hchkBv := hallBv pr hprMem
    have checkWitness : ∀ (βw αw : Vec (Fin q) k),
        (∀ a : Fin k, pr.2.getD a.val MF.Fq.zero = βw a) →
        (∀ t : Fin m, MF.Fq.finSum k (fun a => MF.Fq.mul (C_TA t a) (αw a)) =
          MF.Fq.neg (MF.Fq.finSum k (fun a => MF.Fq.mul (D.B (s.toA a) (s.toT t)) (βw a)))) →
        ∃ t : Fin m,
          (fin2Ring.finSum k (fun a => fin2Ring.mul (cutMatG_TA D.G s t a) (fin2Ring.add (xA a) (x'A a)))).val = 1 ∧
          MF.tr (MF.Fq.add (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatH_TA D.H s t a) (βw a)))
                           (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatB_TA D.B s t a) (αw a)))) = MF.Fp.zero := by
      intro βw αw hβw hrEq
      let rhs : Vec (Fin q) m := fun t => MF.Fq.neg (MF.Fq.finSum k (fun a => MF.Fq.mul (D.B (s.toA a) (s.toT t)) (βw a)))
      let rhsL : List (Fin q) := bAT_T_L.map (fun row => MF.Fq.neg (dotList MF.Fq.toCommRingSpec row pr.2))
      have hrhsLLen : rhsL.length = m := by simp [rhsL, bAT_T_L, htLen]
      have hrhsLGet : ∀ t : Fin m, rhsL.getD t.val MF.Fq.zero = rhs t := fun t => by
        dsimp only [rhsL, bAT_T_L, rhs]
        rw [list_getD_map _ [] MF.Fq.zero _ t.val (by simp [htLen])]
        rw [list_getD_map _ (s.toT t) [] tList t.val (by rw [htLen]; exact t.isLt)]
        have hRowLenB : (aList.map (fun a => D.B a (tList.getD t.val (s.toT t)))).length = k := by
          simp [haLen]
        rw [dotList_eq_finSum MF.Fq.toCommRingSpec MF.Fq.zero k _ _ hRowLenB hprLen2]
        apply congrArg MF.Fq.neg
        apply MF.Fq.finSum_ext; intro a
        rw [list_getD_map _ (s.toA a) MF.Fq.zero aList a.val (by rw [haLen]; exact a.isLt)]
        rw [haGet a, htGet t, hβw a]
      obtain ⟨hNullRhs, hαEq⟩ := rref_solve_alpha MF.Fq R C_TA hkm hLeftInv hNull αw rhs hrEq
      have hnullOk : (R_L.drop k).all (fun rowR => dotList MF.Fq.toCommRingSpec rowR rhsL == MF.Fq.zero) = true := by
        rw [List.all_eq_true]
        intro rowR hMemRow
        obtain ⟨idx, hidxLt, hidxEq⟩ := List.mem_iff_getElem.mp hMemRow
        have hDropLen : (R_L.drop k).length = m - k := by simp [hRLen]
        have hidxM : k + idx < m := by omega
        have hRowEq : rowR = R_L.getD (k + idx) [] := by
          rw [← hidxEq, ← list_getD_getElem [] (R_L.drop k) idx hidxLt, list_getD_drop]
        rw [hRowEq, beq_iff_eq]
        rw [dotList_eq_finSum MF.Fq.toCommRingSpec MF.Fq.zero m _ _ (hRowLen (k + idx) hidxM) hrhsLLen]
        have hExt : MF.Fq.finSum m (fun i => MF.Fq.mul ((R_L.getD (k + idx) []).getD i.val MF.Fq.zero) (rhsL.getD i.val MF.Fq.zero)) =
            MF.Fq.finSum m (fun t => MF.Fq.mul (R ⟨k + idx, hidxM⟩ t) (rhs t)) :=
          MF.Fq.finSum_ext (fun t => by rw [hrhsLGet t])
        rw [hExt]
        exact hNullRhs idx hidxM
      have hchkLine := hchkBv
      change (if !((R_L.drop k).all (fun rowR => dotList MF.Fq.toCommRingSpec rowR rhsL == MF.Fq.zero)) then true
        else anyRowTriple MF pr.1 pr.2 ((R_L.take k).map (fun rowR => dotList MF.Fq.toCommRingSpec rowR rhsL)) gTA_L hTA_L bTA_L) = true at hchkLine
      rw [hnullOk] at hchkLine
      rw [if_neg (fun h => Bool.noConfusion h)] at hchkLine
      let δL : List (Fin q) := (R_L.take k).map (fun rowR => dotList MF.Fq.toCommRingSpec rowR rhsL)
      have hδLen : δL.length = k := by
        dsimp only [δL]; rw [List.length_map, List.length_take, hRLen, Nat.min_eq_left hkm]
      have hδGet : ∀ a : Fin k, δL.getD a.val MF.Fq.zero = αw a := fun a => by
        dsimp only [δL]
        rw [list_getD_map _ [] MF.Fq.zero (R_L.take k) a.val (by rw [List.length_take, hRLen, Nat.min_eq_left hkm]; exact a.isLt)]
        rw [list_getD_take [] k a.val R_L a.isLt]
        have haM : a.val < m := Nat.lt_of_lt_of_le a.isLt hkm
        rw [dotList_eq_finSum MF.Fq.toCommRingSpec MF.Fq.zero m _ _ (hRowLen a.val haM) hrhsLLen]
        have hExt : MF.Fq.finSum m (fun i => MF.Fq.mul ((R_L.getD a.val []).getD i.val MF.Fq.zero) (rhsL.getD i.val MF.Fq.zero)) =
            MF.Fq.finSum m (fun t => MF.Fq.mul (R ⟨a.val, haM⟩ t) (rhs t)) :=
          MF.Fq.finSum_ext (fun t => by rw [hrhsLGet t])
        rw [hExt]
        exact (hαEq a).symm
      have hgLen : gTA_L.length = m := by simp [gTA_L, htLen]
      have hhLen : hTA_L.length = m := by simp [hTA_L, htLen]
      have hbLen : bTA_L.length = m := by simp [bTA_L, htLen]
      obtain ⟨tNat, htLtG, hSigL, hTrL⟩ := anyRowTriple_sound MF pr.1 pr.2 δL gTA_L hTA_L bTA_L (by rw [hgLen, hhLen]) (by rw [hhLen, hbLen]) hchkLine
      have htLt : tNat < m := by omega
      let tF : Fin m := ⟨tNat, htLt⟩
      refine ⟨tF, ?_, ?_⟩
      · dsimp only [gTA_L] at hSigL
        rw [list_getD_map _ (s.toT tF) [] tList tNat (by rw [htLen]; exact htLt)] at hSigL
        have hgRowLen : (aList.map (fun a => D.G (tList.getD tNat (s.toT tF)) a)).length = k := by
          simp [haLen]
        rw [dotList_eq_finSum fin2Ring ⟨0, by omega⟩ k _ _ hgRowLen hprLen1] at hSigL
        have hExtG : fin2Ring.finSum k (fun i =>
            fin2Ring.mul ((aList.map (fun a => D.G (tList.getD tNat (s.toT tF)) a)).getD i.val ⟨0, by omega⟩)
                         (pr.1.getD i.val ⟨0, by omega⟩)) =
            fin2Ring.finSum k (fun a => fin2Ring.mul (cutMatG_TA D.G s tF a) (fin2Ring.add (xA a) (x'A a))) := by
          apply fin2Ring.finSum_ext; intro a
          rw [list_getD_map (fun x => D.G (tList.getD tNat (s.toT tF)) x) (s.toA a) (⟨0, by omega⟩ : Fin 2) aList a.val (by rw [haLen]; exact a.isLt)]
          rw [haGet a, htGet tF, hpr1 a]; rfl
        rw [hExtG] at hSigL
        exact hSigL
      · dsimp only [hTA_L, bTA_L] at hTrL
        rw [list_getD_map _ (s.toT tF) [] tList tNat (by rw [htLen]; exact htLt)] at hTrL
        rw [list_getD_map _ (s.toT tF) [] tList tNat (by rw [htLen]; exact htLt)] at hTrL
        have hhRowLen : (aList.map (fun a => D.H (tList.getD tNat (s.toT tF)) a)).length = k := by simp [haLen]
        have hbRowLen : (aList.map (fun a => D.B (tList.getD tNat (s.toT tF)) a)).length = k := by simp [haLen]
        rw [dotList_eq_finSum MF.Fq.toCommRingSpec MF.Fq.zero k _ _ hhRowLen hprLen2] at hTrL
        rw [dotList_eq_finSum MF.Fq.toCommRingSpec MF.Fq.zero k _ _ hbRowLen hδLen] at hTrL
        have hExtH : MF.Fq.finSum k (fun i =>
            MF.Fq.mul ((aList.map (fun a => D.H (tList.getD tNat (s.toT tF)) a)).getD i.val MF.Fq.zero)
                      (pr.2.getD i.val MF.Fq.zero)) =
            MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatH_TA D.H s tF a) (βw a)) := by
          apply MF.Fq.finSum_ext; intro a
          rw [list_getD_map _ (s.toA a) MF.Fq.zero aList a.val (by rw [haLen]; exact a.isLt)]
          rw [haGet a, htGet tF, hβw a]; rfl
        have hExtB : MF.Fq.finSum k (fun i =>
            MF.Fq.mul ((aList.map (fun a => D.B (tList.getD tNat (s.toT tF)) a)).getD i.val MF.Fq.zero)
                      (δL.getD i.val MF.Fq.zero)) =
            MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatB_TA D.B s tF a) (αw a)) := by
          apply MF.Fq.finSum_ext; intro a
          rw [list_getD_map _ (s.toA a) MF.Fq.zero aList a.val (by rw [haLen]; exact a.isLt)]
          rw [haGet a, htGet tF, hδGet a]; rfl
        rw [hExtH, hExtB] at hTrL
        exact hTrL
    have hrEqPos : ∀ t : Fin m, MF.Fq.finSum k (fun a => MF.Fq.mul (C_TA t a) (α a)) =
        MF.Fq.neg (MF.Fq.finSum k (fun a => MF.Fq.mul (D.B (s.toA a) (s.toT t)) (β a))) := fun t => by
      have ht := hrZero t
      dsimp only [cutVecB_AT_T] at ht
      have h1 := congrArg (fun z => MF.Fq.add z (MF.Fq.neg (MF.Fq.finSum k (fun a => MF.Fq.mul (D.B (s.toA a) (s.toT t)) (β a))))) ht
      dsimp only [cutMatC_TA] at h1 ⊢
      rw [MF.Fq.add_assoc, MF.Fq.add_right_neg, MF.Fq.add_comm _ MF.Fq.zero, MF.Fq.zero_add,
          MF.Fq.zero_add] at h1
      exact h1
    cases sgn
    · have hNegSum : ∀ (f g : Fin k → Fin q),
          MF.Fq.finSum k (fun a => MF.Fq.mul (f a) (MF.Fq.neg (g a))) =
          MF.Fq.neg (MF.Fq.finSum k (fun a => MF.Fq.mul (f a) (g a))) := fun f g => by
        change MF.Fq.toCommRingSpec.finSum k (fun a => MF.Fq.toCommRingSpec.mul (f a) (MF.Fq.toCommRingSpec.neg (g a))) =
          MF.Fq.toCommRingSpec.neg (MF.Fq.toCommRingSpec.finSum k (fun a => MF.Fq.toCommRingSpec.mul (f a) (g a)))
        rw [MF.Fq.toCommRingSpec.finSum_neg]
        exact MF.Fq.toCommRingSpec.finSum_ext (fun a => MF.Fq.toCommRingSpec.mul_neg (f a) (g a))
      let β' : Vec (Fin q) k := fun a => MF.Fq.neg (β a)
      let α' : Vec (Fin q) k := fun a => MF.Fq.neg (α a)
      have hβ' : ∀ a : Fin k, pr.2.getD a.val MF.Fq.zero = β' a := fun a => by
        have h2 := hpr2 a; simp only [Bool.false_eq_true, if_neg Bool.false_ne_true] at h2; exact h2
      have hrEqNeg : ∀ t : Fin m, MF.Fq.finSum k (fun a => MF.Fq.mul (C_TA t a) (α' a)) =
          MF.Fq.neg (MF.Fq.finSum k (fun a => MF.Fq.mul (D.B (s.toA a) (s.toT t)) (β' a))) := fun t => by
        have hC := hNegSum (C_TA t) α
        have hB := hNegSum (fun a => D.B (s.toA a) (s.toT t)) β
        exact hC.trans ((congrArg MF.Fq.neg (hrEqPos t)).trans (congrArg MF.Fq.neg hB.symm))
      obtain ⟨tF, hSig, hTrNeg⟩ := checkWitness β' α' hβ' hrEqNeg
      refine ⟨tF, hSig, ?_⟩
      have hH := hNegSum (cutMatH_TA D.H s tF) β
      have hB := hNegSum (cutMatB_TA D.B s tF) α
      change MF.tr (MF.Fq.add (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatH_TA D.H s tF a) (MF.Fq.neg (β a))))
                               (MF.Fq.finSum k (fun a => MF.Fq.mul (cutMatB_TA D.B s tF a) (MF.Fq.neg (α a))))) = MF.Fp.zero at hTrNeg
      rw [hH, hB, ← MF.Fq.toCommRingSpec.neg_add, MF.tr_neg] at hTrNeg
      have hNegZero := congrArg MF.Fp.neg hTrNeg
      rw [MF.Fp.toCommRingSpec.neg_neg, MF.Fp.toCommRingSpec.neg_zero] at hNegZero
      exact hNegZero
    · have hβ : ∀ a : Fin k, pr.2.getD a.val MF.Fq.zero = β a := fun a => by
        have h2 := hpr2 a; simp only [if_pos rfl] at h2; exact h2
      exact checkWitness β α hβ hrEqPos

private theorem checkMixedPhaseCutNoG3_sound {p q N k : Nat} {MF : MixedFieldSpec p q}
    (D : MixedPhaseData p q N MF) (hG3 : D.G3 = none)
    (mask : Vec Bool N) (hm : countBool N mask = k)
    (hcut : checkMixedPhaseCutNoG3 MF D.G D.H D.Cmat D.B mask hm = true)
    {C : Type} (UC : UnitaryCharSpec MF.Fp C)
    (xA x'A : Vec (Fin 2) k) (yA y'A : Vec (Fin q) k)
    (hne : xA ≠ x'A ∨ yA ≠ y'A) :
    mixedPhaseGram D (SplitEmb.ofMask mask hm) UC xA x'A yA y'A = UC.R.zero :=
  checkMixedPhaseCutNoG3Pairs_sound D hG3 (canonTernPairLists MF k) (canonTernPairLists_complete MF k)
    mask hm hcut UC xA x'A yA y'A hne

private theorem checkMixedPhaseCutWithG3_sound {p q N k : Nat} {MF : MixedFieldSpec p q}
    (D : MixedPhaseData p q N MF) (ga gb gc : Fin N) (hG3 : D.G3 = some (ga, gb, gc))
    (mask : Vec Bool N) (hm : countBool N mask = k)
    (hcut : checkMixedPhaseCutWithG3 MF D.G D.H D.Cmat D.B ga gb gc mask hm = true)
    {C : Type} (UC : UnitaryCharSpec MF.Fp C)
    (xA x'A : Vec (Fin 2) k) (yA y'A : Vec (Fin q) k)
    (hne : xA ≠ x'A ∨ yA ≠ y'A) :
    mixedPhaseGram D (SplitEmb.ofMask mask hm) UC xA x'A yA y'A = UC.R.zero := by
  dsimp only [checkMixedPhaseCutWithG3] at hcut
  let m := N - k
  let s := SplitEmb.ofMask mask hm
  let C_TA : Mat (Fin q) m k := fun t a => D.Cmat (s.toT t) (s.toA a)
  cases hrrefOpt : rrefTransform MF.Fq m k C_TA with
  | none =>
    change (match rrefTransform MF.Fq m k C_TA with | none => false | some _ => _) = true at hcut
    rw [hrrefOpt] at hcut; exact Bool.noConfusion hcut
  | some R =>
    change (match rrefTransform MF.Fq m k C_TA with | none => false | some _ => _) = true at hcut
    rw [hrrefOpt] at hcut; dsimp only at hcut
    obtain ⟨hkm, hLeftInv, hNull⟩ := rref_matrix_sound MF.Fq R C_TA (boolAndL hcut)
    have hall := allListBool_sound (boolAndR hcut)
    let R_plus : Mat (Fin q) k m := fun a t => R ⟨a.val, Nat.lt_of_lt_of_le a.isLt hkm⟩ t
    apply pandya_g3_cancellation D ga gb gc hG3 s R_plus hLeftInv UC xA x'A yA y'A hne
    dsimp only
    intro hrZero hxa_ne
    obtain ⟨bxA, hbxAMem, hbxAEq⟩ := boolVecs_complete k xA
    obtain ⟨bx'A, hbx'AMem, hbx'AEq⟩ := boolVecs_complete k x'A
    have hbxA_fun : bxA = xA := funext hbxAEq
    have hbx'A_fun : bx'A = x'A := funext hbx'AEq
    have hchk := allListBool_sound (hall bxA hbxAMem) bx'A hbx'AMem
    rw [hbxA_fun, hbx'A_fun] at hchk
    have hSameFalse : allFinBool k (fun a => if ha : a < k then xA ⟨a, ha⟩ == x'A ⟨a, ha⟩ else true) = false := by
      have hexNe : ∃ a0 : Fin k, xA a0 ≠ x'A a0 := by
        apply Classical.byContradiction
        intro hnot
        have hEqFun : xA = x'A := funext (fun a => Classical.byContradiction (fun hne0 => hnot ⟨a, hne0⟩))
        exact hxa_ne hEqFun
      obtain ⟨a0, ha0⟩ := hexNe
      cases hs : allFinBool k (fun a => if ha : a < k then xA ⟨a, ha⟩ == x'A ⟨a, ha⟩ else true) with
      | false => rfl
      | true =>
        have h0 := allFinBool_sound hs a0.val a0.isLt
        rw [dif_pos a0.isLt] at h0
        have haeq : (⟨a0.val, a0.isLt⟩ : Fin k) = a0 := Fin.ext rfl
        rw [haeq] at h0
        exfalso; exact ha0 (beq_iff_eq.mp h0)
    rw [hSameFalse] at hchk
    rw [if_neg (fun h => Bool.noConfusion h)] at hchk
    let β : Vec (Fin q) k := fun a => MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))
    let α : Vec (Fin q) k := fun a => MF.Fq.sub (yA a) (y'A a)
    let rhs : Vec (Fin q) m := fun t => MF.Fq.neg (MF.Fq.finSum k (fun a => MF.Fq.mul (D.B (s.toA a) (s.toT t)) (β a)))
    have hrEq : ∀ t : Fin m, MF.Fq.finSum k (fun a => MF.Fq.mul (C_TA t a) (α a)) = rhs t := by
      intro t
      have ht := hrZero t
      dsimp only [cutVecB_AT_T] at ht
      have h1 := congrArg (fun z => MF.Fq.add z (rhs t)) ht
      dsimp only [rhs, cutMatC_TA] at h1 ⊢
      rw [MF.Fq.add_assoc, MF.Fq.add_right_neg, MF.Fq.add_comm _ MF.Fq.zero, MF.Fq.zero_add,
          MF.Fq.zero_add] at h1
      exact h1
    obtain ⟨hNullRhs, hαEq⟩ := rref_solve_alpha MF.Fq R C_TA hkm hLeftInv hNull α rhs hrEq
    have hnullOk : allFinBool (m - k) (fun u =>
        if hu : k + u < m then
          MF.Fq.finSum m (fun t => MF.Fq.mul (R ⟨k + u, hu⟩ t) (rhs t)) == MF.Fq.zero
        else true) = true := by
      apply allFinBool_of_forall
      intro u _
      by_cases hu : k + u < m
      · dsimp only; rw [dif_pos hu, beq_iff_eq]; exact hNullRhs u hu
      · rw [dif_neg hu]
    rw [hnullOk] at hchk
    have hδAt : ∀ a : Fin k,
        (if ha : a.val < N - k then
          MF.Fq.finSum (N - k) (fun t => MF.Fq.mul (R ⟨a.val, ha⟩ t)
            (MF.Fq.neg (MF.Fq.finSum k (fun a1 =>
              MF.Fq.mul (D.B ((SplitEmb.ofMask mask hm).toA a1) ((SplitEmb.ofMask mask hm).toT t))
                        (MF.Fq.sub (emb2 MF (xA a1)) (emb2 MF (x'A a1)))))))
        else MF.Fq.zero) = MF.Fq.sub (yA a) (y'A a) := by
      intro a
      have ha : a.val < N - k := Nat.lt_of_lt_of_le a.isLt hkm
      rw [dif_pos ha]
      exact (hαEq a).symm
    have hpAll := allFinBool_sound hchk
    intro u
    have hu := hpAll u.val u.isLt
    rw [dif_pos u.isLt] at hu
    have heq := beq_iff_eq.mp hu
    have hueq : (⟨u.val, u.isLt⟩ : Fin p) = u := Fin.ext rfl
    rw [hueq] at heq
    have hFunEq :
        (fun xT =>
          cycUnit p
            (fin2Ring.add (upperTriQuad fin2Ring N D.G (s.joinVec xA xT))
              (fin2Ring.add (upperTriQuad fin2Ring N D.G (s.joinVec x'A xT))
                (fin2Ring.add
                  (fin2Ring.mul (s.joinVec xA xT ga) (fin2Ring.mul (s.joinVec xA xT gb) (s.joinVec xA xT gc)))
                  (fin2Ring.mul (s.joinVec x'A xT ga) (fin2Ring.mul (s.joinVec x'A xT gb) (s.joinVec x'A xT gc))))))
            (MF.tr (MF.Fq.finSum (N - k) fun t => MF.Fq.mul (emb2 MF (xT t))
              (MF.Fq.add
                (MF.Fq.finSum k fun a => MF.Fq.mul (cutMatH_TA D.H s t a) (MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))))
                (MF.Fq.finSum k fun a => MF.Fq.mul (cutMatB_TA D.B s t a) (MF.Fq.sub (yA a) (y'A a))))))) =
        (fun xT =>
          cycUnit p
            (fin2Ring.add (upperTriQuad fin2Ring N D.G ((SplitEmb.ofMask mask hm).joinVec xA xT))
              (fin2Ring.add (upperTriQuad fin2Ring N D.G ((SplitEmb.ofMask mask hm).joinVec x'A xT))
                (fin2Ring.add
                  (fin2Ring.mul ((SplitEmb.ofMask mask hm).joinVec xA xT ga)
                    (fin2Ring.mul ((SplitEmb.ofMask mask hm).joinVec xA xT gb) ((SplitEmb.ofMask mask hm).joinVec xA xT gc)))
                  (fin2Ring.mul ((SplitEmb.ofMask mask hm).joinVec x'A xT ga)
                    (fin2Ring.mul ((SplitEmb.ofMask mask hm).joinVec x'A xT gb) ((SplitEmb.ofMask mask hm).joinVec x'A xT gc))))))
            (MF.tr (MF.Fq.finSum (N - k) fun t => MF.Fq.mul (emb2 MF (xT t))
              (MF.Fq.add
                (MF.Fq.finSum k fun a => MF.Fq.mul (D.H ((SplitEmb.ofMask mask hm).toT t) ((SplitEmb.ofMask mask hm).toA a))
                  (MF.Fq.sub (emb2 MF (xA a)) (emb2 MF (x'A a))))
                (MF.Fq.finSum k fun a => MF.Fq.mul (D.B ((SplitEmb.ofMask mask hm).toT t) ((SplitEmb.ofMask mask hm).toA a))
                  (if ha : a.val < N - k then
                    MF.Fq.finSum (N - k) fun t =>
                      MF.Fq.mul (R ⟨a.val, ha⟩ t)
                        (MF.Fq.neg (MF.Fq.finSum k fun a1 =>
                          MF.Fq.mul (D.B ((SplitEmb.ofMask mask hm).toA a1) ((SplitEmb.ofMask mask hm).toT t))
                            (MF.Fq.sub (emb2 MF (xA a1)) (emb2 MF (x'A a1)))))
                  else MF.Fq.zero)))))) := by
      funext xT
      dsimp only [s, cutMatH_TA, cutMatB_TA]
      apply congrArg (cycUnit p _)
      apply congrArg MF.tr
      apply MF.Fq.finSum_ext; intro t
      congr 1; congr 1
      apply MF.Fq.finSum_ext; intro a
      congr 1
      exact (hδAt a).symm
    change vecSumCyc p (N - k) _ u = vecSumCyc p (N - k) _ ⟨0, _⟩
    rw [hFunEq]
    exact heq

private theorem checkSliceRangesCover_complete {α : Type} (p : α → Bool) :
    ∀ (slices : List (Nat × Nat)) (l : List α) (pos : Nat),
      checkSliceRangesCover l.length pos slices = true →
      (∀ sc ∈ slices, allListBool ((l.drop sc.1).take sc.2) p = true) →
      ∀ (i : Nat), pos ≤ i → ∀ (hil : i < l.length), p (l[i]'hil) = true
  | [], l, pos, hcov, _, i, hpi, hil => by
    dsimp only [checkSliceRangesCover] at hcov
    have hle := of_decide_eq_true hcov
    omega
  | (s, c) :: rest, l, pos, hcov, hAll, i, hpi, hil => by
    dsimp only [checkSliceRangesCover] at hcov
    have hsle : s ≤ pos := of_decide_eq_true (boolAndL hcov)
    have hrest := boolAndR hcov
    by_cases hi : i < s + c
    · have hSlice := allListBool_sound (hAll (s, c) (List.Mem.head _))
      have hltSub : i - s < ((l.drop s).take c).length := by
        rw [List.length_take, List.length_drop]
        exact Nat.lt_min.mpr ⟨by omega, by omega⟩
      have hMem : ((l.drop s).take c)[i - s]'hltSub ∈ ((l.drop s).take c) := List.getElem_mem hltSub
      have hEq : ((l.drop s).take c)[i - s]'hltSub = l[i]'hil := by
        rw [List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [← hEq]
      exact hSlice _ hMem
    · exact checkSliceRangesCover_complete p rest l (s + c) hrest
        (fun sc hmem => hAll sc (List.Mem.tail _ hmem)) i (by omega) hil

theorem checkMixedPhaseCert_of_slices {p q N : Nat} (MF : MixedFieldSpec p q)
    (G : Mat (Fin 2) N N) (H Cmat B : Mat (Fin q) N N) (G3 : Option (Fin N × Fin N × Fin N))
    (hHdr : checkMixedPhaseCertHeader MF G H Cmat = true)
    (slices : List (Nat × Nat))
    (hCov : checkSliceRangesCover (combMasks N (N / 2)).length 0 slices = true)
    (hSlices : ∀ sc ∈ slices, checkMixedPhaseCertSlice MF G H Cmat B G3 sc.1 sc.2 = true) :
    ∃ (hG : ∀ i j, G i j = G j i) (hH : ∀ i j, H i j = H j i) (hC : ∀ i j, Cmat i j = Cmat j i),
      IsMixedPhaseAme MF ⟨G, H, Cmat, B, G3, hG, hH, hC⟩ := by
  dsimp only [checkMixedPhaseCertHeader] at hHdr
  have hc3 := boolAndL hHdr
  have hc2 := boolAndL hc3
  have hG_sym := checkSymZeroDiag_sym fin2Ring N G (boolAndR hc2)
  have hH_sym := checkSymZeroDiag_sym MF.Fq.toCommRingSpec N H (boolAndR hc3)
  have hC_sym := checkSymZeroDiag_sym MF.Fq.toCommRingSpec N Cmat (boolAndR hHdr)
  refine ⟨hG_sym, hH_sym, hC_sym, ?_⟩
  intro C UC mask hm xA x'A yA y'A hne
  obtain ⟨w, hwMem, hwEq⟩ := combMasks_complete N (N / 2) mask hm
  have hwFun : w = mask := funext hwEq
  subst hwFun
  obtain ⟨idx, hidxLt, hidxEq⟩ := List.mem_iff_getElem.mp hwMem
  have hwChk := checkSliceRangesCover_complete _ slices (combMasks N (N / 2)) 0 hCov hSlices idx (Nat.zero_le _) hidxLt
  rw [hidxEq, dif_pos hm] at hwChk
  cases hG3Case : G3 with
  | none =>
    rw [hG3Case] at hwChk; dsimp only at hwChk
    let D0 : MixedPhaseData p q N MF := ⟨G, H, Cmat, B, none, hG_sym, hH_sym, hC_sym⟩
    exact checkMixedPhaseCutNoG3Pairs_sound D0 rfl (canonTernPairLists MF (N / 2))
      (canonTernPairLists_complete MF (N / 2)) w hm hwChk UC xA x'A yA y'A hne
  | some g =>
    rcases g with ⟨ga, gb, gc⟩
    rw [hG3Case] at hwChk; dsimp only at hwChk
    let D0 : MixedPhaseData p q N MF := ⟨G, H, Cmat, B, some (ga, gb, gc), hG_sym, hH_sym, hC_sym⟩
    exact checkMixedPhaseCutWithG3_sound D0 ga gb gc rfl w hm hwChk UC xA x'A yA y'A hne

theorem checkMixedPhaseCert_sound {p q N : Nat} (MF : MixedFieldSpec p q)
    (G : Mat (Fin 2) N N) (H Cmat B : Mat (Fin q) N N) (G3 : Option (Fin N × Fin N × Fin N))
    (hcert : checkMixedPhaseCert MF G H Cmat B G3 = true) :
    ∃ (hG : ∀ i j, G i j = G j i) (hH : ∀ i j, H i j = H j i) (hC : ∀ i j, Cmat i j = Cmat j i),
      IsMixedPhaseAme MF ⟨G, H, Cmat, B, G3, hG, hH, hC⟩ := by
  dsimp only [checkMixedPhaseCert, checkMixedPhaseCertHeader] at hcert
  have hHall := boolAndR hcert
  have hc4 := boolAndL hcert
  have hc3 := boolAndL hc4
  have hc2 := boolAndL hc3
  have hG_sym := checkSymZeroDiag_sym fin2Ring N G (boolAndR hc2)
  have hH_sym := checkSymZeroDiag_sym MF.Fq.toCommRingSpec N H (boolAndR hc3)
  have hC_sym := checkSymZeroDiag_sym MF.Fq.toCommRingSpec N Cmat (boolAndR hc4)
  refine ⟨hG_sym, hH_sym, hC_sym, ?_⟩
  intro C UC mask hm xA x'A yA y'A hne
  obtain ⟨w, hwMem, hwEq⟩ := combMasks_complete N (N / 2) mask hm
  have hwFun : w = mask := funext hwEq
  have hwChk := allListBool_sound hHall w hwMem
  subst hwFun
  rw [dif_pos hm] at hwChk
  cases hG3Case : G3 with
  | none =>
    rw [hG3Case] at hwChk; dsimp only at hwChk
    let D0 : MixedPhaseData p q N MF := ⟨G, H, Cmat, B, none, hG_sym, hH_sym, hC_sym⟩
    exact checkMixedPhaseCutNoG3Pairs_sound D0 rfl (canonTernPairLists MF (N / 2))
      (canonTernPairLists_complete MF (N / 2)) w hm hwChk UC xA x'A yA y'A hne
  | some g =>
    rcases g with ⟨ga, gb, gc⟩
    rw [hG3Case] at hwChk; dsimp only at hwChk
    let D0 : MixedPhaseData p q N MF := ⟨G, H, Cmat, B, some (ga, gb, gc), hG_sym, hH_sym, hC_sym⟩
    exact checkMixedPhaseCutWithG3_sound D0 ga gb gc rfl w hm hwChk UC xA x'A yA y'A hne

end AmeRecord
