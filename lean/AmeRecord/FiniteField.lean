import AmeRecord.KernelRfl

namespace AmeRecord

/-!
# Standalone Certified Finite Field Engine (`AmeRecord.FiniteField`)

Zero-dependency Lean 4.16.0 formalization of:
1. Abstract `CommRingSpec`, `FieldSpec`, and `HermitianFieldSpec` structures (zero Mathlib).
2. Explicit polynomial quotient arithmetic in `𝔽_p[t] / (P(t))` including exact Frobenius
   conjugation `x ↦ x^q mod P(t)`.
3. Unboxed 64-bit Zech-logarithm arithmetic (`ZechTab16`, supporting all `q^2 ≤ 129`)
   with a formally verified ring & Frobenius isomorphism `Fin (m + 1) ≃+* 𝔽_p[t]/(P(t))`.
-/

/-- Zero-dependency commutative ring specification. -/
structure CommRingSpec (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Zero-dependency field specification. -/
structure FieldSpec (F : Type) extends CommRingSpec F where
  inv : F → F
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Field equipped with an involutive ring automorphism `conj` (Frobenius `x ↦ x^q` on `𝔽_{q^2}`). -/
structure HermitianFieldSpec (F : Type) extends FieldSpec F where
  conj : F → F
  conj_add : ∀ a b, conj (add a b) = add (conj a) (conj b)
  conj_mul : ∀ a b, conj (mul a b) = mul (conj a) (conj b)
  conj_conj : ∀ a, conj (conj a) = a
  conj_one : conj one = one

namespace CommRingSpec

variable {F : Type} (R : CommRingSpec F)

def sub (a b : F) : F := R.add a (R.neg b)

theorem add_zero (a : F) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem add_right_neg (a : F) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

theorem add_left_cancel {a b c : F} (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

theorem mul_one (a : F) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem right_distrib (a b c : F) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem mul_zero (a : F) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, R.add_zero]
  exact R.add_left_cancel h

theorem zero_mul (a : F) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, R.mul_zero]

theorem neg_zero : R.neg R.zero = R.zero := by
  have h : R.add R.zero (R.neg R.zero) = R.add R.zero R.zero := by
    rw [R.add_right_neg, R.zero_add]
  exact R.add_left_cancel h

theorem neg_neg (a : F) : R.neg (R.neg a) = a := by
  have h : R.add (R.neg a) (R.neg (R.neg a)) = R.add (R.neg a) a := by
    rw [R.add_right_neg, R.add_left_neg]
  exact R.add_left_cancel h

theorem mul_neg (a b : F) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h : R.add (R.mul a b) (R.mul a (R.neg b)) = R.add (R.mul a b) (R.neg (R.mul a b)) := by
    rw [← R.left_distrib, R.add_right_neg, R.mul_zero, R.add_right_neg]
  exact R.add_left_cancel h

theorem neg_mul (a b : F) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

theorem neg_add (a b : F) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h : R.add (R.add a b) (R.neg (R.add a b)) = R.add (R.add a b) (R.add (R.neg a) (R.neg b)) := by
    rw [R.add_right_neg]
    have h2 : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) =
              R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := by
      rw [R.add_assoc a b, ← R.add_assoc b (R.neg a) (R.neg b), R.add_comm b (R.neg a),
          R.add_assoc (R.neg a) b (R.neg b), ← R.add_assoc a (R.neg a)]
    rw [h2, R.add_right_neg, R.add_right_neg, R.zero_add]
  exact R.add_left_cancel h

/-- Sum `f 0 + f 1 + ... + f (n - 1)` in a `CommRingSpec`. -/
def finSum : (n : Nat) → (Fin n → F) → F
  | 0, _ => R.zero
  | n' + 1, f =>
    R.add (finSum n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (f ⟨n', Nat.lt_succ_self n'⟩)

theorem finSum_zero_fn (n : Nat) : R.finSum n (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [finSum]
    rw [ih, R.zero_add]

theorem finSum_ext {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    R.finSum n f = R.finSum n g := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [finSum]
    rw [ih (fun _ => h _), h _]

theorem finSum_add (n : Nat) (f g : Fin n → F) :
    R.finSum n (fun i => R.add (f i) (g i)) = R.add (R.finSum n f) (R.finSum n g) := by
  induction n with
  | zero =>
    simp only [finSum]
    rw [R.zero_add]
  | succ n' ih =>
    simp only [finSum]
    rw [ih]
    rw [R.add_assoc (R.finSum n' _) (R.finSum n' _) _,
        ← R.add_assoc (R.finSum n' _) (f _) (g _),
        R.add_comm (R.finSum n' _) (f _),
        R.add_assoc (f _) (R.finSum n' _) (g _),
        ← R.add_assoc]

theorem finSum_mul_left (n : Nat) (c : F) (f : Fin n → F) :
    R.mul c (R.finSum n f) = R.finSum n (fun i => R.mul c (f i)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact R.mul_zero c
  | succ n' ih =>
    simp only [finSum]
    rw [R.left_distrib, ih]

theorem finSum_mul_right (n : Nat) (f : Fin n → F) (c : F) :
    R.mul (R.finSum n f) c = R.finSum n (fun i => R.mul (f i) c) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact R.zero_mul c
  | succ n' ih =>
    simp only [finSum]
    rw [R.right_distrib, ih]

theorem finSum_neg (n : Nat) (f : Fin n → F) :
    R.neg (R.finSum n f) = R.finSum n (fun i => R.neg (f i)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact R.neg_zero
  | succ n' ih =>
    simp only [finSum]
    rw [R.neg_add, ih]

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → F) :
    R.finSum m (fun i => R.finSum n (fun j => f i j)) =
    R.finSum n (fun j => R.finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (R.finSum_zero_fn n).symm
  | succ m' ih =>
    simp only [finSum]
    rw [ih, ← R.finSum_add]

theorem finSum_single {n : Nat} (k : Fin n) (v : F)
    (f : Fin n → F) (hk : f k = v) (hzero : ∀ i : Fin n, i ≠ k → f i = R.zero) :
    R.finSum n f = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n' ih =>
    simp only [finSum]
    by_cases hlast : k.val = n'
    · have hkeq : k = ⟨n', Nat.lt_succ_self n'⟩ := Fin.ext hlast
      have hpre : R.finSum n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = R.zero := by
        rw [R.finSum_ext (g := fun _ => R.zero)]
        · exact R.finSum_zero_fn n'
        · intro i
          apply hzero
          intro heq
          have hv : i.val = k.val := congrArg Fin.val heq
          omega
      rw [hpre, R.zero_add, ← hkeq, hk]
    · have hklt : k.val < n' := by omega
      let k' : Fin n' := ⟨k.val, hklt⟩
      have hpre : R.finSum n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = v := by
        apply ih k'
        · have heq : (⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩ : Fin (n' + 1)) = k := Fin.ext rfl
          rw [heq, hk]
        · intro i hne
          apply hzero
          intro heq
          apply hne
          have hv : i.val = k.val := congrArg Fin.val heq
          exact Fin.ext hv
      have htop : f ⟨n', Nat.lt_succ_self n'⟩ = R.zero := by
        apply hzero
        intro heq
        have hv : n' = k.val := congrArg Fin.val heq
        omega
      rw [hpre, htop, R.add_zero]

end CommRingSpec

namespace HermitianFieldSpec

variable {F : Type} (HF : HermitianFieldSpec F)

theorem inv_mul_cancel {a : F} (ha : a ≠ HF.zero) : HF.mul (HF.inv a) a = HF.one := by
  rw [HF.mul_comm, HF.mul_inv_cancel a ha]

theorem conj_zero : HF.conj HF.zero = HF.zero := by
  have h : HF.add (HF.conj HF.zero) (HF.conj HF.zero) = HF.add (HF.conj HF.zero) HF.zero := by
    rw [← HF.conj_add, HF.zero_add, HF.toCommRingSpec.add_zero]
  exact HF.toCommRingSpec.add_left_cancel h

theorem conj_neg (a : F) : HF.conj (HF.neg a) = HF.neg (HF.conj a) := by
  have h : HF.add (HF.conj a) (HF.conj (HF.neg a)) = HF.add (HF.conj a) (HF.neg (HF.conj a)) := by
    rw [← HF.conj_add, HF.toCommRingSpec.add_right_neg, HF.conj_zero, HF.toCommRingSpec.add_right_neg]
  exact HF.toCommRingSpec.add_left_cancel h

theorem conj_finSum (n : Nat) (f : Fin n → F) :
    HF.conj (HF.toCommRingSpec.finSum n f) = HF.toCommRingSpec.finSum n (fun i => HF.conj (f i)) := by
  induction n with
  | zero =>
    simp only [CommRingSpec.finSum]
    exact HF.conj_zero
  | succ n' ih =>
    simp only [CommRingSpec.finSum]
    rw [HF.conj_add, ih]

end HermitianFieldSpec

/-! ## Explicit Polynomial Quotient `𝔽_p[t] / (P(t))` -/

def polyZero : Nat → List Nat
  | 0 => []
  | d + 1 => 0 :: polyZero d

def polyOne (p : Nat) : Nat → List Nat
  | 0 => []
  | d + 1 => (1 % p) :: polyZero d

def polyAdd (p : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | a :: as, b :: bs => ((a + b) % p) :: polyAdd p as bs

def polyNeg (p : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => ((p - (a % p)) % p) :: polyNeg p as

def polyShiftMod (p : Nat) (modLow : List Nat) (a : List Nat) : List Nat :=
  let lead := a.getLastD 0
  let shifted := 0 :: a.dropLast
  let rec subLoop : List Nat → List Nat → List Nat
    | s :: ss, m :: ms =>
      let term := (lead * m) % p
      ((s + (p - term)) % p) :: subLoop ss ms
    | _, _ => []
  subLoop shifted modLow

def polyScale (p c : Nat) : List Nat → List Nat
  | [] => []
  | b :: bs => ((c * b) % p) :: polyScale p c bs

def polyMulMod (p d : Nat) (modLow a b : List Nat) : List Nat :=
  let rec loop : List Nat → List Nat → List Nat → List Nat
    | [], _, acc => acc
    | ai :: as, curB, acc =>
      let acc' := polyAdd p acc (polyScale p ai curB)
      loop as (polyShiftMod p modLow curB) acc'
  loop a b (polyZero d)

def polyPowMod (p d : Nat) (modLow a : List Nat) (exp : Nat) : List Nat :=
  let rec loop : Nat → Nat → List Nat → List Nat → List Nat
    | 0, _, _, acc => acc
    | fuel + 1, e, base, acc =>
      if e == 0 then acc
      else
        let acc' := if e % 2 == 1 then polyMulMod p d modLow acc base else acc
        loop fuel (e / 2) (polyMulMod p d modLow base base) acc'
  loop (exp + 1) exp a (polyOne p d)

theorem polyAdd_assoc (p : Nat) :
    ∀ a b c : List Nat, polyAdd p (polyAdd p a b) c = polyAdd p a (polyAdd p b c)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: xs, y :: ys, z :: zs => by
    simp only [polyAdd]
    rw [polyAdd_assoc p xs ys zs]
    congr 1
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-! ## Unboxed 64-bit Zech-Logarithm Arithmetic (`ZechTab16`, supports all `q^2 ≤ 129`) -/

structure ZechTab16 where
  w0 : Nat := 0
  w1 : Nat := 0
  w2 : Nat := 0
  w3 : Nat := 0
  w4 : Nat := 0
  w5 : Nat := 0
  w6 : Nat := 0
  w7 : Nat := 0
  w8 : Nat := 0
  w9 : Nat := 0
  w10 : Nat := 0
  w11 : Nat := 0
  w12 : Nat := 0
  w13 : Nat := 0
  w14 : Nat := 0
  w15 : Nat := 0
  deriving DecidableEq, Repr

@[inline] def zechAt16 (zt : ZechTab16) (d : Nat) : Nat :=
  let blk := Nat.div d 8
  let off := Nat.mod d 8
  let w :=
    match Nat.ble blk 7 with
    | true =>
      match Nat.ble blk 3 with
      | true =>
        match Nat.ble blk 1 with
        | true => match Nat.beq blk 0 with | true => zt.w0 | false => zt.w1
        | false => match Nat.beq blk 2 with | true => zt.w2 | false => zt.w3
      | false =>
        match Nat.ble blk 5 with
        | true => match Nat.beq blk 4 with | true => zt.w4 | false => zt.w5
        | false => match Nat.beq blk 6 with | true => zt.w6 | false => zt.w7
    | false =>
      match Nat.ble blk 11 with
      | true =>
        match Nat.ble blk 9 with
        | true => match Nat.beq blk 8 with | true => zt.w8 | false => zt.w9
        | false => match Nat.beq blk 10 with | true => zt.w10 | false => zt.w11
      | false =>
        match Nat.ble blk 13 with
        | true => match Nat.beq blk 12 with | true => zt.w12 | false => zt.w13
        | false => match Nat.beq blk 14 with | true => zt.w14 | false => zt.w15
  Nat.mod (Nat.div w (Nat.pow 130 off)) 130

@[inline] def zMul (m x y : Nat) : Nat :=
  match Nat.beq x 0 with
  | true => 0
  | false =>
    match Nat.beq y 0 with
    | true => 0
    | false => (((x - 1) + (y - 1)) % m) + 1

@[inline] def zInv (m x : Nat) : Nat :=
  match Nat.beq x 0 with
  | true => 0
  | false =>
    match Nat.beq x 1 with
    | true => 1
    | false => m + 2 - x

@[inline] def zNeg (m : Nat) (charTwo : Bool) (x : Nat) : Nat :=
  match Nat.beq x 0 with
  | true => 0
  | false =>
    match charTwo with
    | true => x
    | false => (((x - 1) + (m / 2)) % m) + 1

@[inline] def zAdd (m : Nat) (zt : ZechTab16) (x y : Nat) : Nat :=
  match Nat.beq x 0 with
  | true => y
  | false =>
    match Nat.beq y 0 with
    | true => x
    | false =>
      let a := x - 1
      let b := y - 1
      let d := (b + m - a) % m
      let z := zechAt16 zt d
      match Nat.beq z 0 with
      | true => 0
      | false => ((a + (z - 1)) % m) + 1

@[inline] def zSub (m : Nat) (charTwo : Bool) (zt : ZechTab16) (x y : Nat) : Nat :=
  zAdd m zt x (zNeg m charTwo y)

@[inline] def zConj (m q x : Nat) : Nat :=
  match Nat.beq x 0 with
  | true => 0
  | false => (((x - 1) * q) % m) + 1

/-! ## Bounds & Symbolic Multiplicative / Distributive Laws for `Fin (m + 1)` -/

theorem zMul_lt {m x y : Nat} (hm : m > 0) : zMul m x y < m + 1 := by
  unfold zMul
  cases Nat.beq x 0
  · cases Nat.beq y 0
    · dsimp only
      have hmod : ((x - 1) + (y - 1)) % m < m := Nat.mod_lt _ hm
      omega
    · dsimp only; omega
  · dsimp only; omega

theorem zInv_lt {m x : Nat} (_hm : m > 0) (hx : x < m + 1) : zInv m x < m + 1 := by
  unfold zInv
  cases h0 : Nat.beq x 0
  · have hx0 : x ≠ 0 := by intro h; subst h; simp at h0
    cases h1 : Nat.beq x 1
    · have hx1 : x ≠ 1 := by intro h; subst h; simp at h1
      dsimp only; omega
    · dsimp only; omega
  · dsimp only; omega

theorem zNeg_lt {m : Nat} (hm : m > 0) (charTwo : Bool) {x : Nat} (hx : x < m + 1) :
    zNeg m charTwo x < m + 1 := by
  unfold zNeg
  cases Nat.beq x 0
  · cases charTwo
    · dsimp only
      have hmod : ((x - 1) + (m / 2)) % m < m := Nat.mod_lt _ hm
      omega
    · exact hx
  · dsimp only; omega

theorem zAdd_lt {m : Nat} (hm : m > 0) (zt : ZechTab16) {x y : Nat}
    (hx : x < m + 1) (hy : y < m + 1) : zAdd m zt x y < m + 1 := by
  unfold zAdd
  cases Nat.beq x 0
  · cases Nat.beq y 0
    · dsimp only
      generalize zechAt16 zt ((y - 1 + m - (x - 1)) % m) = zv
      cases Nat.beq zv 0
      · dsimp only
        have hmod : ((x - 1) + (zv - 1)) % m < m := Nat.mod_lt _ hm
        omega
      · dsimp only; omega
    · exact hx
  · exact hy

theorem zConj_lt {m q x : Nat} (hm : m > 0) : zConj m q x < m + 1 := by
  unfold zConj
  cases Nat.beq x 0
  · dsimp only
    have hmod : ((x - 1) * q) % m < m := Nat.mod_lt _ hm
    omega
  · dsimp only; omega

private theorem mod_diff_shift {m a b c : Nat} (_hm : m > 0)
    (ha : a < m) (hb : b < m) (hc : c < m) :
    (((a + c) % m) + m - ((a + b) % m)) % m = (c + m - b) % m := by
  have hab : (a + b) % m = if a + b < m then a + b else a + b - m := by
    split
    · next h => exact Nat.mod_eq_of_lt h
    · next h =>
      have hge : m ≤ a + b := by omega
      have hlt : a + b - m < m := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
  have hac : (a + c) % m = if a + c < m then a + c else a + c - m := by
    split
    · next h => exact Nat.mod_eq_of_lt h
    · next h =>
      have hge : m ≤ a + c := by omega
      have hlt : a + c - m < m := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
  rw [hab, hac]
  by_cases h1 : a + b < m <;> by_cases h2 : a + c < m
  · simp only [h1, h2, ↓reduceIte]
    have heq : a + c + m - (a + b) = c + m - b := by omega
    rw [heq]
  · simp only [h1, h2, ↓reduceIte]
    have heq : a + c - m + m - (a + b) = c - b := by omega
    have hge : m ≤ c + m - b := by omega
    have hsub : c + m - b - m = c - b := by omega
    rw [heq, Nat.mod_eq_sub_mod hge, hsub]
  · simp only [h1, h2, ↓reduceIte]
    have heq : a + c + m - (a + b - m) = (c + m - b) + m := by omega
    rw [heq, Nat.add_mod_right]
  · simp only [h1, h2, ↓reduceIte]
    have heq : a + c - m + m - (a + b - m) = c + m - b := by omega
    rw [heq]

theorem zMul_assoc (m x y z : Nat) :
    zMul m (zMul m x y) z = zMul m x (zMul m y z) := by
  unfold zMul
  cases hx : Nat.beq x 0
  · cases hy : Nat.beq y 0
    · cases hz : Nat.beq z 0
      · dsimp only
        have hpos1 : Nat.beq ((((x - 1) + (y - 1)) % m) + 1) 0 = false := rfl
        have hpos2 : Nat.beq ((((y - 1) + (z - 1)) % m) + 1) 0 = false := rfl
        rw [hpos1, hpos2]
        dsimp only
        have hs1 : (((x - 1) + (y - 1)) % m) + 1 - 1 = ((x - 1) + (y - 1)) % m := by omega
        have hs2 : (((y - 1) + (z - 1)) % m) + 1 - 1 = ((y - 1) + (z - 1)) % m := by omega
        rw [hs1, hs2, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
      · dsimp only
        have hpos1 : Nat.beq ((((x - 1) + (y - 1)) % m) + 1) 0 = false := rfl
        rw [hpos1]
    · rfl
  · rfl

theorem zMul_left_distrib {m : Nat} (hm : m > 0) (zt : ZechTab16)
    {x y z : Nat} (hx : x < m + 1) (hy : y < m + 1) (hz : z < m + 1) :
    zMul m x (zAdd m zt y z) = zAdd m zt (zMul m x y) (zMul m x z) := by
  cases hx0 : Nat.beq x 0
  · have hxlt : x - 1 < m := by
      cases x with
      | zero => simp at hx0
      | succ _ => omega
    cases hy0 : Nat.beq y 0
    · have hylt : y - 1 < m := by
        cases y with
        | zero => simp at hy0
        | succ _ => omega
      cases hz0 : Nat.beq z 0
      · have hzlt : z - 1 < m := by
          cases z with
          | zero => simp at hz0
          | succ _ => omega
        unfold zMul zAdd
        rw [hx0, hy0, hz0]
        dsimp only
        have hxy_nz : Nat.beq ((((x - 1) + (y - 1)) % m) + 1) 0 = false := rfl
        have hxz_nz : Nat.beq ((((x - 1) + (z - 1)) % m) + 1) 0 = false := rfl
        rw [hxy_nz, hxz_nz]
        dsimp only
        have hs1 : (((x - 1) + (y - 1)) % m) + 1 - 1 = ((x - 1) + (y - 1)) % m := by omega
        have hs2 : (((x - 1) + (z - 1)) % m) + 1 - 1 = ((x - 1) + (z - 1)) % m := by omega
        rw [hs1, hs2, mod_diff_shift hm hxlt hylt hzlt]
        generalize zechAt16 zt ((z - 1 + m - (y - 1)) % m) = zv
        cases hzv : Nat.beq zv 0
        · dsimp only
          have hl_nz : Nat.beq ((((y - 1) + (zv - 1)) % m) + 1) 0 = false := rfl
          rw [hl_nz]
          dsimp only
          have hs3 : (((y - 1) + (zv - 1)) % m) + 1 - 1 = ((y - 1) + (zv - 1)) % m := by omega
          rw [hs3, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
        · rfl
      · have hzeq : z = 0 := by cases z with | zero => rfl | succ _ => simp at hz0
        subst hzeq
        unfold zAdd zMul
        rw [hx0, hy0]
        dsimp only
        have hxy_nz : Nat.beq ((((x - 1) + (y - 1)) % m) + 1) 0 = false := rfl
        rw [hxy_nz, hy0]
    · have hyeq : y = 0 := by cases y with | zero => rfl | succ _ => simp at hy0
      subst hyeq
      cases x with
      | zero => simp at hx0
      | succ _ => rfl
  · have hxeq : x = 0 := by cases x with | zero => rfl | succ _ => simp at hx0
    subst hxeq
    rfl

/-! ## Certified Finite Field Configuration & Isomorphism Checker -/

structure Fq2Cert where
  p : Nat
  e : Nat
  q : Nat
  m : Nat
  charTwo : Bool
  modLow : List Nat
  primGen : List Nat
  zt : ZechTab16
  deriving DecidableEq, Repr

def buildPolyTable (c : Fq2Cert) : List (List Nat) :=
  let d := 2 * c.e
  let rec loop : Nat → List Nat → List (List Nat)
    | 0, _ => []
    | k + 1, cur => cur :: loop k (polyMulMod c.p d c.modLow cur c.primGen)
  polyZero d :: loop c.m (polyOne c.p d)

def allFinBool (n : Nat) (f : Nat → Bool) : Bool :=
  let rec loop : Nat → Nat → Bool
    | 0, _ => true
    | k + 1, i =>
      match f i with
      | true => loop k (i + 1)
      | false => false
  loop n 0

theorem allFinBool_sound {n : Nat} {f : Nat → Bool} (h : allFinBool n f = true) :
    ∀ i, i < n → f i = true := by
  unfold allFinBool at h
  suffices ∀ cnt start, allFinBool.loop f cnt start = true →
      ∀ i, start ≤ i → i < start + cnt → f i = true by
    intro i hi
    exact this n 0 h i (Nat.zero_le i) (by omega)
  intro cnt
  induction cnt with
  | zero =>
    intro start _ i h1 h2; omega
  | succ k ih =>
    intro start hloop i hlo hhi
    unfold allFinBool.loop at hloop
    cases hfi : f start
    · rw [hfi] at hloop; contradiction
    · rw [hfi] at hloop
      by_cases heq : i = start
      · subst heq; exact hfi
      · exact ih (start + 1) hloop i (by omega) (by omega)

def checkPolyCoeffs (p d : Nat) (poly : List Nat) : Bool :=
  (poly.length == d) && poly.all (fun c => decide (c < p))

def checkFq2Params (c : Fq2Cert) : Bool :=
  decide (c.p ≥ 2) && decide (c.e ≥ 1) && (c.q == c.p ^ c.e) &&
  (c.m + 1 == c.q * c.q) && decide (c.m ≥ 1) && (c.charTwo == (c.p == 2)) &&
  checkPolyCoeffs c.p (2 * c.e) c.modLow && checkPolyCoeffs c.p (2 * c.e) c.primGen

def checkFq2Cert (c : Fq2Cert) : Bool :=
  let d := 2 * c.e
  let M := c.m + 1
  let tab := buildPolyTable c
  let toP (x : Nat) : List Nat := tab.getD x []
  let distinctOk := allFinBool M (fun x =>
    checkPolyCoeffs c.p d (toP x) &&
    allFinBool M (fun y => if x == y then true else !(toP x == toP y)))
  let unaryOk := allFinBool M (fun x =>
    (zAdd c.m c.zt 0 x == x) &&
    (zAdd c.m c.zt (zNeg c.m c.charTwo x) x == 0) &&
    (zMul c.m 1 x == x) &&
    (if x == 0 then true else zMul c.m x (zInv c.m x) == 1) &&
    (zConj c.m c.q (zConj c.m c.q x) == x) &&
    (toP (zConj c.m c.q x) == polyPowMod c.p d c.modLow (toP x) c.q) &&
    (toP (zNeg c.m c.charTwo x) == polyNeg c.p (toP x)))
  let binaryOk := allFinBool M (fun x =>
    allFinBool M (fun y =>
      let s := zAdd c.m c.zt x y
      let pr := zMul c.m x y
      (s == zAdd c.m c.zt y x) &&
      (pr == zMul c.m y x) &&
      (zConj c.m c.q s == zAdd c.m c.zt (zConj c.m c.q x) (zConj c.m c.q y)) &&
      (zConj c.m c.q pr == zMul c.m (zConj c.m c.q x) (zConj c.m c.q y)) &&
      (toP s == polyAdd c.p (toP x) (toP y)) &&
      (toP pr == polyMulMod c.p d c.modLow (toP x) (toP y))))
  checkFq2Params c && distinctOk && unaryOk && (zConj c.m c.q 1 == 1) && binaryOk

abbrev Fq2Elem (c : Fq2Cert) := Fin (c.m + 1)

def fq2ToPoly (c : Fq2Cert) (x : Fq2Elem c) : List Nat :=
  (buildPolyTable c).getD x.val []

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> simp at h ⊢

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> simp at h ⊢

private theorem beq_nat_eq {a b : Nat} (h : (a == b) = true) : a = b :=
  LawfulBEq.eq_of_beq h

private theorem beq_list_eq {a b : List Nat} (h : (a == b) = true) : a = b :=
  LawfulBEq.eq_of_beq h

theorem cert_m_pos {c : Fq2Cert} (hcert : checkFq2Cert c = true) : c.m > 0 := by
  unfold checkFq2Cert checkFq2Params at hcert
  have hpar := bool_and_left (bool_and_left (bool_and_left (bool_and_left hcert)))
  have hm1 : c.m ≥ 1 := of_decide_eq_true (bool_and_right (bool_and_left (bool_and_left (bool_and_left hpar))))
  omega

/--
Master Soundness Constructor for `checkFq2Cert`:
Constructs `HermitianFieldSpec (Fq2Elem c)` with transparent data fields (`rfl` reduction!).
-/
def buildHermitianField (c : Fq2Cert) (hcert : checkFq2Cert c = true) :
    HermitianFieldSpec (Fq2Elem c) :=
  let hm : c.m > 0 := cert_m_pos hcert
  { zero := ⟨0, by omega⟩
    one := ⟨1, by omega⟩
    add := fun a b => ⟨zAdd c.m c.zt a.val b.val, zAdd_lt hm c.zt a.isLt b.isLt⟩
    neg := fun a => ⟨zNeg c.m c.charTwo a.val, zNeg_lt hm c.charTwo a.isLt⟩
    mul := fun a b => ⟨zMul c.m a.val b.val, zMul_lt hm⟩
    inv := fun a => ⟨zInv c.m a.val, zInv_lt hm a.isLt⟩
    conj := fun a => ⟨zConj c.m c.q a.val, zConj_lt hm⟩
    add_assoc := fun a b d => by
      apply Fin.ext; dsimp only
      have hc := hcert; unfold checkFq2Cert at hc
      have hdist := bool_and_right (bool_and_left (bool_and_left (bool_and_left hc)))
      have hbin := bool_and_right hc
      have hToP_inj : ∀ {x y : Nat}, x < c.m + 1 → y < c.m + 1 →
          (buildPolyTable c).getD x [] = (buildPolyTable c).getD y [] → x = y := by
        intro x y hx hy hpeq
        by_cases hxy : x = y
        · exact hxy
        · have hxrow := allFinBool_sound hdist x hx
          have hycol := allFinBool_sound (bool_and_right hxrow) y hy
          rw [beq_false_of_ne hxy] at hycol
          have hpeqb : ((buildPolyTable c).getD x [] == (buildPolyTable c).getD y []) = true :=
            beq_iff_eq.mpr hpeq
          rw [hpeqb] at hycol
          contradiction
      have hAddPoly : ∀ {x y : Nat}, x < c.m + 1 → y < c.m + 1 →
          (buildPolyTable c).getD (zAdd c.m c.zt x y) [] =
          polyAdd c.p ((buildPolyTable c).getD x []) ((buildPolyTable c).getD y []) := by
        intro x y hx hy
        have hb := allFinBool_sound (allFinBool_sound hbin x hx) y hy
        exact beq_list_eq (bool_and_right (bool_and_left hb))
      apply hToP_inj
      · exact zAdd_lt hm c.zt (zAdd_lt hm c.zt a.isLt b.isLt) d.isLt
      · exact zAdd_lt hm c.zt a.isLt (zAdd_lt hm c.zt b.isLt d.isLt)
      · rw [hAddPoly (zAdd_lt hm c.zt a.isLt b.isLt) d.isLt,
            hAddPoly a.isLt b.isLt,
            hAddPoly a.isLt (zAdd_lt hm c.zt b.isLt d.isLt),
            hAddPoly b.isLt d.isLt,
            polyAdd_assoc c.p]
    add_comm := fun a b => by
      apply Fin.ext; dsimp only
      have hc := hcert; unfold checkFq2Cert at hc
      have hb := allFinBool_sound (allFinBool_sound (bool_and_right hc) a.val a.isLt) b.val b.isLt
      exact beq_nat_eq (bool_and_left (bool_and_left (bool_and_left (bool_and_left (bool_and_left hb)))))
    zero_add := fun a => by
      apply Fin.ext; dsimp only
      have hc := hcert; unfold checkFq2Cert at hc
      have hunary := bool_and_right (bool_and_left (bool_and_left hc))
      have hu := allFinBool_sound hunary a.val a.isLt
      exact beq_nat_eq (bool_and_left (bool_and_left (bool_and_left (bool_and_left (bool_and_left (bool_and_left hu))))))
    add_left_neg := fun a => by
      apply Fin.ext; dsimp only
      have hc := hcert; unfold checkFq2Cert at hc
      have hunary := bool_and_right (bool_and_left (bool_and_left hc))
      have hu := allFinBool_sound hunary a.val a.isLt
      exact beq_nat_eq (bool_and_right (bool_and_left (bool_and_left (bool_and_left (bool_and_left (bool_and_left hu))))))
    mul_assoc := fun a b d => by
      apply Fin.ext; dsimp only
      exact zMul_assoc c.m a.val b.val d.val
    mul_comm := fun a b => by
      apply Fin.ext; dsimp only
      have hc := hcert; unfold checkFq2Cert at hc
      have hb := allFinBool_sound (allFinBool_sound (bool_and_right hc) a.val a.isLt) b.val b.isLt
      exact beq_nat_eq (bool_and_right (bool_and_left (bool_and_left (bool_and_left (bool_and_left hb)))))
    one_mul := fun a => by
      apply Fin.ext; dsimp only
      have hc := hcert; unfold checkFq2Cert at hc
      have hunary := bool_and_right (bool_and_left (bool_and_left hc))
      have hu := allFinBool_sound hunary a.val a.isLt
      exact beq_nat_eq (bool_and_right (bool_and_left (bool_and_left (bool_and_left (bool_and_left hu)))))
    left_distrib := fun a b d => by
      apply Fin.ext; dsimp only
      exact zMul_left_distrib hm c.zt a.isLt b.isLt d.isLt
    zero_ne_one := by
      intro h
      have hv : (0 : Nat) = 1 := congrArg Fin.val h
      omega
    mul_inv_cancel := fun a ha => by
      apply Fin.ext; dsimp only
      have hc := hcert; unfold checkFq2Cert at hc
      have hunary := bool_and_right (bool_and_left (bool_and_left hc))
      have hu := allFinBool_sound hunary a.val a.isLt
      have hinv := bool_and_right (bool_and_left (bool_and_left (bool_and_left hu)))
      have hanz : (a.val == 0) = false := by
        apply beq_false_of_ne
        intro h0
        apply ha
        exact Fin.ext h0
      rw [hanz] at hinv
      exact beq_nat_eq hinv
    conj_add := fun a b => by
      apply Fin.ext; dsimp only
      have hc := hcert; unfold checkFq2Cert at hc
      have hb := allFinBool_sound (allFinBool_sound (bool_and_right hc) a.val a.isLt) b.val b.isLt
      exact beq_nat_eq (bool_and_right (bool_and_left (bool_and_left (bool_and_left hb))))
    conj_mul := fun a b => by
      apply Fin.ext; dsimp only
      have hc := hcert; unfold checkFq2Cert at hc
      have hb := allFinBool_sound (allFinBool_sound (bool_and_right hc) a.val a.isLt) b.val b.isLt
      exact beq_nat_eq (bool_and_right (bool_and_left (bool_and_left hb)))
    conj_conj := fun a => by
      apply Fin.ext; dsimp only
      have hc := hcert; unfold checkFq2Cert at hc
      have hunary := bool_and_right (bool_and_left (bool_and_left hc))
      have hu := allFinBool_sound hunary a.val a.isLt
      exact beq_nat_eq (bool_and_right (bool_and_left (bool_and_left hu)))
    conj_one := by
      apply Fin.ext; dsimp only
      have hc := hcert; unfold checkFq2Cert at hc
      exact beq_nat_eq (bool_and_right (bool_and_left hc)) }

/-- Formal Ring & Frobenius Conjugation Isomorphism Theorem to `𝔽_p[t]/(P(t))`. -/
theorem fq2ToPoly_isomorphism (c : Fq2Cert) (hcert : checkFq2Cert c = true) :
    let HF := buildHermitianField c hcert
    let d := 2 * c.e
    (∀ x y : Fq2Elem c, fq2ToPoly c x = fq2ToPoly c y → x = y) ∧
    (∀ x y : Fq2Elem c, fq2ToPoly c (HF.add x y) = polyAdd c.p (fq2ToPoly c x) (fq2ToPoly c y)) ∧
    (∀ x y : Fq2Elem c, fq2ToPoly c (HF.mul x y) = polyMulMod c.p d c.modLow (fq2ToPoly c x) (fq2ToPoly c y)) ∧
    (∀ x : Fq2Elem c, fq2ToPoly c (HF.conj x) = polyPowMod c.p d c.modLow (fq2ToPoly c x) c.q) := by
  have hc := hcert
  unfold checkFq2Cert at hc
  have hdist := bool_and_right (bool_and_left (bool_and_left (bool_and_left hc)))
  have hunary := bool_and_right (bool_and_left (bool_and_left hc))
  have hbin := bool_and_right hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hpeq
    apply Fin.ext
    by_cases hxy : x.val = y.val
    · exact hxy
    · have hxrow := allFinBool_sound hdist x.val x.isLt
      have hycol := allFinBool_sound (bool_and_right hxrow) y.val y.isLt
      rw [beq_false_of_ne hxy] at hycol
      have hpeqb : (fq2ToPoly c x == fq2ToPoly c y) = true := beq_iff_eq.mpr hpeq
      unfold fq2ToPoly at hpeqb
      rw [hpeqb] at hycol
      contradiction
  · intro x y
    dsimp only [fq2ToPoly, buildHermitianField]
    have hb := allFinBool_sound (allFinBool_sound hbin x.val x.isLt) y.val y.isLt
    exact beq_list_eq (bool_and_right (bool_and_left hb))
  · intro x y
    dsimp only [fq2ToPoly, buildHermitianField]
    have hb := allFinBool_sound (allFinBool_sound hbin x.val x.isLt) y.val y.isLt
    exact beq_list_eq (bool_and_right hb)
  · intro x
    dsimp only [fq2ToPoly, buildHermitianField]
    have hu := allFinBool_sound hunary x.val x.isLt
    exact beq_list_eq (bool_and_right (bool_and_left hu))

end AmeRecord
