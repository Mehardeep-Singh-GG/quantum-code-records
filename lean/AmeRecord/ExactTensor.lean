import AmeRecord.RationalSdp
import AmeRecord.MixedPhase

namespace AmeRecord
open RatQ

private theorem boolAndL' {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | exact rfl | exact Bool.noConfusion h

private theorem boolAndR' {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | exact rfl | exact Bool.noConfusion h

/-!
# Exact Algebraic Tensor Balanced-Cut Verifier (`AmeRecord.ExactTensor`)

Zero-dependency Lean 4.16.0 formalization (zero Mathlib, zero `sorry`, zero custom `axiom`,
zero `native_decide`) of Type D (`exact_algebraic_tensor`) quantum AME state certificates:
1. `HermitianRingSpec α` & `StarRingHom HA HB`: commutative rings with `0 ≠ 1` and an
   involutive ring automorphism `star`, closed under complexification `(a, b) ↦ a + b i`.
2. Exact number field `ℚ[x] / (m_α(x))` (`VecQ deg`) for any monic polynomial `m_α` of degree `deg ≥ 1`:
   proved `CommRingSpec`, `zero ≠ one`, algebraic substitution ring homomorphism `evalNF`,
   and self-certifying conjugation involution `star` (either nontrivial `conjPoly` satisfying
   `m_α(conj) = 0` and `conj(conj) = x`, or quadratic complexification `K[i]/(i^2 + 1)`).
3. Sparse balanced-cut matricization verifier `checkExactTensorAux`: verifies across ALL
   `C(n, ⌊n/2⌋)` balanced partitions `|A| = ⌊n/2⌋` that `M_A * M_A† = D_norm * I_{d^k}`
   with `D_norm ∈ ℚ_{>0}` and pairwise distinct tensor indices, proving `IsExactTensorAme`
   plus `isExactTensorAme_map` for functorial interpretation in `ℂ`.
-/

/-! ## 1. Involutive Commutative Rings (`HermitianRingSpec`) & Complexification -/

structure HermitianRingSpec (α : Type) extends CommRingSpec α where
  zero_ne_one : zero ≠ one
  star : α → α
  star_star : ∀ a, star (star a) = a
  star_one : star one = one
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_mul : ∀ a b, star (mul a b) = mul (star a) (star b)

namespace HermitianRingSpec

variable {α : Type} (HR : HermitianRingSpec α)

theorem star_zero : HR.star HR.zero = HR.zero := by
  have h : HR.add (HR.star HR.zero) (HR.star HR.zero) = HR.add (HR.star HR.zero) HR.zero := by
    calc HR.add (HR.star HR.zero) (HR.star HR.zero)
      _ = HR.star (HR.add HR.zero HR.zero) := (HR.star_add HR.zero HR.zero).symm
      _ = HR.star HR.zero := by rw [HR.zero_add]
      _ = HR.add (HR.star HR.zero) HR.zero := (HR.add_zero _).symm
  have h2 := congrArg (HR.add (HR.neg (HR.star HR.zero))) h
  rw [← HR.add_assoc, HR.add_left_neg, HR.zero_add,
      ← HR.add_assoc, HR.add_left_neg, HR.zero_add] at h2
  exact h2

theorem star_neg (a : α) : HR.star (HR.neg a) = HR.neg (HR.star a) := by
  have hsum : HR.add (HR.star a) (HR.star (HR.neg a)) = HR.zero := by
    rw [← HR.star_add, HR.add_right_neg, HR.star_zero]
  have h2 := congrArg (HR.add (HR.neg (HR.star a))) hsum
  rw [← HR.add_assoc, HR.add_left_neg, HR.zero_add, HR.add_zero] at h2
  exact h2

theorem star_sub (a b : α) : HR.star (HR.sub a b) = HR.sub (HR.star a) (HR.star b) := by
  dsimp only [CommRingSpec.sub]
  rw [HR.star_add, HR.star_neg]

theorem star_finSum (n : Nat) (f : Fin n → α) :
    HR.star (HR.finSum n f) = HR.finSum n (fun i => HR.star (f i)) := by
  induction n with
  | zero => exact HR.star_zero
  | succ m ih =>
    dsimp only [CommRingSpec.finSum]
    rw [HR.star_add, ih]

end HermitianRingSpec

def listSum {α : Type} (R : CommRingSpec α) : List α → α
  | [] => R.zero
  | x :: xs => R.add x (listSum R xs)

theorem listSum_append {α : Type} (R : CommRingSpec α) (xs ys : List α) :
    listSum R (xs ++ ys) = R.add (listSum R xs) (listSum R ys) := by
  induction xs with
  | nil => dsimp only [List.nil_append, listSum]; exact (R.zero_add _).symm
  | cons x xs ih =>
    dsimp only [List.cons_append, listSum]
    rw [ih, R.add_assoc]

theorem listSum_add_map {α β : Type} (R : CommRingSpec β) (f g : α → β) (xs : List α) :
    listSum R (xs.map (fun x => R.add (f x) (g x))) =
      R.add (listSum R (xs.map f)) (listSum R (xs.map g)) := by
  induction xs with
  | nil => dsimp only [List.map_nil, listSum]; exact (R.zero_add R.zero).symm
  | cons x xs ih =>
    dsimp only [List.map_cons, listSum]
    rw [ih]
    calc R.add (R.add (f x) (g x)) (R.add (listSum R (xs.map f)) (listSum R (xs.map g)))
      _ = R.add (f x) (R.add (g x) (R.add (listSum R (xs.map f)) (listSum R (xs.map g)))) := R.add_assoc _ _ _
      _ = R.add (f x) (R.add (listSum R (xs.map f)) (R.add (g x) (listSum R (xs.map g)))) := by
        congr 1; rw [← R.add_assoc, R.add_comm (g x) _, R.add_assoc]
      _ = R.add (R.add (f x) (listSum R (xs.map f))) (R.add (g x) (listSum R (xs.map g))) :=
        (R.add_assoc _ _ _).symm

theorem listSum_mul_left {α β : Type} (R : CommRingSpec β) (c : β) (f : α → β) (xs : List α) :
    listSum R (xs.map (fun x => R.mul c (f x))) = R.mul c (listSum R (xs.map f)) := by
  induction xs with
  | nil => dsimp only [List.map_nil, listSum]; exact (R.mul_zero c).symm
  | cons x xs ih =>
    dsimp only [List.map_cons, listSum]
    rw [ih, R.left_distrib]

theorem listSum_mul_right {α β : Type} (R : CommRingSpec β) (f : α → β) (c : β) (xs : List α) :
    listSum R (xs.map (fun x => R.mul (f x) c)) = R.mul (listSum R (xs.map f)) c := by
  induction xs with
  | nil => dsimp only [List.map_nil, listSum]; exact (R.zero_mul c).symm
  | cons x xs ih =>
    dsimp only [List.map_cons, listSum]
    rw [ih, R.right_distrib]

theorem listSum_zero_map {α β : Type} (R : CommRingSpec β) (f : α → β) (xs : List α)
    (hz : ∀ x ∈ xs, f x = R.zero) : listSum R (xs.map f) = R.zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.map_cons, listSum]
    rw [hz x (List.Mem.head _), ih (fun y hy => hz y (List.Mem.tail _ hy)), R.zero_add]

theorem listSum_ext_map {α β : Type} (R : CommRingSpec β) (f g : α → β) (xs : List α)
    (heq : ∀ x ∈ xs, f x = g x) : listSum R (xs.map f) = listSum R (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.map_cons, listSum]
    rw [heq x (List.Mem.head _), ih (fun y hy => heq y (List.Mem.tail _ hy))]

theorem listSum_flatMap {α β γ : Type} (R : CommRingSpec γ) (g : α → List β) (f : β → γ)
    (xs : List α) :
    listSum R ((xs.flatMap g).map f) = listSum R (xs.map (fun x => listSum R ((g x).map f))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change listSum R ((g x ++ xs.flatMap g).map f) = R.add (listSum R ((g x).map f)) (listSum R (xs.map (fun x => listSum R ((g x).map f))))
    rw [List.map_append, listSum_append, ih]

theorem star_listSum {α β : Type} (HR : HermitianRingSpec β) (f : α → β) (xs : List α) :
    HR.star (listSum HR.toCommRingSpec (xs.map f)) =
      listSum HR.toCommRingSpec (xs.map (fun x => HR.star (f x))) := by
  induction xs with
  | nil => exact HR.star_zero
  | cons x xs ih =>
    dsimp only [List.map_cons, listSum]
    rw [HR.star_add, ih]

def trivialHermitianRingSpec {α : Type} (R : CommRingSpec α) (hne : R.zero ≠ R.one) :
    HermitianRingSpec α where
  toCommRingSpec := R
  zero_ne_one := hne
  star := id
  star_star := fun _ => rfl
  star_one := rfl
  star_add := fun _ _ => rfl
  star_mul := fun _ _ => rfl

def complexPairCommRingSpec {α : Type} (R : CommRingSpec α) : CommRingSpec (α × α) where
  zero := (R.zero, R.zero)
  one := (R.one, R.zero)
  add := fun a b => (R.add a.1 b.1, R.add a.2 b.2)
  neg := fun a => (R.neg a.1, R.neg a.2)
  mul := fun a b =>
    (R.sub (R.mul a.1 b.1) (R.mul a.2 b.2), R.add (R.mul a.1 b.2) (R.mul a.2 b.1))
  add_assoc := fun a b c => Prod.ext (R.add_assoc _ _ _) (R.add_assoc _ _ _)
  add_comm := fun a b => Prod.ext (R.add_comm _ _) (R.add_comm _ _)
  zero_add := fun a => Prod.ext (R.zero_add _) (R.zero_add _)
  add_left_neg := fun a => Prod.ext (R.add_left_neg _) (R.add_left_neg _)
  mul_assoc := fun a b c => by
    apply Prod.ext
    · dsimp only [CommRingSpec.sub]
      rw [R.right_distrib, R.right_distrib, R.left_distrib, R.left_distrib,
          R.neg_mul, R.mul_neg, R.neg_add, R.neg_add,
          R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
      rw [R.add_assoc (R.mul a.1 (R.mul b.1 c.1)), R.add_assoc (R.mul a.1 (R.mul b.1 c.1))]
      congr 1
      rw [R.add_comm (R.neg (R.mul a.2 (R.mul b.2 c.1))) _,
          ← R.add_assoc (R.neg (R.mul a.1 (R.mul b.2 c.2))) (R.neg (R.mul a.2 (R.mul b.1 c.2))) _,
          R.add_comm (R.neg (R.mul a.1 (R.mul b.2 c.2))) _,
          R.add_assoc _ (R.neg (R.mul a.1 (R.mul b.2 c.2))) _,
          R.add_comm (R.neg (R.mul a.1 (R.mul b.2 c.2))) _]
    · dsimp only [CommRingSpec.sub]
      rw [R.right_distrib, R.right_distrib, R.left_distrib, R.left_distrib,
          R.neg_mul, R.mul_neg,
          R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
      rw [R.add_assoc (R.mul a.1 (R.mul b.1 c.2)), R.add_assoc (R.mul a.1 (R.mul b.1 c.2))]
      congr 1
      rw [R.add_comm (R.neg (R.mul a.2 (R.mul b.2 c.2))) (R.add (R.mul a.1 (R.mul b.2 c.1)) (R.mul a.2 (R.mul b.1 c.1)))]
      rw [R.add_assoc (R.mul a.1 (R.mul b.2 c.1)) (R.mul a.2 (R.mul b.1 c.1)) _]
  mul_comm := fun a b => by
    apply Prod.ext <;> dsimp only
    · dsimp only [CommRingSpec.sub]
      rw [R.mul_comm a.1 b.1, R.mul_comm a.2 b.2]
    · rw [R.mul_comm a.1 b.2, R.mul_comm a.2 b.1, R.add_comm]
  one_mul := fun a => by
    apply Prod.ext <;> dsimp only
    · dsimp only [CommRingSpec.sub]
      rw [R.one_mul, R.zero_mul, R.neg_zero, R.add_zero]
    · rw [R.one_mul, R.zero_mul, R.add_zero]
  left_distrib := fun a b c => by
    apply Prod.ext <;> dsimp only
    · dsimp only [CommRingSpec.sub]
      rw [R.left_distrib, R.left_distrib, R.neg_add,
          R.add_assoc (R.mul a.1 b.1), R.add_assoc (R.mul a.1 b.1)]
      congr 1
      rw [← R.add_assoc (R.mul a.1 c.1) (R.neg (R.mul a.2 b.2)) _,
          R.add_comm (R.mul a.1 c.1) (R.neg (R.mul a.2 b.2)),
          R.add_assoc (R.neg (R.mul a.2 b.2))]
    · rw [R.left_distrib, R.left_distrib,
          R.add_assoc (R.mul a.1 b.2), R.add_assoc (R.mul a.1 b.2)]
      congr 1
      rw [← R.add_assoc (R.mul a.1 c.2) (R.mul a.2 b.1) _,
          R.add_comm (R.mul a.1 c.2) (R.mul a.2 b.1),
          R.add_assoc (R.mul a.2 b.1)]

def complexPairHermitianRingSpec {α : Type} (HR : HermitianRingSpec α) :
    HermitianRingSpec (α × α) where
  toCommRingSpec := complexPairCommRingSpec HR.toCommRingSpec
  zero_ne_one := fun h => HR.zero_ne_one (congrArg Prod.fst h)
  star := fun a => (HR.star a.1, HR.neg (HR.star a.2))
  star_star := fun a => Prod.ext (HR.star_star a.1) (by dsimp only; rw [HR.star_neg, HR.neg_neg, HR.star_star])
  star_one := Prod.ext HR.star_one (by dsimp only [complexPairCommRingSpec]; rw [HR.star_zero, HR.neg_zero])
  star_add := fun a b => Prod.ext (HR.star_add a.1 b.1) (by dsimp only [complexPairCommRingSpec]; rw [HR.star_add, HR.neg_add])
  star_mul := fun a b => by
    apply Prod.ext <;> dsimp only [complexPairCommRingSpec, CommRingSpec.sub]
    · rw [HR.star_add, HR.star_neg, HR.star_mul, HR.star_mul, HR.neg_mul, HR.mul_neg, HR.neg_neg]
    · rw [HR.star_add, HR.star_mul, HR.star_mul, HR.neg_add, HR.mul_neg, HR.neg_mul]

structure StarRingHom {α β : Type} (HA : HermitianRingSpec α) (HB : HermitianRingSpec β) where
  toFun : α → β
  map_zero : toFun HA.zero = HB.zero
  map_one : toFun HA.one = HB.one
  map_add : ∀ x y, toFun (HA.add x y) = HB.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (HA.mul x y) = HB.mul (toFun x) (toFun y)
  map_star : ∀ x, toFun (HA.star x) = HB.star (toFun x)

theorem StarRingHom.map_finSum {α β : Type} {HA : HermitianRingSpec α} {HB : HermitianRingSpec β}
    (φ : StarRingHom HA HB) (n : Nat) (f : Fin n → α) :
    φ.toFun (HA.finSum n f) = HB.finSum n (fun i => φ.toFun (f i)) := by
  induction n with
  | zero => exact φ.map_zero
  | succ m ih =>
    dsimp only [CommRingSpec.finSum]
    rw [φ.map_add, ih]

theorem StarRingHom.map_neg {α β : Type} {HA : HermitianRingSpec α} {HB : HermitianRingSpec β}
    (φ : StarRingHom HA HB) (a : α) : φ.toFun (HA.neg a) = HB.neg (φ.toFun a) := by
  have hsum : HB.add (φ.toFun a) (φ.toFun (HA.neg a)) = HB.zero := by
    rw [← φ.map_add, HA.add_right_neg, φ.map_zero]
  have h2 := congrArg (HB.add (HB.neg (φ.toFun a))) hsum
  rw [← HB.add_assoc, HB.add_left_neg, HB.zero_add, HB.add_zero] at h2
  exact h2

theorem StarRingHom.map_listSum {α β : Type} {HA : HermitianRingSpec α} {HB : HermitianRingSpec β}
    (φ : StarRingHom HA HB) (xs : List α) :
    φ.toFun (listSum HA.toCommRingSpec xs) = listSum HB.toCommRingSpec (xs.map φ.toFun) := by
  induction xs with
  | nil => exact φ.map_zero
  | cons x xs ih =>
    dsimp only [listSum, List.map_cons]
    rw [φ.map_add, ih]

/-! ## 2. Exact Number Field `ℚ[x] / (m_α(x))` via Companion Horner Reduction -/

abbrev PolyQ := List RatQ

def pCoeff : PolyQ → Nat → RatQ
  | [], _ => QSpec.zero
  | c :: _, 0 => c
  | _ :: ps, n + 1 => pCoeff ps n

def pEqv (p q : PolyQ) : Prop := ∀ n : Nat, pCoeff p n = pCoeff q n

theorem pEqv_refl (p : PolyQ) : pEqv p p := fun _ => rfl
theorem pEqv_symm {p q : PolyQ} (h : pEqv p q) : pEqv q p := fun n => (h n).symm
theorem pEqv_trans {p q r : PolyQ} (hpq : pEqv p q) (hqr : pEqv q r) : pEqv p r :=
  fun n => (hpq n).trans (hqr n)

def pAdd : PolyQ → PolyQ → PolyQ
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => QSpec.add a b :: pAdd ps qs

def pSmul (c : RatQ) (p : PolyQ) : PolyQ := p.map (QSpec.mul c)

def pMul : PolyQ → PolyQ → PolyQ
  | [], _ => []
  | a :: ps, q => pAdd (pSmul a q) (QSpec.zero :: pMul ps q)

theorem pCoeff_pAdd (p q : PolyQ) (n : Nat) :
    pCoeff (pAdd p q) n = QSpec.add (pCoeff p n) (pCoeff q n) := by
  induction p generalizing q n with
  | nil =>
    cases q <;> dsimp only [pAdd, pCoeff] <;> exact (QSpec.zero_add _).symm
  | cons a ps ih =>
    cases q with
    | nil =>
      dsimp only [pAdd, pCoeff]
      change pCoeff (a :: ps) n = QSpec.add (pCoeff (a :: ps) n) QSpec.zero
      exact (QSpec.add_zero _).symm
    | cons b qs =>
      cases n with
      | zero => rfl
      | succ m => exact ih qs m

theorem pCoeff_pSmul (c : RatQ) (p : PolyQ) (n : Nat) :
    pCoeff (pSmul c p) n = QSpec.mul c (pCoeff p n) := by
  induction p generalizing n with
  | nil => dsimp only [pSmul, List.map_nil, pCoeff]; exact (QSpec.mul_zero c).symm
  | cons a ps ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

theorem pAdd_comm_eqv (p q : PolyQ) : pEqv (pAdd p q) (pAdd q p) := fun n => by
  rw [pCoeff_pAdd, pCoeff_pAdd, QSpec.add_comm]

theorem pAdd_assoc_eqv (p q r : PolyQ) : pEqv (pAdd (pAdd p q) r) (pAdd p (pAdd q r)) := fun n => by
  rw [pCoeff_pAdd, pCoeff_pAdd, pCoeff_pAdd, pCoeff_pAdd, QSpec.add_assoc]

theorem pAdd_resp {p p' q q' : PolyQ} (hp : pEqv p p') (hq : pEqv q q') :
    pEqv (pAdd p q) (pAdd p' q') := fun n => by
  rw [pCoeff_pAdd, pCoeff_pAdd, hp n, hq n]

theorem pSmul_resp (c : RatQ) {p p' : PolyQ} (hp : pEqv p p') :
    pEqv (pSmul c p) (pSmul c p') := fun n => by
  rw [pCoeff_pSmul, pCoeff_pSmul, hp n]

theorem pMul_resp_right (p : PolyQ) {q q' : PolyQ} (hq : pEqv q q') :
    pEqv (pMul p q) (pMul p q') := by
  induction p with
  | nil => exact pEqv_refl []
  | cons a ps ih =>
    dsimp only [pMul]
    apply pAdd_resp (pSmul_resp a hq)
    intro n; cases n with
    | zero => rfl
    | succ m => exact ih m

theorem pMul_nil_right (p : PolyQ) : pEqv (pMul p []) [] := by
  induction p with
  | nil => exact pEqv_refl []
  | cons a ps ih =>
    dsimp only [pMul, pSmul, List.map_nil, pAdd]
    intro n; cases n with
    | zero => rfl
    | succ m => exact ih m

theorem pMul_left_distrib_eqv (p q r : PolyQ) :
    pEqv (pMul p (pAdd q r)) (pAdd (pMul p q) (pMul p r)) := by
  induction p with
  | nil => intro n; rfl
  | cons a ps ih =>
    intro n
    change pCoeff (pAdd (pSmul a (pAdd q r)) (QSpec.zero :: pMul ps (pAdd q r))) n =
           pCoeff (pAdd (pAdd (pSmul a q) (QSpec.zero :: pMul ps q))
                        (pAdd (pSmul a r) (QSpec.zero :: pMul ps r))) n
    rw [pCoeff_pAdd, pCoeff_pAdd, pCoeff_pAdd, pCoeff_pAdd, pCoeff_pSmul, pCoeff_pSmul, pCoeff_pSmul,
        pCoeff_pAdd, QSpec.left_distrib]
    cases n with
    | zero =>
      dsimp only [pCoeff]
      rw [QSpec.add_zero, QSpec.add_zero, QSpec.add_zero]
    | succ m =>
      dsimp only [pCoeff]
      rw [ih m, pCoeff_pAdd, QSpec.add_assoc, QSpec.add_assoc]
      congr 1
      rw [← QSpec.add_assoc (QSpec.mul a (pCoeff r (m + 1))),
          QSpec.add_comm (QSpec.mul a (pCoeff r (m + 1))),
          QSpec.add_assoc]

theorem pMul_right_distrib_eqv (p q r : PolyQ) :
    pEqv (pMul (pAdd p q) r) (pAdd (pMul p r) (pMul q r)) := by
  induction p generalizing q with
  | nil =>
    intro n
    cases q with
    | nil => rw [pCoeff_pAdd]; dsimp only [pAdd, pMul, pCoeff]; exact (QSpec.zero_add _).symm
    | cons _ _ => rw [pCoeff_pAdd]; dsimp only [pAdd, pMul, pCoeff]; exact (QSpec.zero_add _).symm
  | cons a ps ih =>
    cases q with
    | nil =>
      intro n
      rw [pCoeff_pAdd]; dsimp only [pAdd, pMul, pCoeff]
      change pCoeff (pAdd (pSmul a r) (QSpec.zero :: pMul ps r)) n =
             QSpec.add (pCoeff (pAdd (pSmul a r) (QSpec.zero :: pMul ps r)) n) QSpec.zero
      exact (QSpec.add_zero _).symm
    | cons b qs =>
      intro n
      change pCoeff (pAdd (pSmul (QSpec.add a b) r) (QSpec.zero :: pMul (pAdd ps qs) r)) n =
             pCoeff (pAdd (pAdd (pSmul a r) (QSpec.zero :: pMul ps r))
                          (pAdd (pSmul b r) (QSpec.zero :: pMul qs r))) n
      rw [pCoeff_pAdd, pCoeff_pAdd, pCoeff_pAdd, pCoeff_pAdd, pCoeff_pSmul, pCoeff_pSmul,
          pCoeff_pSmul, QSpec.right_distrib]
      cases n with
      | zero =>
        dsimp only [pCoeff]
        rw [QSpec.add_zero, QSpec.add_zero, QSpec.add_zero]
      | succ m =>
        dsimp only [pCoeff]
        rw [ih qs m, pCoeff_pAdd, QSpec.add_assoc, QSpec.add_assoc]
        congr 1
        rw [← QSpec.add_assoc (QSpec.mul b (pCoeff r (m + 1))),
            QSpec.add_comm (QSpec.mul b (pCoeff r (m + 1))),
            QSpec.add_assoc]

theorem pMul_zero_cons_right (p q : PolyQ) :
    pEqv (pMul p (QSpec.zero :: q)) (QSpec.zero :: pMul p q) := by
  induction p with
  | nil => intro n; cases n <;> rfl
  | cons a ps ih =>
    dsimp only [pMul]
    intro n
    rw [pCoeff_pAdd]
    cases n with
    | zero =>
      dsimp only [pSmul, List.map_cons, pCoeff]
      change QSpec.add (QSpec.mul a QSpec.zero) QSpec.zero = QSpec.zero
      rw [QSpec.mul_zero, QSpec.zero_add]
    | succ m =>
      dsimp only [pCoeff]
      rw [pCoeff_pSmul, ih m, pCoeff_pAdd, pCoeff_pSmul]
      rfl

theorem pMul_resp_left {p p' : PolyQ} (hp : pEqv p p') (q : PolyQ) :
    pEqv (pMul p q) (pMul p' q) := by
  induction p generalizing p' with
  | nil =>
    induction p' with
    | nil => exact pEqv_refl []
    | cons b ps' ih' =>
      have hb : b = QSpec.zero := (hp 0).symm
      have hps : pEqv [] ps' := fun m => hp (m + 1)
      have hrec := ih' hps
      dsimp only [pMul]
      intro n
      rw [pCoeff_pAdd, pCoeff_pSmul, hb, QSpec.zero_mul, QSpec.zero_add]
      cases n with
      | zero => rfl
      | succ m => exact hrec m
  | cons a ps ih =>
    cases p' with
    | nil =>
      have ha : a = QSpec.zero := hp 0
      have hps : pEqv ps [] := fun m => hp (m + 1)
      have hrec := ih hps
      dsimp only [pMul]
      intro n
      rw [pCoeff_pAdd, pCoeff_pSmul, ha, QSpec.zero_mul, QSpec.zero_add]
      cases n with
      | zero => rfl
      | succ m => exact hrec m
    | cons b ps' =>
      have hab : a = b := hp 0
      have hrec := ih (fun m => hp (m + 1))
      dsimp only [pMul]
      intro n
      rw [pCoeff_pAdd, pCoeff_pAdd, pCoeff_pSmul, pCoeff_pSmul, hab]
      congr 1
      cases n with
      | zero => rfl
      | succ m => exact hrec m

theorem pMul_smul_right (c : RatQ) (p q : PolyQ) :
    pEqv (pMul p (pSmul c q)) (pSmul c (pMul p q)) := by
  induction p with
  | nil => intro n; rw [pCoeff_pSmul]; dsimp only [pMul, pCoeff]; exact (QSpec.mul_zero c).symm
  | cons a ps ih =>
    dsimp only [pMul]
    intro n
    rw [pCoeff_pSmul, pCoeff_pAdd, pCoeff_pAdd, pCoeff_pSmul, pCoeff_pSmul, QSpec.left_distrib]
    congr 1
    · rw [← QSpec.mul_assoc, QSpec.mul_comm a c, QSpec.mul_assoc, pCoeff_pSmul]
    · cases n with
      | zero => dsimp only [pCoeff]; exact (QSpec.mul_zero c).symm
      | succ m => dsimp only [pCoeff]; rw [ih m, pCoeff_pSmul]

theorem pMul_smul_left (c : RatQ) (p q : PolyQ) :
    pEqv (pMul (pSmul c p) q) (pSmul c (pMul p q)) := by
  induction p with
  | nil => intro n; rw [pCoeff_pSmul]; dsimp only [pMul, pCoeff]; exact (QSpec.mul_zero c).symm
  | cons a ps ih =>
    intro n
    change pCoeff (pAdd (pSmul (QSpec.mul c a) q) (QSpec.zero :: pMul (pSmul c ps) q)) n =
           pCoeff (pSmul c (pAdd (pSmul a q) (QSpec.zero :: pMul ps q))) n
    rw [pCoeff_pAdd, pCoeff_pSmul, pCoeff_pSmul, pCoeff_pAdd, pCoeff_pSmul, QSpec.left_distrib]
    congr 1
    · exact QSpec.mul_assoc c a (pCoeff q n)
    · cases n with
      | zero => dsimp only [pCoeff]; exact (QSpec.mul_zero c).symm
      | succ m =>
        dsimp only [pCoeff]
        rw [ih m, pCoeff_pSmul]

theorem pMul_assoc_eqv (p q r : PolyQ) : pEqv (pMul (pMul p q) r) (pMul p (pMul q r)) := by
  induction p with
  | nil => exact pEqv_refl []
  | cons a ps ih =>
    dsimp only [pMul]
    apply pEqv_trans (pMul_right_distrib_eqv (pSmul a q) (QSpec.zero :: pMul ps q) r)
    apply pAdd_resp
    · exact pMul_smul_left a q r
    · have h0 : pEqv (pMul (QSpec.zero :: pMul ps q) r) (QSpec.zero :: pMul (pMul ps q) r) := by
        dsimp only [pMul]
        intro n
        rw [pCoeff_pAdd, pCoeff_pSmul, QSpec.zero_mul, QSpec.zero_add]
      apply pEqv_trans h0
      intro n; cases n with
      | zero => rfl
      | succ m => exact ih m

theorem pMul_single_right (a : RatQ) (p : PolyQ) :
    pEqv (pMul p [a]) (pSmul a p) := by
  induction p with
  | nil => intro n; rfl
  | cons b ps ih =>
    intro n
    change pCoeff (pAdd (pSmul b [a]) (QSpec.zero :: pMul ps [a])) n =
           pCoeff (pSmul a (b :: ps)) n
    rw [pCoeff_pAdd, pCoeff_pSmul, pCoeff_pSmul]
    cases n with
    | zero =>
      dsimp only [pCoeff]
      rw [QSpec.mul_comm b a, QSpec.add_zero]
    | succ m =>
      dsimp only [pCoeff]
      rw [QSpec.mul_zero, QSpec.zero_add, ih m, pCoeff_pSmul]

theorem pMul_comm_eqv (p q : PolyQ) : pEqv (pMul p q) (pMul q p) := by
  induction p with
  | nil => exact pEqv_symm (pMul_nil_right q)
  | cons a ps ih =>
    dsimp only [pMul]
    have hqSplit : pEqv (a :: ps) (pAdd [a] (QSpec.zero :: ps)) := fun n => by
      rw [pCoeff_pAdd]
      cases n with
      | zero => dsimp only [pCoeff]; exact (QSpec.add_zero a).symm
      | succ m => dsimp only [pCoeff]; exact (QSpec.zero_add _).symm
    apply pEqv_symm
    apply pEqv_trans (pMul_resp_right q hqSplit)
    apply pEqv_trans (pMul_left_distrib_eqv q [a] (QSpec.zero :: ps))
    apply pAdd_resp
    · exact pMul_single_right a q
    · apply pEqv_trans (pMul_zero_cons_right q ps)
      intro n; cases n with
      | zero => rfl
      | succ m => exact (ih m).symm

theorem pMul_one_left_eqv (p : PolyQ) : pEqv (pMul [QSpec.one] p) p := fun n => by
  dsimp only [pMul]
  rw [pCoeff_pAdd, pCoeff_pSmul, QSpec.one_mul]
  cases n <;> exact QSpec.add_zero _

/-! ### Canonical Reduced `VecQ deg` Ring Operations -/

abbrev VecQ (deg : Nat) := Fin deg → RatQ

def zeroVecQ (deg : Nat) : VecQ deg := fun _ => QSpec.zero

def e0VecQ (deg : Nat) : VecQ deg := fun j => if j.val == 0 then QSpec.one else QSpec.zero

def addVecQ {deg : Nat} (u v : VecQ deg) : VecQ deg := fun j => QSpec.add (u j) (v j)

def negVecQ {deg : Nat} (u : VecQ deg) : VecQ deg := fun j => QSpec.neg (u j)

def smulVecQ {deg : Nat} (c : RatQ) (u : VecQ deg) : VecQ deg := fun j => QSpec.mul c (u j)

def mulXQ {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) (v : VecQ deg) : VecQ deg :=
  fun j =>
    let shifted :=
      if hj : j.val = 0 then QSpec.zero else v ⟨j.val - 1, by omega⟩
    QSpec.add shifted (QSpec.mul (v ⟨deg - 1, by omega⟩) (t j))

theorem mulXQ_add {deg : Nat} (hd : 1 ≤ deg) (t u v : VecQ deg) :
    mulXQ hd t (addVecQ u v) = addVecQ (mulXQ hd t u) (mulXQ hd t v) := by
  funext j
  dsimp only [mulXQ, addVecQ]
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceDIte, QSpec.zero_add, QSpec.right_distrib]
  · simp only [hj, ↓reduceDIte, QSpec.right_distrib]
    rw [QSpec.add_assoc, QSpec.add_assoc]
    congr 1
    rw [← QSpec.add_assoc (v ⟨j.val - 1, _⟩), QSpec.add_comm (v ⟨j.val - 1, _⟩), QSpec.add_assoc]

theorem mulXQ_smul {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) (c : RatQ) (v : VecQ deg) :
    mulXQ hd t (smulVecQ c v) = smulVecQ c (mulXQ hd t v) := by
  funext j
  dsimp only [mulXQ, smulVecQ]
  rw [QSpec.left_distrib]
  congr 1
  · by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte]; exact (QSpec.mul_zero c).symm
    · simp only [hj, ↓reduceDIte]
  · exact QSpec.mul_assoc c _ _

theorem mulXQ_zero {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) :
    mulXQ hd t (zeroVecQ deg) = zeroVecQ deg := by
  funext j
  dsimp only [mulXQ, zeroVecQ]
  by_cases hj : j.val = 0 <;> simp only [hj, ↓reduceDIte, QSpec.zero_mul, QSpec.zero_add]

def redQ {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) : PolyQ → VecQ deg
  | [] => zeroVecQ deg
  | c :: ps => addVecQ (smulVecQ c (e0VecQ deg)) (mulXQ hd t (redQ hd t ps))

def actPolyQ {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) : PolyQ → VecQ deg → VecQ deg
  | [], _ => zeroVecQ deg
  | c :: ps, v => addVecQ (smulVecQ c v) (mulXQ hd t (actPolyQ hd t ps v))

def finToList {α : Type} : {n : Nat} → (Fin n → α) → List α
  | 0, _ => []
  | _ + 1, f => f 0 :: finToList (fun i => f i.succ)

theorem finToList_length {α : Type} {n : Nat} (f : Fin n → α) : (finToList f).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => dsimp only [finToList, List.length_cons]; rw [ih]

def listGetD {α : Type} (d0 : α) : List α → Nat → α
  | [], _ => d0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetD d0 xs k

theorem finToList_listGetD {α : Type} (d0 : α) {n : Nat} (f : Fin n → α) (k : Nat) :
    listGetD d0 (finToList f) k = if hk : k < n then f ⟨k, hk⟩ else d0 := by
  induction n generalizing k with
  | zero =>
    have hnot : ¬ (k < 0) := Nat.not_lt_zero k
    rw [dif_neg hnot]; cases k <;> rfl
  | succ m ih =>
    dsimp only [finToList]
    cases k with
    | zero =>
      have hlt : 0 < m + 1 := Nat.succ_pos m
      rw [dif_pos hlt]; rfl
    | succ k' =>
      dsimp only [listGetD]
      rw [ih (fun i => f i.succ) k']
      by_cases hlt : k' < m
      · have hlt2 : k' + 1 < m + 1 := Nat.succ_lt_succ hlt
        rw [dif_pos hlt, dif_pos hlt2]; rfl
      · have hlt2 : ¬ (k' + 1 < m + 1) := by omega
        rw [dif_neg hlt, dif_neg hlt2]

theorem pCoeff_finToList {n : Nat} (f : Fin n → RatQ) (k : Nat) :
    pCoeff (finToList f) k = if hk : k < n then f ⟨k, hk⟩ else QSpec.zero := by
  induction n generalizing k with
  | zero =>
    have hnot : ¬ (k < 0) := Nat.not_lt_zero k
    rw [dif_neg hnot]; cases k <;> rfl
  | succ m ih =>
    dsimp only [finToList]
    cases k with
    | zero =>
      have hlt : 0 < m + 1 := Nat.succ_pos m
      rw [dif_pos hlt]; rfl
    | succ k' =>
      dsimp only [pCoeff]
      rw [ih (fun i => f i.succ) k']
      by_cases hlt : k' < m
      · have hlt2 : k' + 1 < m + 1 := Nat.succ_lt_succ hlt
        rw [dif_pos hlt, dif_pos hlt2]; rfl
      · have hlt2 : ¬ (k' + 1 < m + 1) := by omega
        rw [dif_neg hlt, dif_neg hlt2]

theorem addVecQ_zero_left {deg : Nat} (u : VecQ deg) : addVecQ (zeroVecQ deg) u = u := by
  funext j; exact QSpec.zero_add _

theorem addVecQ_comm {deg : Nat} (u v : VecQ deg) : addVecQ u v = addVecQ v u := by
  funext j; exact QSpec.add_comm _ _

theorem addVecQ_assoc {deg : Nat} (u v w : VecQ deg) :
    addVecQ (addVecQ u v) w = addVecQ u (addVecQ v w) := by
  funext j; exact QSpec.add_assoc _ _ _

theorem smulVecQ_zero {deg : Nat} (u : VecQ deg) : smulVecQ QSpec.zero u = zeroVecQ deg := by
  funext j; exact QSpec.zero_mul _

theorem smulVecQ_one {deg : Nat} (u : VecQ deg) : smulVecQ QSpec.one u = u := by
  funext j; exact QSpec.one_mul _

theorem smulVecQ_add {deg : Nat} (c d : RatQ) (u : VecQ deg) :
    smulVecQ (QSpec.add c d) u = addVecQ (smulVecQ c u) (smulVecQ d u) := by
  funext j; exact QSpec.right_distrib _ _ _

theorem smulVecQ_dist {deg : Nat} (c : RatQ) (u v : VecQ deg) :
    smulVecQ c (addVecQ u v) = addVecQ (smulVecQ c u) (smulVecQ c v) := by
  funext j; exact QSpec.left_distrib _ _ _

theorem redQ_pAdd {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) (p q : PolyQ) :
    redQ hd t (pAdd p q) = addVecQ (redQ hd t p) (redQ hd t q) := by
  induction p generalizing q with
  | nil =>
    cases q <;> dsimp only [pAdd, redQ] <;> exact (addVecQ_zero_left _).symm
  | cons a ps ih =>
    cases q with
    | nil =>
      change redQ hd t (a :: ps) = addVecQ (redQ hd t (a :: ps)) (zeroVecQ deg)
      rw [addVecQ_comm, addVecQ_zero_left]
    | cons b qs =>
      dsimp only [pAdd, redQ]
      rw [ih qs, mulXQ_add, smulVecQ_add]
      rw [addVecQ_assoc, addVecQ_assoc]
      congr 1
      rw [← addVecQ_assoc (smulVecQ b _), addVecQ_comm (smulVecQ b _), addVecQ_assoc]

theorem redQ_pSmul {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) (c : RatQ) (p : PolyQ) :
    redQ hd t (pSmul c p) = smulVecQ c (redQ hd t p) := by
  induction p with
  | nil =>
    dsimp only [pSmul, List.map_nil, redQ]
    funext j; exact (QSpec.mul_zero c).symm
  | cons a ps ih =>
    change redQ hd t (QSpec.mul c a :: pSmul c ps) = _
    dsimp only [redQ]
    rw [ih, mulXQ_smul, smulVecQ_dist]
    funext j; dsimp only [addVecQ, smulVecQ]
    rw [QSpec.mul_assoc]

theorem redQ_pEqv {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) {p q : PolyQ}
    (hpq : pEqv p q) : redQ hd t p = redQ hd t q := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons b qs ihq =>
      have hb : b = QSpec.zero := (hpq 0).symm
      have hqs := ihq (fun m => hpq (m + 1))
      dsimp only [redQ] at hqs ⊢
      rw [hb, smulVecQ_zero, ← hqs, mulXQ_zero, addVecQ_zero_left]
  | cons a ps ih =>
    cases q with
    | nil =>
      have ha : a = QSpec.zero := hpq 0
      have hps := @ih [] (fun m => hpq (m + 1))
      dsimp only [redQ] at hps ⊢
      rw [ha, smulVecQ_zero, hps, mulXQ_zero, addVecQ_zero_left]
    | cons b qs =>
      have hab : a = b := hpq 0
      have hrec := ih (fun m => hpq (m + 1))
      dsimp only [redQ]
      rw [hab, hrec]

theorem redQ_pMul {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) (p q : PolyQ) :
    redQ hd t (pMul p q) = actPolyQ hd t p (redQ hd t q) := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    dsimp only [pMul, actPolyQ]
    rw [redQ_pAdd, redQ_pSmul]
    congr 1
    dsimp only [redQ]
    rw [smulVecQ_zero, addVecQ_zero_left, ih]

theorem redQ_toPoly {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) (v : VecQ deg) :
    redQ hd t (finToList v) = v := by
  have aux : ∀ (m : Nat) (hm : m ≤ deg) (f : Fin m → RatQ),
      redQ hd t (finToList f) = fun j : Fin deg => if h : j.val < m then f ⟨j.val, h⟩ else QSpec.zero := by
    intro m
    induction m with
    | zero =>
      intro _ f
      funext j
      have hnot : ¬ (j.val < 0) := Nat.not_lt_zero j.val
      dsimp only [finToList, redQ, zeroVecQ]; rw [dif_neg hnot]
    | succ k ih =>
      intro hk f
      dsimp only [finToList, redQ]
      have hk1 : k ≤ deg := by omega
      rw [ih hk1 (fun i => f i.succ)]
      funext j
      dsimp only [addVecQ, smulVecQ, e0VecQ, mulXQ]
      have hlast : ¬ (deg - 1 < k) := by omega
      rw [dif_neg hlast, QSpec.zero_mul, QSpec.add_zero]
      by_cases hj : j.val = 0
      · have hlt : 0 < k + 1 := Nat.succ_pos k
        have h00 : ((0 : Nat) == 0) = true := rfl
        rw [hj]; simp only [h00, ↓reduceIte, ↓reduceDIte, QSpec.mul_one, QSpec.add_zero, dif_pos hlt]
        apply congrArg f; apply Fin.ext; rfl
      · have hj0 : (j.val == 0) = false := beq_false_of_ne hj
        simp only [hj, hj0, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, QSpec.mul_zero, QSpec.zero_add]
        by_cases hjm : j.val - 1 < k
        · have hlt : j.val < k + 1 := by omega
          rw [dif_pos hjm, dif_pos hlt]
          congr 1; apply Fin.ext; dsimp only [Fin.succ]; omega
        · have hlt : ¬ (j.val < k + 1) := by omega
          rw [dif_neg hjm, dif_neg hlt]
  rw [aux deg (Nat.le_refl deg) v]
  funext j
  rw [dif_pos j.isLt]

def vMulQ {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) (u v : VecQ deg) : VecQ deg :=
  actPolyQ hd t (finToList u) v

theorem vMulQ_red {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) (p q : PolyQ) :
    vMulQ hd t (redQ hd t p) (redQ hd t q) = redQ hd t (pMul p q) := by
  dsimp only [vMulQ]
  rw [← redQ_pMul hd t (finToList (redQ hd t p)) q]
  rw [redQ_pEqv hd t (pMul_comm_eqv _ q), redQ_pMul, redQ_toPoly, ← redQ_pMul]
  exact redQ_pEqv hd t (pMul_comm_eqv q p)

def nfCommRingSpec {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) : CommRingSpec (VecQ deg) where
  zero := zeroVecQ deg
  one := e0VecQ deg
  add := addVecQ
  neg := negVecQ
  mul := vMulQ hd t
  add_assoc := fun u v w => addVecQ_assoc u v w
  add_comm := fun u v => addVecQ_comm u v
  zero_add := fun u => addVecQ_zero_left u
  add_left_neg := fun u => by funext j; exact QSpec.add_left_neg _
  mul_assoc := fun u v w => by
    calc vMulQ hd t (vMulQ hd t u v) w
      _ = vMulQ hd t (vMulQ hd t (redQ hd t (finToList u)) (redQ hd t (finToList v)))
              (redQ hd t (finToList w)) := by
        rw [redQ_toPoly, redQ_toPoly, redQ_toPoly]
      _ = redQ hd t (pMul (pMul (finToList u) (finToList v)) (finToList w)) := by
        rw [vMulQ_red, vMulQ_red]
      _ = redQ hd t (pMul (finToList u) (pMul (finToList v) (finToList w))) :=
        redQ_pEqv hd t (pMul_assoc_eqv _ _ _)
      _ = vMulQ hd t u (vMulQ hd t v w) := by
        rw [← vMulQ_red, ← vMulQ_red, redQ_toPoly, redQ_toPoly, redQ_toPoly]
  mul_comm := fun u v => by
    calc vMulQ hd t u v
      _ = vMulQ hd t (redQ hd t (finToList u)) (redQ hd t (finToList v)) := by
        rw [redQ_toPoly, redQ_toPoly]
      _ = redQ hd t (pMul (finToList u) (finToList v)) := vMulQ_red hd t _ _
      _ = redQ hd t (pMul (finToList v) (finToList u)) := redQ_pEqv hd t (pMul_comm_eqv _ _)
      _ = vMulQ hd t v u := by
        rw [← vMulQ_red, redQ_toPoly, redQ_toPoly]
  one_mul := fun u => by
    have he0 : e0VecQ deg = redQ hd t [QSpec.one] := by
      dsimp only [redQ]; rw [mulXQ_zero]; funext j
      dsimp only [addVecQ, smulVecQ, zeroVecQ, e0VecQ]; rw [QSpec.one_mul, QSpec.add_zero]
    calc vMulQ hd t (e0VecQ deg) u
      _ = vMulQ hd t (redQ hd t [QSpec.one]) (redQ hd t (finToList u)) := by
        rw [he0, redQ_toPoly]
      _ = redQ hd t (pMul [QSpec.one] (finToList u)) := vMulQ_red hd t _ _
      _ = redQ hd t (finToList u) := redQ_pEqv hd t (pMul_one_left_eqv _)
      _ = u := redQ_toPoly hd t u
  left_distrib := fun u v w => by
    calc vMulQ hd t u (addVecQ v w)
      _ = vMulQ hd t (redQ hd t (finToList u)) (redQ hd t (pAdd (finToList v) (finToList w))) := by
        rw [redQ_pAdd, redQ_toPoly, redQ_toPoly, redQ_toPoly]
      _ = redQ hd t (pMul (finToList u) (pAdd (finToList v) (finToList w))) := vMulQ_red hd t _ _
      _ = redQ hd t (pAdd (pMul (finToList u) (finToList v)) (pMul (finToList u) (finToList w))) :=
        redQ_pEqv hd t (pMul_left_distrib_eqv _ _ _)
      _ = addVecQ (vMulQ hd t u v) (vMulQ hd t u w) := by
        rw [redQ_pAdd, ← vMulQ_red, ← vMulQ_red, redQ_toPoly, redQ_toPoly, redQ_toPoly]

theorem nfCommRingSpec_zero_ne_one {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) :
    (nfCommRingSpec hd t).zero ≠ (nfCommRingSpec hd t).one := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  dsimp only [nfCommRingSpec, zeroVecQ, e0VecQ] at h0
  exact QSpec.zero_ne_one h0

/-! ### Algebraic Evaluation Homomorphism & Self-Certifying Conjugation -/

def minPolyOfT {deg : Nat} (t : VecQ deg) : PolyQ :=
  finToList (fun j => QSpec.neg (t j)) ++ [QSpec.one]

theorem pCoeff_append_single (xs : PolyQ) (a : RatQ) (n : Nat) :
    pCoeff (xs ++ [a]) n =
      if n < xs.length then pCoeff xs n
      else if n = xs.length then a
      else QSpec.zero := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ m =>
      have hn1 : ¬ (m + 1 < ([] : PolyQ).length) := by dsimp only [List.length_nil]; omega
      have hn2 : ¬ (m + 1 = ([] : PolyQ).length) := by dsimp only [List.length_nil]; omega
      rw [if_neg hn1, if_neg hn2]; rfl
  | cons x xs ih =>
    cases n with
    | zero =>
      have hlt : 0 < (x :: xs).length := by dsimp only [List.length_cons]; omega
      rw [if_pos hlt]; rfl
    | succ m =>
      dsimp only [List.cons_append, List.length_cons, pCoeff]
      rw [ih m]
      by_cases hm1 : m < xs.length
      · have hm1' : m + 1 < xs.length + 1 := by omega
        rw [if_pos hm1, if_pos hm1']
      · have hm1' : ¬ (m + 1 < xs.length + 1) := by omega
        rw [if_neg hm1, if_neg hm1']
        by_cases hm2 : m = xs.length
        · have hm2' : m + 1 = xs.length + 1 := by omega
          rw [if_pos hm2, if_pos hm2']
        · have hm2' : ¬ (m + 1 = xs.length + 1) := by omega
          rw [if_neg hm2, if_neg hm2']

theorem pCoeff_minPolyOfT {deg : Nat} (t : VecQ deg) (n : Nat) :
    pCoeff (minPolyOfT t) n =
      if hn : n < deg then QSpec.neg (t ⟨n, hn⟩)
      else if n = deg then QSpec.one
      else QSpec.zero := by
  dsimp only [minPolyOfT]
  rw [pCoeff_append_single, finToList_length]
  by_cases hn : n < deg
  · rw [if_pos hn, dif_pos hn, pCoeff_finToList, dif_pos hn]
  · rw [if_neg hn, dif_neg hn]

def quoQ {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) : PolyQ → PolyQ
  | [] => []
  | _ :: ps => pAdd [redQ hd t ps ⟨deg - 1, by omega⟩] (QSpec.zero :: quoQ hd t ps)

theorem quoQ_decomp {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) (p : PolyQ) :
    pEqv p (pAdd (pMul (minPolyOfT t) (quoQ hd t p)) (finToList (redQ hd t p))) := by
  induction p with
  | nil =>
    intro n
    dsimp only [quoQ, redQ]
    rw [pCoeff_pAdd, pMul_nil_right (minPolyOfT t) n, pCoeff_finToList]
    dsimp only [pCoeff, zeroVecQ]
    by_cases hn : n < deg
    · rw [dif_pos hn, QSpec.zero_add]
    · rw [dif_neg hn, QSpec.zero_add]
  | cons a ps ih =>
    let v := redQ hd t ps
    let c := v ⟨deg - 1, by omega⟩
    let mp := minPolyOfT t
    have hps_x : pEqv (QSpec.zero :: ps)
        (pAdd (pMul mp (QSpec.zero :: quoQ hd t ps)) (QSpec.zero :: finToList v)) := by
      intro n
      cases n with
      | zero =>
        dsimp only [pCoeff]
        rw [pCoeff_pAdd]
        have hz : pCoeff (pMul mp (QSpec.zero :: quoQ hd t ps)) 0 = QSpec.zero :=
          pMul_zero_cons_right mp (quoQ hd t ps) 0
        rw [hz]; dsimp only [pCoeff]; exact (QSpec.zero_add _).symm
      | succ m =>
        dsimp only [pCoeff]
        rw [pCoeff_pAdd, pMul_zero_cons_right mp (quoQ hd t ps) (m + 1)]
        dsimp only [pCoeff]
        rw [ih m, pCoeff_pAdd]
    have hsplit : pEqv (a :: ps) (pAdd [a] (QSpec.zero :: ps)) := fun n => by
      rw [pCoeff_pAdd]
      cases n with
      | zero => dsimp only [pCoeff]; exact (QSpec.add_zero a).symm
      | succ m => dsimp only [pCoeff]; exact (QSpec.zero_add _).symm
    have htail : pEqv (pAdd [a] (QSpec.zero :: finToList v))
        (pAdd (pMul mp [c]) (finToList (redQ hd t (a :: ps)))) := by
      intro n
      rw [pCoeff_pAdd, pCoeff_pAdd, pMul_single_right c mp n, pCoeff_pSmul, pCoeff_minPolyOfT,
          pCoeff_finToList]
      dsimp only [redQ, addVecQ, smulVecQ, e0VecQ, mulXQ]
      by_cases h0 : n = 0
      · subst h0
        have hlt : 0 < deg := hd
        have h0eq : (0 == 0) = true := rfl
        rw [dif_pos hlt, dif_pos hlt]
        dsimp only [pCoeff]
        rw [dif_pos rfl, h0eq, if_pos rfl]
        change QSpec.add a QSpec.zero =
               QSpec.add (QSpec.mul c (QSpec.neg (t ⟨0, hlt⟩)))
                         (QSpec.add (QSpec.mul a QSpec.one) (QSpec.add QSpec.zero (QSpec.mul c (t ⟨0, hlt⟩))))
        rw [QSpec.add_zero, QSpec.mul_one, QSpec.zero_add, QSpec.mul_neg,
            ← QSpec.add_assoc, QSpec.add_comm (QSpec.neg _) a, QSpec.add_assoc a,
            QSpec.add_left_neg, QSpec.add_zero]
      · by_cases hlt : n < deg
        · have hn0 : (n == 0) = false := beq_false_of_ne h0
          rw [dif_pos hlt, dif_pos hlt]
          have hfin : (⟨n - 1, by omega⟩ : Fin deg).val < deg := by omega
          have hl : pCoeff (finToList v) (n - 1) = v ⟨n - 1, by omega⟩ := by
            rw [pCoeff_finToList, dif_pos hfin]
          have hnSucc : ∀ k, (k + 1 = n) → pCoeff (QSpec.zero :: finToList v) n = pCoeff (finToList v) (n - 1) := by
            intro k hk; subst hk; rfl
          have hk : (n - 1) + 1 = n := by omega
          have hp0 : pCoeff [a] n = QSpec.zero := by
            cases n with
            | zero => exact absurd rfl h0
            | succ _ => rfl
          rw [hp0, hnSucc (n - 1) hk, hl, dif_neg h0, hn0]
          change QSpec.add QSpec.zero (v ⟨n - 1, by omega⟩) =
                 QSpec.add (QSpec.mul c (QSpec.neg (t ⟨n, hlt⟩)))
                           (QSpec.add (QSpec.mul a QSpec.zero) (QSpec.add (v ⟨n - 1, by omega⟩) (QSpec.mul c (t ⟨n, hlt⟩))))
          rw [QSpec.zero_add, QSpec.mul_zero, QSpec.zero_add, QSpec.mul_neg,
              ← QSpec.add_assoc, QSpec.add_comm (QSpec.neg _) _, QSpec.add_assoc,
              QSpec.add_left_neg, QSpec.add_zero]
        · by_cases heq : n = deg
          · have hnlt : ¬ (n < deg) := hlt
            rw [dif_neg hnlt, if_pos heq, dif_neg hnlt]
            have h0f : pCoeff [a] n = QSpec.zero := by
              cases n with
              | zero => exact absurd rfl h0
              | succ _ => rfl
            have hvc : pCoeff (QSpec.zero :: finToList v) n = c := by
              cases n with
              | zero => exact absurd rfl h0
              | succ m =>
                dsimp only [pCoeff]
                have hm_deg : m = deg - 1 := by omega
                rw [pCoeff_finToList, dif_pos (by omega)]
                dsimp only [c]; congr 1; exact Fin.ext hm_deg
            rw [h0f, hvc, QSpec.zero_add, QSpec.mul_one, QSpec.add_zero]
          · have hnlt : ¬ (n < deg) := hlt
            rw [dif_neg hnlt, if_neg heq, dif_neg hnlt]
            have h0f : pCoeff [a] n = QSpec.zero := by
              cases n with
              | zero => exact absurd rfl h0
              | succ _ => rfl
            have hvc : pCoeff (QSpec.zero :: finToList v) n = QSpec.zero := by
              cases n with
              | zero => exact absurd rfl h0
              | succ m =>
                dsimp only [pCoeff]
                rw [pCoeff_finToList, dif_neg (by omega)]
            rw [h0f, hvc, QSpec.zero_add, QSpec.mul_zero, QSpec.zero_add]
    apply pEqv_trans hsplit
    apply pEqv_trans (pAdd_resp (pEqv_refl [a]) hps_x)
    apply pEqv_trans (pEqv_symm (pAdd_assoc_eqv [a] _ _))
    apply pEqv_trans (pAdd_resp (pAdd_comm_eqv [a] _) (pEqv_refl _))
    apply pEqv_trans (pAdd_assoc_eqv _ [a] _)
    apply pEqv_trans (pAdd_resp (pEqv_refl _) htail)
    apply pEqv_trans (pEqv_symm (pAdd_assoc_eqv _ _ _))
    apply pEqv_trans (pAdd_resp (pAdd_comm_eqv _ _) (pEqv_refl _))
    apply pAdd_resp _ (pEqv_refl _)
    dsimp only [quoQ]
    exact pEqv_symm (pMul_left_distrib_eqv mp [c] (QSpec.zero :: quoQ hd t ps))

def substPoly {R : Type} (CR : CommRingSpec R) (emb : RatQ → R) (w : R) : PolyQ → R
  | [] => CR.zero
  | c :: ps => CR.add (emb c) (CR.mul w (substPoly CR emb w ps))

structure RatRingHom {R : Type} (CR : CommRingSpec R) (emb : RatQ → R) : Prop where
  map_zero : emb QSpec.zero = CR.zero
  map_one : emb QSpec.one = CR.one
  map_add : ∀ a b, emb (QSpec.add a b) = CR.add (emb a) (emb b)
  map_mul : ∀ a b, emb (QSpec.mul a b) = CR.mul (emb a) (emb b)

theorem substPoly_pEqv {R : Type} (CR : CommRingSpec R) (emb : RatQ → R)
    (hemb : RatRingHom CR emb) (w : R) {p q : PolyQ} (hpq : pEqv p q) :
    substPoly CR emb w p = substPoly CR emb w q := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons b qs ihq =>
      have hb : b = QSpec.zero := (hpq 0).symm
      have hqs := ihq (fun m => hpq (m + 1))
      dsimp only [substPoly] at hqs ⊢
      rw [hb, hemb.map_zero, ← hqs, CR.mul_zero, CR.zero_add]
  | cons a ps ih =>
    cases q with
    | nil =>
      have ha : a = QSpec.zero := hpq 0
      have hps := @ih [] (fun m => hpq (m + 1))
      dsimp only [substPoly] at hps ⊢
      rw [ha, hemb.map_zero, hps, CR.mul_zero, CR.zero_add]
    | cons b qs =>
      have hab : a = b := hpq 0
      have hrec := ih (fun m => hpq (m + 1))
      dsimp only [substPoly]
      rw [hab, hrec]

theorem substPoly_pAdd {R : Type} (CR : CommRingSpec R) (emb : RatQ → R)
    (hemb : RatRingHom CR emb) (w : R) (p q : PolyQ) :
    substPoly CR emb w (pAdd p q) = CR.add (substPoly CR emb w p) (substPoly CR emb w q) := by
  induction p generalizing q with
  | nil => cases q <;> dsimp only [pAdd, substPoly] <;> exact (CR.zero_add _).symm
  | cons a ps ih =>
    cases q with
    | nil => dsimp only [pAdd, substPoly]; exact (CR.add_zero _).symm
    | cons b qs =>
      dsimp only [pAdd, substPoly]
      rw [hemb.map_add, ih qs, CR.left_distrib]
      rw [CR.add_assoc, CR.add_assoc]
      congr 1
      rw [← CR.add_assoc (emb b), CR.add_comm (emb b), CR.add_assoc]

theorem substPoly_pSmul {R : Type} (CR : CommRingSpec R) (emb : RatQ → R)
    (hemb : RatRingHom CR emb) (w : R) (c : RatQ) (p : PolyQ) :
    substPoly CR emb w (pSmul c p) = CR.mul (emb c) (substPoly CR emb w p) := by
  induction p with
  | nil => dsimp only [pSmul, List.map_nil, substPoly]; exact (CR.mul_zero _).symm
  | cons a ps ih =>
    change substPoly CR emb w (QSpec.mul c a :: pSmul c ps) = _
    dsimp only [substPoly]
    rw [hemb.map_mul, ih, CR.left_distrib]
    congr 1
    rw [← CR.mul_assoc, CR.mul_comm w (emb c), CR.mul_assoc]

theorem substPoly_pMul {R : Type} (CR : CommRingSpec R) (emb : RatQ → R)
    (hemb : RatRingHom CR emb) (w : R) (p q : PolyQ) :
    substPoly CR emb w (pMul p q) = CR.mul (substPoly CR emb w p) (substPoly CR emb w q) := by
  induction p with
  | nil => dsimp only [pMul, substPoly]; exact (CR.zero_mul _).symm
  | cons a ps ih =>
    dsimp only [pMul, substPoly]
    rw [substPoly_pAdd CR emb hemb, substPoly_pSmul CR emb hemb, CR.right_distrib]
    congr 1
    dsimp only [substPoly]
    rw [hemb.map_zero, CR.zero_add, ih, CR.mul_assoc]

def evalNF {deg : Nat} {R : Type} (CR : CommRingSpec R) (emb : RatQ → R) (w : R) (u : VecQ deg) : R :=
  substPoly CR emb w (finToList u)

theorem evalNF_red {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg)
    {R : Type} (CR : CommRingSpec R) (emb : RatQ → R) (hemb : RatRingHom CR emb)
    (w : R) (hw : substPoly CR emb w (minPolyOfT t) = CR.zero) (p : PolyQ) :
    evalNF CR emb w (redQ hd t p) = substPoly CR emb w p := by
  dsimp only [evalNF]
  have hdec := substPoly_pEqv CR emb hemb w (quoQ_decomp hd t p)
  rw [substPoly_pAdd CR emb hemb, substPoly_pMul CR emb hemb, hw, CR.zero_mul, CR.zero_add] at hdec
  exact hdec.symm

def ratEmbVec (deg : Nat) (q : RatQ) : VecQ deg := smulVecQ q (e0VecQ deg)

theorem ratEmbVec_hom {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) :
    RatRingHom (nfCommRingSpec hd t) (ratEmbVec deg) where
  map_zero := smulVecQ_zero _
  map_one := smulVecQ_one _
  map_add := fun a b => by
    dsimp only [nfCommRingSpec, ratEmbVec]
    exact smulVecQ_add a b (e0VecQ deg)
  map_mul := fun a b => by
    have hq : ∀ x, ratEmbVec deg x = redQ hd t [x] := by
      intro x; dsimp only [redQ, ratEmbVec]; rw [mulXQ_zero]
      funext j; dsimp only [addVecQ, zeroVecQ]; rw [QSpec.add_zero]
    change ratEmbVec deg (QSpec.mul a b) = vMulQ hd t (ratEmbVec deg a) (ratEmbVec deg b)
    rw [hq a, hq b, hq (QSpec.mul a b), vMulQ_red]
    apply redQ_pEqv
    intro n; cases n with
    | zero =>
      dsimp only [pMul, pSmul, List.map_cons, List.map_nil, pAdd, pCoeff]
      exact (QSpec.add_zero _).symm
    | succ m =>
      change pCoeff [QSpec.mul a b] (m + 1) =
             pCoeff (pAdd (pSmul a [b]) (QSpec.zero :: pMul [] [b])) (m + 1)
      rw [pCoeff_pAdd, pCoeff_pSmul]
      dsimp only [pMul, pCoeff]
      rw [QSpec.mul_zero, QSpec.zero_add]

def xElemQ {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) : VecQ deg :=
  redQ hd t [QSpec.zero, QSpec.one]

theorem substPoly_xElemQ {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) (p : PolyQ) :
    substPoly (nfCommRingSpec hd t) (ratEmbVec deg) (xElemQ hd t) p = redQ hd t p := by
  have heq : ∀ x, ratEmbVec deg x = redQ hd t [x] := by
    intro x; dsimp only [redQ, ratEmbVec]; rw [mulXQ_zero]
    funext j; dsimp only [addVecQ, zeroVecQ]; rw [QSpec.add_zero]
  induction p with
  | nil => rfl
  | cons a ps ih =>
    dsimp only [substPoly]
    change (nfCommRingSpec hd t).add (ratEmbVec deg a)
             ((nfCommRingSpec hd t).mul (xElemQ hd t) (substPoly (nfCommRingSpec hd t) (ratEmbVec deg) (xElemQ hd t) ps)) =
           redQ hd t (a :: ps)
    rw [ih, heq a]
    change addVecQ (redQ hd t [a]) (vMulQ hd t (redQ hd t [QSpec.zero, QSpec.one]) (redQ hd t ps)) =
           redQ hd t (a :: ps)
    rw [vMulQ_red, ← redQ_pAdd]
    apply redQ_pEqv
    intro n
    rw [pCoeff_pAdd]
    cases n with
    | zero =>
      dsimp only [pMul]
      rw [pCoeff_pAdd, pCoeff_pSmul, QSpec.zero_mul, QSpec.zero_add]
      dsimp only [pCoeff]
      exact QSpec.add_zero a
    | succ m =>
      have hm : pCoeff (pMul [QSpec.zero, QSpec.one] ps) (m + 1) = pCoeff ps m := by
        dsimp only [pMul]
        rw [pCoeff_pAdd, pCoeff_pSmul, QSpec.zero_mul, QSpec.zero_add]
        dsimp only [pCoeff]
        exact pMul_one_left_eqv ps m
      rw [hm]
      dsimp only [pCoeff]
      exact QSpec.zero_add _

theorem evalNF_xElemQ {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) (u : VecQ deg) :
    evalNF (nfCommRingSpec hd t) (ratEmbVec deg) (xElemQ hd t) u = u := by
  dsimp only [evalNF]
  rw [substPoly_xElemQ, redQ_toPoly]

theorem substPoly_map_hom {A B : Type} (CA : CommRingSpec A) (CB : CommRingSpec B)
    (embA : RatQ → A) (embB : RatQ → B) (f : A → B)
    (hf0 : f CA.zero = CB.zero) (hfadd : ∀ x y, f (CA.add x y) = CB.add (f x) (f y))
    (hfmul : ∀ x y, f (CA.mul x y) = CB.mul (f x) (f y))
    (hfemb : ∀ q, f (embA q) = embB q) (w : A) (p : PolyQ) :
    f (substPoly CA embA w p) = substPoly CB embB (f w) p := by
  induction p with
  | nil => exact hf0
  | cons c ps ih =>
    dsimp only [substPoly]
    rw [hfadd, hfemb, hfmul, ih]

theorem evalNF_zero {deg : Nat} {R : Type} (CR : CommRingSpec R) (emb : RatQ → R)
    (hemb : RatRingHom CR emb) (w : R) :
    evalNF CR emb w (zeroVecQ deg) = CR.zero := by
  dsimp only [evalNF]
  have hzero : pEqv (finToList (zeroVecQ deg)) [] := fun n => by
    rw [pCoeff_finToList]
    by_cases hn : n < deg
    · rw [dif_pos hn]; rfl
    · rw [dif_neg hn]; cases n <;> rfl
  exact substPoly_pEqv CR emb hemb w hzero

theorem evalNF_one {deg : Nat} (hd : 1 ≤ deg) {R : Type} (CR : CommRingSpec R) (emb : RatQ → R)
    (hemb : RatRingHom CR emb) (w : R) :
    evalNF CR emb w (e0VecQ deg) = CR.one := by
  dsimp only [evalNF]
  have h0lt : 0 < deg := hd
  have hone : pEqv (finToList (e0VecQ deg)) [QSpec.one] := fun n => by
    rw [pCoeff_finToList]
    cases n with
    | zero => rw [dif_pos h0lt]; rfl
    | succ m =>
      by_cases hm : m + 1 < deg
      · rw [dif_pos hm]; dsimp only [e0VecQ]
        have hf : (m + 1 == 0) = false := rfl
        rw [hf]; rfl
      · rw [dif_neg hm]; rfl
  rw [substPoly_pEqv CR emb hemb w hone]
  dsimp only [substPoly]
  rw [hemb.map_one, CR.mul_zero, CR.add_zero]

theorem evalNF_add {deg : Nat} {R : Type} (CR : CommRingSpec R) (emb : RatQ → R)
    (hemb : RatRingHom CR emb) (w : R) (u v : VecQ deg) :
    evalNF CR emb w (addVecQ u v) = CR.add (evalNF CR emb w u) (evalNF CR emb w v) := by
  dsimp only [evalNF]
  rw [← substPoly_pAdd CR emb hemb w]
  apply substPoly_pEqv CR emb hemb w
  intro n
  rw [pCoeff_pAdd, pCoeff_finToList, pCoeff_finToList, pCoeff_finToList]
  by_cases hn : n < deg
  · rw [dif_pos hn, dif_pos hn, dif_pos hn]; rfl
  · rw [dif_neg hn, dif_neg hn, dif_neg hn]; exact (QSpec.zero_add _).symm

theorem evalNF_mul {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg)
    {R : Type} (CR : CommRingSpec R) (emb : RatQ → R) (hemb : RatRingHom CR emb)
    (w : R) (hw : substPoly CR emb w (minPolyOfT t) = CR.zero) (u v : VecQ deg) :
    evalNF CR emb w (vMulQ hd t u v) = CR.mul (evalNF CR emb w u) (evalNF CR emb w v) := by
  calc evalNF CR emb w (vMulQ hd t u v)
    _ = evalNF CR emb w (vMulQ hd t (redQ hd t (finToList u)) (redQ hd t (finToList v))) := by
      rw [redQ_toPoly, redQ_toPoly]
    _ = evalNF CR emb w (redQ hd t (pMul (finToList u) (finToList v))) := by
      rw [vMulQ_red]
    _ = substPoly CR emb w (pMul (finToList u) (finToList v)) :=
      evalNF_red hd t CR emb hemb w hw _
    _ = CR.mul (evalNF CR emb w u) (evalNF CR emb w v) :=
      substPoly_pMul CR emb hemb w _ _

def nfHermitianRingSpec {deg : Nat} (hd : 1 ≤ deg) (t : VecQ deg) (c : VecQ deg)
    (hRoot : substPoly (nfCommRingSpec hd t) (ratEmbVec deg) c (minPolyOfT t) = zeroVecQ deg)
    (hInvol : evalNF (nfCommRingSpec hd t) (ratEmbVec deg) c c = xElemQ hd t) :
    HermitianRingSpec (VecQ deg) where
  toCommRingSpec := nfCommRingSpec hd t
  zero_ne_one := nfCommRingSpec_zero_ne_one hd t
  star := evalNF (nfCommRingSpec hd t) (ratEmbVec deg) c
  star_one := evalNF_one hd (nfCommRingSpec hd t) (ratEmbVec deg) (ratEmbVec_hom hd t) c
  star_add := fun u v => evalNF_add (nfCommRingSpec hd t) (ratEmbVec deg) (ratEmbVec_hom hd t) c u v
  star_mul := fun u v => evalNF_mul hd t (nfCommRingSpec hd t) (ratEmbVec deg) (ratEmbVec_hom hd t) c hRoot u v
  star_star := fun u => by
    let CR := nfCommRingSpec hd t
    let emb := ratEmbVec deg
    let s : VecQ deg → VecQ deg := evalNF CR emb c
    have hs0 : s CR.zero = CR.zero := evalNF_zero CR emb (ratEmbVec_hom hd t) c
    have hsadd : ∀ x y, s (CR.add x y) = CR.add (s x) (s y) :=
      evalNF_add CR emb (ratEmbVec_hom hd t) c
    have hsmul : ∀ x y, s (CR.mul x y) = CR.mul (s x) (s y) :=
      evalNF_mul hd t CR emb (ratEmbVec_hom hd t) c hRoot
    have h0lt : 0 < deg := hd
    have hsemb : ∀ q, s (emb q) = emb q := fun q => by
      dsimp only [s, evalNF, emb, ratEmbVec]
      have hq : pEqv (finToList (smulVecQ q (e0VecQ deg))) [q] := fun n => by
        rw [pCoeff_finToList]
        cases n with
        | zero => rw [dif_pos h0lt]; dsimp only [smulVecQ, e0VecQ]; exact QSpec.mul_one q
        | succ m =>
          by_cases hm : m + 1 < deg
          · rw [dif_pos hm]; dsimp only [smulVecQ, e0VecQ]
            have hf : (m + 1 == 0) = false := rfl
            rw [hf]; exact QSpec.mul_zero q
          · rw [dif_neg hm]; rfl
      rw [substPoly_pEqv CR emb (ratEmbVec_hom hd t) c hq]
      dsimp only [substPoly]; rw [CR.mul_zero, CR.add_zero]
      rfl
    have hx := substPoly_map_hom CR CR emb emb s hs0 hsadd hsmul hsemb (xElemQ hd t) (finToList u)
    have hsc := substPoly_map_hom CR CR emb emb s hs0 hsadd hsmul hsemb c (finToList u)
    have hsx : s (xElemQ hd t) = c := by
      calc s (xElemQ hd t)
        _ = evalNF CR emb c (redQ hd t [QSpec.zero, QSpec.one]) := rfl
        _ = substPoly CR emb c [QSpec.zero, QSpec.one] :=
          evalNF_red hd t CR emb (ratEmbVec_hom hd t) c hRoot _
        _ = CR.add (emb QSpec.zero) (CR.mul c (CR.add (emb QSpec.one) (CR.mul c CR.zero))) := rfl
        _ = c := by
          have h0 : emb QSpec.zero = CR.zero := (ratEmbVec_hom hd t).map_zero
          have h1 : emb QSpec.one = CR.one := (ratEmbVec_hom hd t).map_one
          rw [h0, h1, CR.mul_zero, CR.add_zero, CR.mul_one, CR.zero_add]
    calc s (s u)
      _ = s (s (substPoly CR emb (xElemQ hd t) (finToList u))) := by rw [substPoly_xElemQ, redQ_toPoly]
      _ = s (substPoly CR emb c (finToList u)) := by rw [hx, hsx]
      _ = substPoly CR emb (s c) (finToList u) := hsc
      _ = substPoly CR emb (xElemQ hd t) (finToList u) := by
        change substPoly CR emb (evalNF (nfCommRingSpec hd t) (ratEmbVec deg) c c) (finToList u) = _
        rw [hInvol]
      _ = u := by rw [substPoly_xElemQ, redQ_toPoly]

def evalNFStarHom {deg : Nat} (hd : 1 ≤ deg) (t c : VecQ deg)
    (hRoot : substPoly (nfCommRingSpec hd t) (ratEmbVec deg) c (minPolyOfT t) = zeroVecQ deg)
    (hInvol : evalNF (nfCommRingSpec hd t) (ratEmbVec deg) c c = xElemQ hd t)
    {R : Type} (HB : HermitianRingSpec R) (emb : RatQ → R)
    (hemb : RatRingHom HB.toCommRingSpec emb) (hembStar : ∀ q, HB.star (emb q) = emb q)
    (w : R) (hwRoot : substPoly HB.toCommRingSpec emb w (minPolyOfT t) = HB.zero)
    (hwStar : HB.star w = evalNF HB.toCommRingSpec emb w c) :
    StarRingHom (nfHermitianRingSpec hd t c hRoot hInvol) HB where
  toFun := evalNF HB.toCommRingSpec emb w
  map_zero := by dsimp only [nfHermitianRingSpec, nfCommRingSpec]; exact evalNF_zero HB.toCommRingSpec emb hemb w
  map_one := by dsimp only [nfHermitianRingSpec, nfCommRingSpec]; exact evalNF_one hd HB.toCommRingSpec emb hemb w
  map_add := fun u v => by
    dsimp only [nfHermitianRingSpec, nfCommRingSpec]
    exact evalNF_add HB.toCommRingSpec emb hemb w u v
  map_mul := fun u v => by
    dsimp only [nfHermitianRingSpec, nfCommRingSpec]
    exact evalNF_mul hd t HB.toCommRingSpec emb hemb w hwRoot u v
  map_star := fun u => by
    let CR := nfCommRingSpec hd t
    let s : VecQ deg → R := evalNF HB.toCommRingSpec emb w
    have hs0 : s CR.zero = HB.zero := evalNF_zero HB.toCommRingSpec emb hemb w
    have hsadd : ∀ x y, s (CR.add x y) = HB.add (s x) (s y) :=
      evalNF_add HB.toCommRingSpec emb hemb w
    have hsmul : ∀ x y, s (CR.mul x y) = HB.mul (s x) (s y) :=
      evalNF_mul hd t HB.toCommRingSpec emb hemb w hwRoot
    have h0lt : 0 < deg := hd
    have hsemb : ∀ q, s (ratEmbVec deg q) = emb q := fun q => by
      dsimp only [s, evalNF, ratEmbVec]
      have hq : pEqv (finToList (smulVecQ q (e0VecQ deg))) [q] := fun n => by
        rw [pCoeff_finToList]
        cases n with
        | zero => rw [dif_pos h0lt]; dsimp only [smulVecQ, e0VecQ]; exact QSpec.mul_one q
        | succ m =>
          by_cases hm : m + 1 < deg
          · rw [dif_pos hm]; dsimp only [smulVecQ, e0VecQ]
            have hf : (m + 1 == 0) = false := rfl
            rw [hf]; exact QSpec.mul_zero q
          · rw [dif_neg hm]; rfl
      rw [substPoly_pEqv HB.toCommRingSpec emb hemb w hq]
      dsimp only [substPoly]; rw [HB.mul_zero, HB.add_zero]
    have hstar : HB.star (substPoly HB.toCommRingSpec emb w (finToList u)) =
        substPoly HB.toCommRingSpec emb (HB.star w) (finToList u) :=
      substPoly_map_hom HB.toCommRingSpec HB.toCommRingSpec emb emb HB.star
        HB.star_zero HB.star_add HB.star_mul hembStar w (finToList u)
    have hc := substPoly_map_hom CR HB.toCommRingSpec (ratEmbVec deg) emb s hs0 hsadd hsmul hsemb
        c (finToList u)
    change s (evalNF CR (ratEmbVec deg) c u) = HB.star (s u)
    have hsc_eq : s c = HB.star w := hwStar.symm
    rw [show s (evalNF CR (ratEmbVec deg) c u) = substPoly HB.toCommRingSpec emb (s c) (finToList u) from hc]
    rw [hsc_eq, ← hstar]
    rfl

/-! ## 3. Computable `RawRat` Number-Field Engine (`RawStarSpec`) -/

structure RawStarSpec (E α : Type) where
  ring : HermitianRingSpec α
  toVal : E → α
  rZero : E
  rOne : E
  rAdd : E → E → E
  rNeg : E → E
  rMul : E → E → E
  rStar : E → E
  rEq : E → E → Bool
  toVal_zero : toVal rZero = ring.zero
  toVal_one : toVal rOne = ring.one
  toVal_add : ∀ x y, toVal (rAdd x y) = ring.add (toVal x) (toVal y)
  toVal_neg : ∀ x, toVal (rNeg x) = ring.neg (toVal x)
  toVal_mul : ∀ x y, toVal (rMul x y) = ring.mul (toVal x) (toVal y)
  toVal_star : ∀ x, toVal (rStar x) = ring.star (toVal x)
  rEq_sound : ∀ x y, rEq x y = true → toVal x = toVal y

def complexExtRawStarSpec {E α : Type} (RS : RawStarSpec E α) :
    RawStarSpec (E × E) (α × α) where
  ring := complexPairHermitianRingSpec RS.ring
  toVal := fun p => (RS.toVal p.1, RS.toVal p.2)
  rZero := (RS.rZero, RS.rZero)
  rOne := (RS.rOne, RS.rZero)
  rAdd := fun a b => (RS.rAdd a.1 b.1, RS.rAdd a.2 b.2)
  rNeg := fun a => (RS.rNeg a.1, RS.rNeg a.2)
  rMul := fun a b =>
    (RS.rAdd (RS.rMul a.1 b.1) (RS.rNeg (RS.rMul a.2 b.2)),
     RS.rAdd (RS.rMul a.1 b.2) (RS.rMul a.2 b.1))
  rStar := fun a => (RS.rStar a.1, RS.rNeg (RS.rStar a.2))
  rEq := fun a b => RS.rEq a.1 b.1 && RS.rEq a.2 b.2
  toVal_zero := Prod.ext RS.toVal_zero RS.toVal_zero
  toVal_one := Prod.ext RS.toVal_one RS.toVal_zero
  toVal_add := fun a b => Prod.ext (RS.toVal_add a.1 b.1) (RS.toVal_add a.2 b.2)
  toVal_neg := fun a => Prod.ext (RS.toVal_neg a.1) (RS.toVal_neg a.2)
  toVal_mul := fun a b => by
    apply Prod.ext
    · change RS.toVal (RS.rAdd (RS.rMul a.1 b.1) (RS.rNeg (RS.rMul a.2 b.2))) =
             RS.ring.sub (RS.ring.mul (RS.toVal a.1) (RS.toVal b.1))
                         (RS.ring.mul (RS.toVal a.2) (RS.toVal b.2))
      rw [RS.toVal_add, RS.toVal_neg, RS.toVal_mul, RS.toVal_mul]
      rfl
    · change RS.toVal (RS.rAdd (RS.rMul a.1 b.2) (RS.rMul a.2 b.1)) =
             RS.ring.add (RS.ring.mul (RS.toVal a.1) (RS.toVal b.2))
                         (RS.ring.mul (RS.toVal a.2) (RS.toVal b.1))
      rw [RS.toVal_add, RS.toVal_mul, RS.toVal_mul]
  toVal_star := fun a => by
    apply Prod.ext
    · exact RS.toVal_star a.1
    · change RS.toVal (RS.rNeg (RS.rStar a.2)) = RS.ring.neg (RS.ring.star (RS.toVal a.2))
      rw [RS.toVal_neg, RS.toVal_star]
  rEq_sound := fun a b h => by
    have h1 := RS.rEq_sound a.1 b.1 (boolAndL' h)
    have h2 := RS.rEq_sound a.2 b.2 (boolAndR' h)
    exact Prod.ext h1 h2

/-! ### 3b. Computable `RawRat` Evaluator for `VecQ deg` -/

def rawHead (xs : List RawRat) : RawRat :=
  match xs with | [] => RawRat.zero | x :: _ => x

def rawTail (xs : List RawRat) : List RawRat :=
  match xs with | [] => [] | _ :: xs => xs

def rawVecZero : Nat → List RawRat
  | 0 => []
  | d + 1 => RawRat.zero :: rawVecZero d

def rawVecE0 : Nat → List RawRat
  | 0 => []
  | d + 1 => RawRat.one :: rawVecZero d

def rawVecAdd : Nat → List RawRat → List RawRat → List RawRat
  | 0, _, _ => []
  | d + 1, xs, ys => RawRat.add (rawHead xs) (rawHead ys) :: rawVecAdd d (rawTail xs) (rawTail ys)

def rawVecNeg : Nat → List RawRat → List RawRat
  | 0, _ => []
  | d + 1, xs => RawRat.neg (rawHead xs) :: rawVecNeg d (rawTail xs)

def rawVecSmul (c : RawRat) : Nat → List RawRat → List RawRat
  | 0, _ => []
  | d + 1, xs => RawRat.mul c (rawHead xs) :: rawVecSmul c d (rawTail xs)

def rawVecIsZero : Nat → List RawRat → Bool
  | 0, _ => true
  | d + 1, xs => ((rawHead xs).num == 0) && rawVecIsZero d (rawTail xs)

def rawTakePad : Nat → List RawRat → List RawRat
  | 0, _ => []
  | d + 1, xs => rawHead xs :: rawTakePad d (rawTail xs)

def rawVecEq : Nat → List RawRat → List RawRat → Bool
  | 0, _, _ => true
  | d + 1, xs, ys => RawRat.eqBool (rawHead xs) (rawHead ys) && rawVecEq d (rawTail xs) (rawTail ys)

def toVecQ (deg : Nat) (xs : List RawRat) : VecQ deg :=
  fun j => RatQ.mk (listGetD RawRat.zero xs j.val)

theorem listGetD_zero_eq (xs : List RawRat) :
    listGetD RawRat.zero xs 0 = rawHead xs := by
  cases xs <;> rfl

theorem listGetD_succ_eq (xs : List RawRat) (k : Nat) :
    listGetD RawRat.zero xs (k + 1) = listGetD RawRat.zero (rawTail xs) k := by
  cases xs with
  | nil => cases k <;> rfl
  | cons _ _ => rfl

theorem rawNum_zero_eq {c : RawRat} (h : (c.num == 0) = true) :
    RatQ.mk c = QSpec.zero := by
  have hz : c.num = 0 := beq_iff_eq.mp h
  apply Quotient.sound
  change RawRat.eqv c RawRat.zero
  dsimp only [RawRat.eqv, RawRat.zero]
  rw [hz, Int.zero_mul, Int.zero_mul]

theorem toVecQ_zero (deg : Nat) : toVecQ deg (rawVecZero deg) = zeroVecQ deg := by
  funext j
  have aux : ∀ d k, k < d → listGetD RawRat.zero (rawVecZero d) k = RawRat.zero := by
    intro d; induction d with
    | zero => intro k hk; omega
    | succ d' ih =>
      intro k hk; cases k with
      | zero => rfl
      | succ k' => exact ih k' (by omega)
  dsimp only [toVecQ, zeroVecQ]
  rw [aux deg j.val j.isLt]; rfl

theorem toVecQ_e0 (deg : Nat) : toVecQ deg (rawVecE0 deg) = e0VecQ deg := by
  have hzero : ∀ m k, k < m → listGetD RawRat.zero (rawVecZero m) k = RawRat.zero := by
    intro m; induction m with
    | zero => intro k hk; omega
    | succ m' ih =>
      intro k hk; cases k with
      | zero => rfl
      | succ k' => exact ih k' (by omega)
  have aux : ∀ d k, k < d →
      listGetD RawRat.zero (rawVecE0 d) k = if k == 0 then RawRat.one else RawRat.zero := by
    intro d k hk
    cases d with
    | zero => omega
    | succ d' =>
      cases k with
      | zero => rfl
      | succ k' =>
        dsimp only [rawVecE0, listGetD]
        have hk0 : (k' + 1 == 0) = false := rfl
        rw [hk0, if_neg (fun h => Bool.noConfusion h)]
        exact hzero d' k' (by omega)
  funext j
  dsimp only [toVecQ, e0VecQ]
  rw [aux deg j.val j.isLt]
  by_cases hj : (j.val == 0) = true
  · rw [hj, if_pos rfl, if_pos rfl]; rfl
  · have hjf : (j.val == 0) = false := Bool.eq_false_iff.mpr hj
    rw [hjf, if_neg (fun h => Bool.noConfusion h), if_neg (fun h => Bool.noConfusion h)]; rfl

theorem toVecQ_add (deg : Nat) (xs ys : List RawRat) :
    toVecQ deg (rawVecAdd deg xs ys) = addVecQ (toVecQ deg xs) (toVecQ deg ys) := by
  have aux : ∀ d xs ys k, k < d →
      listGetD RawRat.zero (rawVecAdd d xs ys) k =
        RawRat.add (listGetD RawRat.zero xs k) (listGetD RawRat.zero ys k) := by
    intro d; induction d with
    | zero => intro _ _ k hk; omega
    | succ d' ih =>
      intro xs ys k hk
      cases k with
      | zero =>
        dsimp only [rawVecAdd, listGetD]
        rw [listGetD_zero_eq, listGetD_zero_eq]
      | succ k' =>
        dsimp only [rawVecAdd, listGetD]
        rw [listGetD_succ_eq, listGetD_succ_eq]
        exact ih (rawTail xs) (rawTail ys) k' (by omega)
  funext j
  dsimp only [toVecQ, addVecQ]
  rw [aux deg xs ys j.val j.isLt, RatQ.mk_add]
  rfl

theorem toVecQ_neg (deg : Nat) (xs : List RawRat) :
    toVecQ deg (rawVecNeg deg xs) = negVecQ (toVecQ deg xs) := by
  have aux : ∀ d xs k, k < d →
      listGetD RawRat.zero (rawVecNeg d xs) k = RawRat.neg (listGetD RawRat.zero xs k) := by
    intro d; induction d with
    | zero => intro _ k hk; omega
    | succ d' ih =>
      intro xs k hk
      cases k with
      | zero => dsimp only [rawVecNeg, listGetD]; rw [listGetD_zero_eq]
      | succ k' => dsimp only [rawVecNeg, listGetD]; rw [listGetD_succ_eq]; exact ih (rawTail xs) k' (by omega)
  funext j
  dsimp only [toVecQ, negVecQ]
  rw [aux deg xs j.val j.isLt, RatQ.mk_neg]
  rfl

theorem toVecQ_smul (c : RawRat) (deg : Nat) (xs : List RawRat) :
    toVecQ deg (rawVecSmul c deg xs) = smulVecQ (RatQ.mk c) (toVecQ deg xs) := by
  have aux : ∀ d xs k, k < d →
      listGetD RawRat.zero (rawVecSmul c d xs) k = RawRat.mul c (listGetD RawRat.zero xs k) := by
    intro d; induction d with
    | zero => intro _ k hk; omega
    | succ d' ih =>
      intro xs k hk
      cases k with
      | zero => dsimp only [rawVecSmul, listGetD]; rw [listGetD_zero_eq]
      | succ k' => dsimp only [rawVecSmul, listGetD]; rw [listGetD_succ_eq]; exact ih (rawTail xs) k' (by omega)
  funext j
  dsimp only [toVecQ, smulVecQ]
  rw [aux deg xs j.val j.isLt, RatQ.mk_mul]
  rfl

theorem rawVecIsZero_sound (deg : Nat) (xs : List RawRat)
    (hz : rawVecIsZero deg xs = true) : toVecQ deg xs = zeroVecQ deg := by
  have aux : ∀ d xs, rawVecIsZero d xs = true → ∀ k, k < d → RatQ.mk (listGetD RawRat.zero xs k) = QSpec.zero := by
    intro d; induction d with
    | zero => intro _ _ k hk; omega
    | succ d' ih =>
      intro xs h k hk
      dsimp only [rawVecIsZero] at h
      have h0 := rawNum_zero_eq (boolAndL' h)
      have hrest := ih (rawTail xs) (boolAndR' h)
      cases k with
      | zero => rw [listGetD_zero_eq]; exact h0
      | succ k' => rw [listGetD_succ_eq]; exact hrest k' (by omega)
  funext j
  exact aux deg xs hz j.val j.isLt

theorem rawVecEq_sound (deg : Nat) (xs ys : List RawRat)
    (heq : rawVecEq deg xs ys = true) : toVecQ deg xs = toVecQ deg ys := by
  have aux : ∀ d xs ys, rawVecEq d xs ys = true →
      ∀ k, k < d → RatQ.mk (listGetD RawRat.zero xs k) = RatQ.mk (listGetD RawRat.zero ys k) := by
    intro d; induction d with
    | zero => intro _ _ _ k hk; omega
    | succ d' ih =>
      intro xs ys h k hk
      dsimp only [rawVecEq] at h
      have h0 : RatQ.mk (rawHead xs) = RatQ.mk (rawHead ys) :=
        Quotient.sound (RawRat.eqBool_sound (boolAndL' h))
      have hrest := ih (rawTail xs) (rawTail ys) (boolAndR' h)
      cases k with
      | zero => rw [listGetD_zero_eq, listGetD_zero_eq]; exact h0
      | succ k' => rw [listGetD_succ_eq, listGetD_succ_eq]; exact hrest k' (by omega)
  funext j
  exact aux deg xs ys heq j.val j.isLt

theorem rawTakePad_getD (d : Nat) (xs : List RawRat) (k : Nat) (hk : k < d) :
    listGetD RawRat.zero (rawTakePad d xs) k = listGetD RawRat.zero xs k := by
  induction d generalizing xs k with
  | zero => omega
  | succ d' ih =>
    cases k with
    | zero => dsimp only [rawTakePad, listGetD]; rw [listGetD_zero_eq]
    | succ k' => dsimp only [rawTakePad, listGetD]; rw [listGetD_succ_eq]; exact ih (rawTail xs) k' (by omega)

theorem rawTakePad_map_eq (deg : Nat) (xs : List RawRat) :
    (rawTakePad deg xs).map RatQ.mk = finToList (toVecQ deg xs) := by
  induction deg generalizing xs with
  | zero => rfl
  | succ d' ih =>
    dsimp only [rawTakePad, List.map_cons, finToList]
    congr 1
    · change RatQ.mk (rawHead xs) = RatQ.mk (listGetD RawRat.zero xs 0)
      rw [listGetD_zero_eq]
    · rw [ih (rawTail xs)]
      congr 1
      funext i
      dsimp only [toVecQ, Fin.succ]
      rw [listGetD_succ_eq]

def rawMulX (d : Nat) (t xs : List RawRat) : List RawRat :=
  let last := listGetD RawRat.zero xs (d - 1)
  if last.num == 0 then
    RawRat.zero :: rawTakePad (d - 1) xs
  else
    rawVecAdd d (RawRat.zero :: xs) (rawVecSmul last d t)

theorem toVecQ_mulX {deg : Nat} (hd : 1 ≤ deg) (t xs : List RawRat) :
    toVecQ deg (rawMulX deg t xs) = mulXQ hd (toVecQ deg t) (toVecQ deg xs) := by
  dsimp only [rawMulX]
  by_cases hnum : (listGetD RawRat.zero xs (deg - 1)).num == 0
  · rw [if_pos hnum]
    have hlast : RatQ.mk (listGetD RawRat.zero xs (deg - 1)) = QSpec.zero := rawNum_zero_eq hnum
    funext j
    dsimp only [toVecQ, mulXQ]
    change RatQ.mk (listGetD RawRat.zero (RawRat.zero :: rawTakePad (deg - 1) xs) j.val) =
           QSpec.add (if hj : j.val = 0 then QSpec.zero else RatQ.mk (listGetD RawRat.zero xs (j.val - 1)))
                     (QSpec.mul (RatQ.mk (listGetD RawRat.zero xs (deg - 1))) (RatQ.mk (listGetD RawRat.zero t j.val)))
    rw [hlast, QSpec.zero_mul, QSpec.add_zero]
    cases hjv : j.val with
    | zero => rw [dif_pos rfl]; rfl
    | succ k' =>
      have hne : k' + 1 ≠ 0 := by omega
      rw [dif_neg hne]
      dsimp only [listGetD]
      have hk : k' < deg - 1 := by omega
      rw [rawTakePad_getD (deg - 1) xs k' hk]
      rfl
  · rw [if_neg hnum]
    rw [toVecQ_add, toVecQ_smul]
    funext j
    dsimp only [addVecQ, smulVecQ, mulXQ]
    congr 1
    dsimp only [toVecQ]
    cases hjv : j.val with
    | zero => rw [dif_pos rfl]; rfl
    | succ k' =>
      have hne : k' + 1 ≠ 0 := by omega
      rw [dif_neg hne]
      rfl

def rawActPoly (d : Nat) (t : List RawRat) : List RawRat → List RawRat → List RawRat
  | [], _ => rawVecZero d
  | c :: ps, v =>
    let tail := rawMulX d t (rawActPoly d t ps v)
    if c.num == 0 then tail else rawVecAdd d (rawVecSmul c d v) tail

theorem toVecQ_actPoly {deg : Nat} (hd : 1 ≤ deg) (t ps v : List RawRat) :
    toVecQ deg (rawActPoly deg t ps v) =
      actPolyQ hd (toVecQ deg t) (ps.map RatQ.mk) (toVecQ deg v) := by
  induction ps with
  | nil => exact toVecQ_zero deg
  | cons c ps' ih =>
    dsimp only [rawActPoly, List.map_cons, actPolyQ]
    by_cases hc : c.num == 0
    · rw [if_pos hc]
      rw [toVecQ_mulX hd, ih, rawNum_zero_eq hc, smulVecQ_zero, addVecQ_zero_left]
    · rw [if_neg hc]
      rw [toVecQ_add, toVecQ_smul, toVecQ_mulX hd, ih]

def rawVMul (d : Nat) (t u v : List RawRat) : List RawRat :=
  if rawVecIsZero d u then rawVecZero d
  else if rawVecIsZero d v then rawVecZero d
  else rawActPoly d t (rawTakePad d u) v

theorem toVecQ_vMul {deg : Nat} (hd : 1 ≤ deg) (t u v : List RawRat) :
    toVecQ deg (rawVMul deg t u v) = vMulQ hd (toVecQ deg t) (toVecQ deg u) (toVecQ deg v) := by
  dsimp only [rawVMul]
  by_cases hu : rawVecIsZero deg u = true
  · rw [if_pos hu, toVecQ_zero, rawVecIsZero_sound deg u hu]
    change (nfCommRingSpec hd (toVecQ deg t)).zero =
           (nfCommRingSpec hd (toVecQ deg t)).mul (nfCommRingSpec hd (toVecQ deg t)).zero (toVecQ deg v)
    exact ((nfCommRingSpec hd (toVecQ deg t)).zero_mul _).symm
  · have huf : rawVecIsZero deg u = false := Bool.eq_false_iff.mpr hu
    rw [if_neg (by rw [huf]; exact fun h => Bool.noConfusion h)]
    by_cases hv : rawVecIsZero deg v = true
    · rw [if_pos hv, toVecQ_zero, rawVecIsZero_sound deg v hv]
      change (nfCommRingSpec hd (toVecQ deg t)).zero =
             (nfCommRingSpec hd (toVecQ deg t)).mul (toVecQ deg u) (nfCommRingSpec hd (toVecQ deg t)).zero
      exact ((nfCommRingSpec hd (toVecQ deg t)).mul_zero _).symm
    · have hvf : rawVecIsZero deg v = false := Bool.eq_false_iff.mpr hv
      rw [if_neg (by rw [hvf]; exact fun h => Bool.noConfusion h)]
      rw [toVecQ_actPoly hd, rawTakePad_map_eq]
      rfl

def rawSubstPoly (d : Nat) (t w : List RawRat) : List RawRat → List RawRat
  | [] => rawVecZero d
  | c :: ps =>
    let tail := rawVMul d t w (rawSubstPoly d t w ps)
    if c.num == 0 then tail else rawVecAdd d [c] tail

theorem toVecQ_singleton {deg : Nat} (c : RawRat) :
    toVecQ deg [c] = ratEmbVec deg (RatQ.mk c) := by
  funext j
  dsimp only [toVecQ, ratEmbVec, smulVecQ, e0VecQ]
  cases hj : j.val with
  | zero =>
    have h00 : ((0 : Nat) == 0) = true := rfl
    rw [h00, if_pos rfl, QSpec.mul_one]; rfl
  | succ k =>
    have hk0 : (k + 1 == 0) = false := rfl
    rw [hk0, if_neg (fun h => Bool.noConfusion h), QSpec.mul_zero]
    dsimp only [listGetD]
    cases k <;> rfl

theorem toVecQ_substPoly {deg : Nat} (hd : 1 ≤ deg) (t w ps : List RawRat) :
    toVecQ deg (rawSubstPoly deg t w ps) =
      substPoly (nfCommRingSpec hd (toVecQ deg t)) (ratEmbVec deg) (toVecQ deg w) (ps.map RatQ.mk) := by
  induction ps with
  | nil => exact toVecQ_zero deg
  | cons c ps' ih =>
    dsimp only [rawSubstPoly, List.map_cons, substPoly]
    by_cases hc : c.num == 0
    · rw [if_pos hc]
      rw [toVecQ_vMul hd, ih, rawNum_zero_eq hc, (ratEmbVec_hom hd (toVecQ deg t)).map_zero]
      exact ((nfCommRingSpec hd (toVecQ deg t)).zero_add _).symm
    · rw [if_neg hc]
      rw [toVecQ_add, toVecQ_vMul hd, ih, toVecQ_singleton]
      rfl

def rawEvalNF (d : Nat) (t w u : List RawRat) : List RawRat :=
  rawSubstPoly d t w (rawTakePad d u)

theorem toVecQ_evalNF {deg : Nat} (hd : 1 ≤ deg) (t w u : List RawRat) :
    toVecQ deg (rawEvalNF deg t w u) =
      evalNF (nfCommRingSpec hd (toVecQ deg t)) (ratEmbVec deg) (toVecQ deg w) (toVecQ deg u) := by
  dsimp only [rawEvalNF, evalNF]
  rw [toVecQ_substPoly hd, rawTakePad_map_eq]

theorem pCoeff_map_rat (xs : List RawRat) (n : Nat) :
    pCoeff (xs.map RatQ.mk) n = RatQ.mk (listGetD RawRat.zero xs n) := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ m => exact ih m

private theorem listTake_len {α : Type} (m : Nat) (xs : List α) (h : m ≤ xs.length) :
    (xs.take m).length = m := by
  induction m generalizing xs with
  | zero => rfl
  | succ m' ih =>
    cases xs with
    | nil => dsimp only [List.length_nil] at h; omega
    | cons _ ys =>
      dsimp only [List.take, List.length_cons]
      dsimp only [List.length_cons] at h
      rw [ih ys (by omega)]

theorem minPoly_pEqv_minPolyOfT (minPoly : List RawRat) (hLen : 2 ≤ minPoly.length)
    (hMonic : RawRat.eqBool (listGetD RawRat.zero minPoly (minPoly.length - 1)) RawRat.one = true) :
    let deg := minPoly.length - 1
    let tRaw := (minPoly.take deg).map RawRat.neg
    pEqv (minPoly.map RatQ.mk) (minPolyOfT (toVecQ deg tRaw)) := by
  intro deg tRaw n
  have hd : 1 ≤ deg := by omega
  have htake : (minPoly.take deg).length = deg := listTake_len deg minPoly (by omega)
  rw [pCoeff_map_rat, pCoeff_minPolyOfT]
  by_cases hn : n < deg
  · rw [dif_pos hn]
    dsimp only [toVecQ, tRaw]
    have hmap : ∀ (ys : List RawRat) (k : Nat), k < ys.length →
        listGetD RawRat.zero (ys.map RawRat.neg) k = RawRat.neg (listGetD RawRat.zero ys k) := by
      intro ys; induction ys with
      | nil => intro k hk; dsimp only [List.length_nil] at hk; omega
      | cons y ys' ih =>
        intro k hk
        cases k with
        | zero => rfl
        | succ k' => exact ih k' (by dsimp only [List.length_cons] at hk; omega)
    have htakeGet : ∀ (ys : List RawRat) (m k : Nat), k < m →
        listGetD RawRat.zero (ys.take m) k = listGetD RawRat.zero ys k := by
      intro ys; induction ys with
      | nil => intro m k _; cases m <;> cases k <;> rfl
      | cons y ys' ih =>
        intro m k hk
        cases m with
        | zero => omega
        | succ m' =>
          cases k with
          | zero => rfl
          | succ k' => exact ih m' k' (by omega)
    rw [hmap (minPoly.take deg) n (by rw [htake]; exact hn), htakeGet minPoly deg n hn, RatQ.mk_neg]
    exact (QSpec.neg_neg _).symm
  · by_cases heq : n = deg
    · rw [dif_neg hn, if_pos heq, heq]
      exact Quotient.sound (RawRat.eqBool_sound hMonic)
    · rw [dif_neg hn, if_neg heq]
      have hge : minPoly.length ≤ n := by omega
      have hzero : ∀ (ys : List RawRat) (k : Nat), ys.length ≤ k →
          listGetD RawRat.zero ys k = RawRat.zero := by
        intro ys; induction ys with
        | nil => intro k _; cases k <;> rfl
        | cons _ ys' ih =>
          intro k hk
          cases k with
          | zero => dsimp only [List.length_cons] at hk; omega
          | succ k' => exact ih k' (by dsimp only [List.length_cons] at hk; omega)
      rw [hzero minPoly n hge]; rfl

def rawXVec (d : Nat) (t : List RawRat) : List RawRat :=
  rawMulX d t (rawVecE0 d)

theorem toVecQ_rawXVec {deg : Nat} (hd : 1 ≤ deg) (t : List RawRat) :
    toVecQ deg (rawXVec deg t) = xElemQ hd (toVecQ deg t) := by
  dsimp only [rawXVec, xElemQ]
  rw [toVecQ_mulX hd, toVecQ_e0]
  have hx : redQ hd (toVecQ deg t) [QSpec.zero, QSpec.one] =
      addVecQ (smulVecQ QSpec.zero (e0VecQ deg)) (mulXQ hd (toVecQ deg t) (redQ hd (toVecQ deg t) [QSpec.one])) := rfl
  have hz : redQ hd (toVecQ deg t) [QSpec.one] = e0VecQ deg := by
    dsimp only [redQ]; rw [mulXQ_zero]
    funext j; dsimp only [addVecQ, smulVecQ, zeroVecQ]; rw [QSpec.one_mul, QSpec.add_zero]
  rw [hx, hz, smulVecQ_zero, addVecQ_zero_left]

def checkNfField (minPoly : List RawRat) (conjPoly? : Option (List RawRat)) : Bool :=
  decide (2 ≤ minPoly.length) &&
  RawRat.eqBool (listGetD RawRat.zero minPoly (minPoly.length - 1)) RawRat.one &&
  match conjPoly? with
  | none => true
  | some cp =>
    let deg := minPoly.length - 1
    let tRaw := (minPoly.take deg).map RawRat.neg
    rawVecEq deg (rawSubstPoly deg tRaw cp minPoly) (rawVecZero deg) &&
    rawVecEq deg (rawEvalNF deg tRaw cp cp) (rawXVec deg tRaw)

def nfRawStarSpec (minPoly : List RawRat) (conjPoly? : Option (List RawRat))
    (hOk : checkNfField minPoly conjPoly? = true) :
    RawStarSpec (List RawRat) (VecQ (minPoly.length - 1)) :=
  let deg := minPoly.length - 1
  let hLen : 2 ≤ minPoly.length := by
    dsimp only [checkNfField] at hOk
    exact of_decide_eq_true (boolAndL' (boolAndL' hOk))
  let hMonic : RawRat.eqBool (listGetD RawRat.zero minPoly deg) RawRat.one = true := by
    dsimp only [checkNfField] at hOk
    exact boolAndR' (boolAndL' hOk)
  let hd : 1 ≤ deg := by dsimp only [deg]; omega
  let tRaw := (minPoly.take deg).map RawRat.neg
  let tQ := toVecQ deg tRaw
  match hcp : conjPoly? with
  | none =>
    { ring := trivialHermitianRingSpec (nfCommRingSpec hd tQ) (nfCommRingSpec_zero_ne_one hd tQ)
      toVal := toVecQ deg
      rZero := rawVecZero deg
      rOne := rawVecE0 deg
      rAdd := rawVecAdd deg
      rNeg := rawVecNeg deg
      rMul := rawVMul deg tRaw
      rStar := fun x => x
      rEq := rawVecEq deg
      toVal_zero := toVecQ_zero deg
      toVal_one := toVecQ_e0 deg
      toVal_add := toVecQ_add deg
      toVal_neg := toVecQ_neg deg
      toVal_mul := toVecQ_vMul hd tRaw
      toVal_star := fun _ => rfl
      rEq_sound := rawVecEq_sound deg }
  | some cp =>
    let hTail : rawVecEq deg (rawSubstPoly deg tRaw cp minPoly) (rawVecZero deg) = true ∧
                rawVecEq deg (rawEvalNF deg tRaw cp cp) (rawXVec deg tRaw) = true := by
      dsimp only [checkNfField] at hOk
      have hc := boolAndR' hOk
      exact ⟨boolAndL' hc, boolAndR' hc⟩
    let cQ := toVecQ deg cp
    let hRoot : substPoly (nfCommRingSpec hd tQ) (ratEmbVec deg) cQ (minPolyOfT tQ) = zeroVecQ deg := by
      have h1 := rawVecEq_sound deg _ _ hTail.1
      rw [toVecQ_substPoly hd, toVecQ_zero] at h1
      have hmp := substPoly_pEqv (nfCommRingSpec hd tQ) (ratEmbVec deg) (ratEmbVec_hom hd tQ) cQ
        (minPoly_pEqv_minPolyOfT minPoly hLen hMonic)
      exact hmp.symm.trans h1
    let hInvol : evalNF (nfCommRingSpec hd tQ) (ratEmbVec deg) cQ cQ = xElemQ hd tQ := by
      have h2 := rawVecEq_sound deg _ _ hTail.2
      rw [toVecQ_evalNF hd, toVecQ_rawXVec hd] at h2
      exact h2
    { ring := nfHermitianRingSpec hd tQ cQ hRoot hInvol
      toVal := toVecQ deg
      rZero := rawVecZero deg
      rOne := rawVecE0 deg
      rAdd := rawVecAdd deg
      rNeg := rawVecNeg deg
      rMul := rawVMul deg tRaw
      rStar := rawEvalNF deg tRaw cp
      rEq := rawVecEq deg
      toVal_zero := toVecQ_zero deg
      toVal_one := toVecQ_e0 deg
      toVal_add := toVecQ_add deg
      toVal_neg := toVecQ_neg deg
      toVal_mul := toVecQ_vMul hd tRaw
      toVal_star := toVecQ_evalNF hd tRaw cp
      rEq_sound := rawVecEq_sound deg }

/-! ## 4. Balanced Partitions, Index Splitting, Sorting & Strict Grouping -/

def countTrue : List Bool → Nat
  | [] => 0
  | true :: bs => countTrue bs + 1
  | false :: bs => countTrue bs

def countFalseList : List Bool → Nat
  | [] => 0
  | true :: bs => countFalseList bs
  | false :: bs => countFalseList bs + 1

theorem countTrue_add_countFalseList (ms : List Bool) :
    countTrue ms + countFalseList ms = ms.length := by
  induction ms with
  | nil => rfl
  | cons b bs ih => cases b <;> dsimp only [countTrue, countFalseList, List.length_cons] <;> omega

def combBoolLists : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, k =>
    let without := (combBoolLists n k).map (false :: ·)
    let withT := if k == 0 then [] else (combBoolLists n (k - 1)).map (true :: ·)
    withT ++ without

theorem combBoolLists_complete (n k : Nat) (ms : List Bool)
    (hl : ms.length = n) (hc : countTrue ms = k) : ms ∈ combBoolLists n k := by
  induction n generalizing k ms with
  | zero =>
    cases ms with
    | nil =>
      dsimp only [countTrue] at hc; subst hc
      exact List.Mem.head []
    | cons _ _ => dsimp only [List.length_cons] at hl; omega
  | succ m ih =>
    cases ms with
    | nil => dsimp only [List.length_nil] at hl; omega
    | cons b bs =>
      dsimp only [List.length_cons] at hl
      dsimp only [combBoolLists]
      cases b with
      | false =>
        dsimp only [countTrue] at hc
        apply List.mem_append_right
        exact List.mem_map_of_mem _ (ih k bs (by omega) hc)
      | true =>
        dsimp only [countTrue] at hc
        have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
        apply List.mem_append_left
        rw [hk0, if_neg (fun h => Bool.noConfusion h)]
        exact List.mem_map_of_mem _ (ih (k - 1) bs (by omega) (by omega))

def allLt (d : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < d) && allLt d xs

theorem allLt_iff (d : Nat) (xs : List Nat) :
    allLt d xs = true ↔ ∀ x ∈ xs, x < d := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ h; cases h
    · intro _; rfl
  | cons y ys ih =>
    dsimp only [allLt]
    constructor
    · intro h x hx
      have hy : y < d := of_decide_eq_true (boolAndL' h)
      have hys := (ih.mp (boolAndR' h))
      cases hx with
      | head => exact hy
      | tail _ ht => exact hys x ht
    · intro h
      have hy : decide (y < d) = true := decide_eq_true (h y (List.Mem.head _))
      have hys : allLt d ys = true := ih.mpr (fun z hz => h z (List.Mem.tail _ hz))
      rw [hy, hys]; rfl

def splitIdxList (d : Nat) : List Bool → List Nat → Nat × Nat
  | true :: ms, x :: xs =>
    let p := splitIdxList d ms xs
    (x + d * p.1, p.2)
  | false :: ms, x :: xs =>
    let p := splitIdxList d ms xs
    (p.1, x + d * p.2)
  | _, _ => (0, 0)

def mergeIdxList (d : Nat) : List Bool → Nat → Nat → List Nat
  | [], _, _ => []
  | true :: ms, r, c => (r % d) :: mergeIdxList d ms (r / d) c
  | false :: ms, r, c => (c % d) :: mergeIdxList d ms r (c / d)

theorem mergeIdxList_len (d : Nat) (ms : List Bool) (r c : Nat) :
    (mergeIdxList d ms r c).length = ms.length := by
  induction ms generalizing r c with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> dsimp only [mergeIdxList, List.length_cons] <;> rw [ih]

theorem mergeIdxList_allLt {d : Nat} (hd : 1 ≤ d) (ms : List Bool) (r c : Nat) :
    allLt d (mergeIdxList d ms r c) = true := by
  induction ms generalizing r c with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> dsimp only [mergeIdxList, allLt]
    · have hm : c % d < d := Nat.mod_lt c hd
      rw [decide_eq_true hm, ih r (c / d)]; rfl
    · have hm : r % d < d := Nat.mod_lt r hd
      rw [decide_eq_true hm, ih (r / d) c]; rfl

theorem splitIdxList_lt {d : Nat} (_hd : 1 ≤ d) (ms : List Bool) (xs : List Nat)
    (hlen : xs.length = ms.length) (hlt : allLt d xs = true) :
    (splitIdxList d ms xs).1 < d ^ countTrue ms ∧ (splitIdxList d ms xs).2 < d ^ countFalseList ms := by
  induction ms generalizing xs with
  | nil =>
    cases xs with
    | nil =>
      have h0 : 0 < d ^ 0 := by simp only [Nat.pow_zero]; omega
      exact ⟨h0, h0⟩
    | cons _ _ => dsimp only [List.length_cons, List.length_nil] at hlen; omega
  | cons b bs ih =>
    cases xs with
    | nil => dsimp only [List.length_cons, List.length_nil] at hlen; omega
    | cons y ys =>
      dsimp only [List.length_cons] at hlen
      dsimp only [allLt] at hlt
      have hy : y < d := of_decide_eq_true (boolAndL' hlt)
      have hrec := ih ys (by omega) (boolAndR' hlt)
      cases b with
      | true =>
        dsimp only [splitIdxList, countTrue, countFalseList]
        refine ⟨?_, hrec.2⟩
        have h1 : (splitIdxList d bs ys).1 + 1 ≤ d ^ countTrue bs := hrec.1
        have hmul : d * ((splitIdxList d bs ys).1 + 1) ≤ d * d ^ countTrue bs :=
          Nat.mul_le_mul_left d h1
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (d * _) d] at hmul
        rw [Nat.pow_succ']
        have hstep : y + d * (splitIdxList d bs ys).1 < d + d * (splitIdxList d bs ys).1 :=
          Nat.add_lt_add_right hy _
        exact Nat.lt_of_lt_of_le hstep hmul
      | false =>
        dsimp only [splitIdxList, countTrue, countFalseList]
        refine ⟨hrec.1, ?_⟩
        have h2 : (splitIdxList d bs ys).2 + 1 ≤ d ^ countFalseList bs := hrec.2
        have hmul : d * ((splitIdxList d bs ys).2 + 1) ≤ d * d ^ countFalseList bs :=
          Nat.mul_le_mul_left d h2
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (d * _) d] at hmul
        rw [Nat.pow_succ']
        have hstep : y + d * (splitIdxList d bs ys).2 < d + d * (splitIdxList d bs ys).2 :=
          Nat.add_lt_add_right hy _
        exact Nat.lt_of_lt_of_le hstep hmul

theorem split_merge_eq {d : Nat} (_hd : 1 ≤ d) (ms : List Bool) (r c : Nat)
    (hr : r < d ^ countTrue ms) (hc : c < d ^ countFalseList ms) :
    splitIdxList d ms (mergeIdxList d ms r c) = (r, c) := by
  induction ms generalizing r c with
  | nil =>
    dsimp only [countTrue, countFalseList, Nat.pow_zero] at hr hc
    have hr0 : r = 0 := by omega
    have hc0 : c = 0 := by omega
    rw [hr0, hc0]; rfl
  | cons b bs ih =>
    cases b with
    | true =>
      dsimp only [countTrue, countFalseList] at hr hc
      rw [Nat.pow_succ'] at hr
      have hrdiv : r / d < d ^ countTrue bs := Nat.div_lt_of_lt_mul hr
      dsimp only [mergeIdxList, splitIdxList]
      rw [ih (r / d) c hrdiv hc]
      dsimp only
      congr 1
      rw [Nat.add_comm (r % d), Nat.div_add_mod]
    | false =>
      dsimp only [countTrue, countFalseList] at hr hc
      rw [Nat.pow_succ'] at hc
      have hcdiv : c / d < d ^ countFalseList bs := Nat.div_lt_of_lt_mul hc
      dsimp only [mergeIdxList, splitIdxList]
      rw [ih r (c / d) hr hcdiv]
      dsimp only
      congr 1
      rw [Nat.add_comm (c % d), Nat.div_add_mod]

theorem merge_split_eq {d : Nat} (hd : 1 ≤ d) (ms : List Bool) (xs : List Nat)
    (hlen : xs.length = ms.length) (hlt : allLt d xs = true) :
    mergeIdxList d ms (splitIdxList d ms xs).1 (splitIdxList d ms xs).2 = xs := by
  induction ms generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => dsimp only [List.length_nil, List.length_cons] at hlen; omega
  | cons b bs ih =>
    cases xs with
    | nil => dsimp only [List.length_nil, List.length_cons] at hlen; omega
    | cons y ys =>
      dsimp only [List.length_cons] at hlen
      dsimp only [allLt] at hlt
      have hy : y < d := of_decide_eq_true (boolAndL' hlt)
      have hrec := ih ys (by omega) (boolAndR' hlt)
      have hmod : (y + d * (splitIdxList d bs ys).1) % d = y := by
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hy
      have hdiv : (y + d * (splitIdxList d bs ys).1) / d = (splitIdxList d bs ys).1 := by
        rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hy, Nat.zero_add]
      have hmod2 : (y + d * (splitIdxList d bs ys).2) % d = y := by
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hy
      have hdiv2 : (y + d * (splitIdxList d bs ys).2) / d = (splitIdxList d bs ys).2 := by
        rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hy, Nat.zero_add]
      cases b with
      | true =>
        dsimp only [splitIdxList, mergeIdxList]
        rw [hmod, hdiv, hrec]
      | false =>
        dsimp only [splitIdxList, mergeIdxList]
        rw [hmod2, hdiv2, hrec]

def encodeIdxList (d : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + d * encodeIdxList d xs

def listToFinIdx : (n d : Nat) → (xs : List Nat) → xs.length = n → allLt d xs = true → Fin n → Fin d
  | 0, _, _, _, _, i => Fin.elim0 i
  | _ + 1, _, [], hl, _, _ => absurd hl (by dsimp only [List.length_nil]; omega)
  | m + 1, d, x :: xs, hl, hlt, i =>
    if hi : i.val = 0 then ⟨x, of_decide_eq_true (boolAndL' hlt)⟩
    else listToFinIdx m d xs (by dsimp only [List.length_cons] at hl; omega) (boolAndR' hlt) ⟨i.val - 1, by omega⟩

def finIdxToList {n d : Nat} (x : Fin n → Fin d) : List Nat :=
  finToList (fun i => (x i).val)

theorem finIdxToList_listToFinIdx (n d : Nat) (xs : List Nat)
    (hl : xs.length = n) (hlt : allLt d xs = true) :
    finIdxToList (listToFinIdx n d xs hl hlt) = xs := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => dsimp only [List.length_cons] at hl; omega
  | succ m ih =>
    cases xs with
    | nil => dsimp only [List.length_nil] at hl; omega
    | cons y ys =>
      dsimp only [finIdxToList, finToList]
      congr 1
      have hcon : (fun i : Fin m => (listToFinIdx (m + 1) d (y :: ys) hl hlt i.succ).val) =
          (fun i : Fin m => (listToFinIdx m d ys (by dsimp only [List.length_cons] at hl; omega) (boolAndR' hlt) i).val) := by
        funext i
        dsimp only [listToFinIdx]
        have hne : i.succ.val ≠ 0 := by dsimp only [Fin.succ]; omega
        rw [dif_neg hne]
        rfl
      change finToList (fun i : Fin m => (listToFinIdx (m + 1) d (y :: ys) hl hlt i.succ).val) = ys
      rw [hcon]
      exact ih ys (by dsimp only [List.length_cons] at hl; omega) (boolAndR' hlt)

/-! ### Bottom-Up Mergesort & Strict Grouping (`listSum` Invariance) -/

def mergeSorted {α : Type} (key : α → Nat) : List α → List α → List α
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if key x ≤ key y then x :: mergeSorted key xs (y :: ys)
    else y :: mergeSorted key (x :: xs) ys

def mergePairs {α : Type} (key : α → Nat) : List (List α) → List (List α)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => mergeSorted key xs ys :: mergePairs key rest

def mergeAllAux {α : Type} (key : α → Nat) : Nat → List (List α) → List α
  | 0, xss => xss.flatMap id
  | _ + 1, [] => []
  | _ + 1, [xs] => xs
  | f + 1, xss => mergeAllAux key f (mergePairs key xss)

def sortBy {α : Type} (key : α → Nat) (xs : List α) : List α :=
  mergeAllAux key xs.length (xs.map (fun x => [x]))

theorem listSum_mergeSorted {α β : Type} (R : CommRingSpec β) (f : α → β)
    (key : α → Nat) (xs ys : List α) :
    listSum R ((mergeSorted key xs ys).map f) =
      R.add (listSum R (xs.map f)) (listSum R (ys.map f)) := by
  induction xs generalizing ys with
  | nil =>
    unfold mergeSorted
    cases ys with
    | nil => dsimp only [List.map_nil, listSum]; exact (R.zero_add R.zero).symm
    | cons y ys => dsimp only [List.map_nil, listSum]; exact (R.zero_add _).symm
  | cons x xs ihx =>
    induction ys with
    | nil => unfold mergeSorted; dsimp only [List.map_nil, listSum]; exact (R.add_zero _).symm
    | cons y ys ihy =>
      unfold mergeSorted
      by_cases hle : key x ≤ key y
      · rw [if_pos hle]
        dsimp only [List.map_cons, listSum]
        rw [ihx (y :: ys), R.add_assoc]; rfl
      · rw [if_neg hle]
        dsimp only [List.map_cons, listSum]
        rw [ihy]
        dsimp only [List.map_cons, listSum]
        rw [← R.add_assoc (f y), R.add_comm (f y) _, R.add_assoc]

theorem listSum_mergePairs {α β : Type} (R : CommRingSpec β) (f : α → β)
    (key : α → Nat) (xss : List (List α)) :
    listSum R (xss.map (fun xs => listSum R (xs.map f))) =
      listSum R ((mergePairs key xss).map (fun xs => listSum R (xs.map f))) := by
  match xss with
  | [] => rfl
  | [xs] => rfl
  | xs :: ys :: rest =>
    dsimp only [mergePairs, List.map_cons, listSum]
    rw [listSum_mergeSorted, listSum_mergePairs R f key rest, R.add_assoc]

theorem listSum_mergeAllAux {α β : Type} (R : CommRingSpec β) (f : α → β)
    (key : α → Nat) (fuel : Nat) (xss : List (List α)) :
    listSum R ((mergeAllAux key fuel xss).map f) =
      listSum R (xss.map (fun xs => listSum R (xs.map f))) := by
  induction fuel generalizing xss with
  | zero =>
    dsimp only [mergeAllAux]
    rw [listSum_flatMap]
    rfl
  | succ f' ih =>
    match xss with
    | [] => rfl
    | [xs] =>
      dsimp only [mergeAllAux, List.map_cons, List.map_nil, listSum]
      exact (R.add_zero _).symm
    | xs :: ys :: rest =>
      dsimp only [mergeAllAux]
      rw [ih (mergePairs key (xs :: ys :: rest)), ← listSum_mergePairs]

theorem listSum_sortBy {α β : Type} (R : CommRingSpec β) (f : α → β)
    (key : α → Nat) (xs : List α) :
    listSum R ((sortBy key xs).map f) = listSum R (xs.map f) := by
  dsimp only [sortBy]
  rw [listSum_mergeAllAux]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.map_cons, List.map_nil, listSum]
    rw [R.add_zero, ih]

theorem mem_mergeSorted {α : Type} (key : α → Nat) (xs ys : List α) {z : α}
    (hz : z ∈ mergeSorted key xs ys) : z ∈ xs ∨ z ∈ ys := by
  induction xs generalizing ys with
  | nil => unfold mergeSorted at hz; exact Or.inr hz
  | cons x xs ihx =>
    induction ys with
    | nil => unfold mergeSorted at hz; exact Or.inl hz
    | cons y ys ihy =>
      unfold mergeSorted at hz
      by_cases hle : key x ≤ key y
      · rw [if_pos hle] at hz
        cases hz with
        | head => exact Or.inl (List.Mem.head _)
        | tail _ hmem =>
          rcases ihx (y :: ys) hmem with h1 | h2
          · exact Or.inl (List.Mem.tail _ h1)
          · exact Or.inr h2
      · rw [if_neg hle] at hz
        cases hz with
        | head => exact Or.inr (List.Mem.head _)
        | tail _ hmem =>
          rcases ihy hmem with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.Mem.tail _ h2)

theorem mem_mergePairs {α : Type} (key : α → Nat) (xss : List (List α)) {z : α}
    {xs : List α} (hxs : xs ∈ mergePairs key xss) (hz : z ∈ xs) :
    ∃ ys ∈ xss, z ∈ ys := by
  match xss with
  | [] => dsimp only [mergePairs] at hxs; cases hxs
  | [a] =>
    dsimp only [mergePairs] at hxs
    refine ⟨a, List.Mem.head _, ?_⟩
    cases hxs with | head => exact hz | tail _ h => cases h
  | a :: b :: rest =>
    dsimp only [mergePairs] at hxs
    cases hxs with
    | head =>
      rcases mem_mergeSorted key a b hz with ha | hb
      · exact ⟨a, List.Mem.head _, ha⟩
      · exact ⟨b, List.Mem.tail _ (List.Mem.head _), hb⟩
    | tail _ hmem =>
      obtain ⟨ys, hys, hzy⟩ := mem_mergePairs key rest hmem hz
      exact ⟨ys, List.Mem.tail _ (List.Mem.tail _ hys), hzy⟩

theorem mem_mergeAllAux {α : Type} (key : α → Nat) (fuel : Nat) (xss : List (List α)) {z : α}
    (hz : z ∈ mergeAllAux key fuel xss) : ∃ xs ∈ xss, z ∈ xs := by
  induction fuel generalizing xss with
  | zero =>
    dsimp only [mergeAllAux] at hz
    exact List.mem_flatMap.mp hz
  | succ f' ih =>
    match xss with
    | [] => dsimp only [mergeAllAux] at hz; cases hz
    | [a] => dsimp only [mergeAllAux] at hz; exact ⟨a, List.Mem.head _, hz⟩
    | a :: b :: rest =>
      dsimp only [mergeAllAux] at hz
      obtain ⟨ys, hys, hzy⟩ := ih (mergePairs key (a :: b :: rest)) hz
      exact mem_mergePairs key (a :: b :: rest) hys hzy

theorem mem_sortBy {α : Type} (key : α → Nat) (xs : List α) {z : α}
    (hz : z ∈ sortBy key xs) : z ∈ xs := by
  dsimp only [sortBy] at hz
  obtain ⟨ys, hys, hzy⟩ := mem_mergeAllAux key xs.length (xs.map (fun x => [x])) hz
  obtain ⟨x, hx, hyeq⟩ := List.mem_map.mp hys
  rw [← hyeq] at hzy
  cases hzy with
  | head => exact hx
  | tail _ h => cases h

def groupByStrictAux {α : Type} (key : α → Nat) : List α → Option (List (Nat × List α))
  | [] => some []
  | x :: xs =>
    match groupByStrictAux key xs with
    | none => none
    | some [] => some [(key x, [x])]
    | some ((k', grp) :: rest) =>
      if key x == k' then some ((k', x :: grp) :: rest)
      else if key x < k' then some ((key x, [x]) :: (k', grp) :: rest)
      else none

def IsStrictAsc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ IsStrictAsc (b :: rest)

theorem isStrictAsc_gt_all {k : Nat} {ks : List Nat} (hasc : IsStrictAsc (k :: ks)) :
    ∀ k' ∈ ks, k < k' := by
  induction ks generalizing k with
  | nil => intro _ h; cases h
  | cons b bs ih =>
    dsimp only [IsStrictAsc] at hasc
    intro k' hk'
    cases hk' with
    | head => exact hasc.1
    | tail _ hmem => exact Nat.lt_trans hasc.1 (ih hasc.2 k' hmem)

theorem groupByStrictAux_spec {α : Type} (key : α → Nat) (xs : List α)
    (buckets : List (Nat × List α))
    (hsome : groupByStrictAux key xs = some buckets) :
    buckets.flatMap Prod.snd = xs ∧
    (∀ b ∈ buckets, ∀ y ∈ b.2, key y = b.1) ∧
    IsStrictAsc (buckets.map Prod.fst) ∧
    (∀ b ∈ buckets, b.2 ≠ []) := by
  induction xs generalizing buckets with
  | nil =>
    dsimp only [groupByStrictAux] at hsome
    cases hsome
    exact ⟨rfl, fun _ h => False.elim (by cases h), trivial, fun _ h => False.elim (by cases h)⟩
  | cons x xs ih =>
    dsimp only [groupByStrictAux] at hsome
    cases hrec : groupByStrictAux key xs with
    | none => rw [hrec] at hsome; cases hsome
    | some prev =>
      rw [hrec] at hsome
      have ⟨hflat, hkeys, hasc, hne⟩ := ih prev hrec
      cases prev with
      | nil =>
        dsimp only at hsome
        cases hsome
        refine ⟨?_, ?_, trivial, ?_⟩
        · have hf : [(key x, [x])].flatMap Prod.snd = [x] := rfl
          have hnil : ([] : List (Nat × List α)).flatMap Prod.snd = [] := rfl
          rw [hf]; rw [hnil] at hflat; rw [← hflat]
        · intro b hb y hy
          cases hb with
          | head => cases hy with | head => rfl | tail _ h => cases h
          | tail _ h => cases h
        · intro b hb hmt
          cases hb with
          | head => cases hmt
          | tail _ h => cases h
      | cons hd rest =>
        dsimp only at hsome
        by_cases heq : (key x == hd.1) = true
        · rw [heq, if_pos rfl] at hsome
          cases hsome
          refine ⟨?_, ?_, hasc, ?_⟩
          · have hf1 : (hd :: rest).flatMap Prod.snd = hd.2 ++ rest.flatMap Prod.snd := rfl
            have hf2 : hd.2 ++ rest.flatMap Prod.snd = xs := hf1.symm.trans hflat
            change x :: (hd.2 ++ rest.flatMap Prod.snd) = x :: xs
            rw [hf2]
          · intro b hb y hy
            cases hb with
            | head =>
              cases hy with
              | head => exact beq_iff_eq.mp heq
              | tail _ ht => exact hkeys hd (List.Mem.head _) y ht
            | tail _ htb => exact hkeys b (List.Mem.tail _ htb) y hy
          · intro b hb hmt
            cases hb with
            | head => cases hmt
            | tail _ htb => exact hne b (List.Mem.tail _ htb) hmt
        · have heqf : (key x == hd.1) = false := Bool.eq_false_iff.mpr heq
          rw [heqf, if_neg (fun h => Bool.noConfusion h)] at hsome
          by_cases hlt : key x < hd.1
          · rw [if_pos hlt] at hsome
            cases hsome
            refine ⟨?_, ?_, ⟨hlt, hasc⟩, ?_⟩
            · have hf1 : (hd :: rest).flatMap Prod.snd = hd.2 ++ rest.flatMap Prod.snd := rfl
              change [x] ++ (hd.2 ++ rest.flatMap Prod.snd) = x :: xs
              rw [← hf1, hflat]; rfl
            · intro b hb y hy
              cases hb with
              | head => cases hy with | head => rfl | tail _ h => cases h
              | tail _ htb => exact hkeys b htb y hy
            · intro b hb hmt
              cases hb with
              | head => cases hmt
              | tail _ htb => exact hne b htb hmt
          · rw [if_neg hlt] at hsome
            cases hsome

theorem bucket_filter_sum {α β : Type} (R : CommRingSpec β) (key : α → Nat)
    (buckets : List (Nat × List α))
    (hkeys : ∀ b ∈ buckets, ∀ y ∈ b.2, key y = b.1)
    (hasc : IsStrictAsc (buckets.map Prod.fst))
    (k0 : Nat) (grp0 : List α) (hmem : (k0, grp0) ∈ buckets) (g : α → β) :
    listSum R (buckets.map (fun b => listSum R (b.2.map (fun y => if key y == k0 then g y else R.zero)))) =
      listSum R (grp0.map g) := by
  induction buckets with
  | nil => cases hmem
  | cons b rest ih =>
    dsimp only [List.map_cons, listSum]
    have hrest_keys : ∀ b' ∈ rest, ∀ y ∈ b'.2, key y = b'.1 :=
      fun b' hb' y hy => hkeys b' (List.Mem.tail _ hb') y hy
    have hrest_asc : IsStrictAsc (rest.map Prod.fst) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hasc.2
    cases hmem with
    | head =>
      have hb_eq : listSum R (grp0.map (fun y => if key y == k0 then g y else R.zero)) =
          listSum R (grp0.map g) := by
        apply listSum_ext_map
        intro y hy
        have hyk : key y = k0 := hkeys (k0, grp0) (List.Mem.head _) y hy
        have hbeq : (key y == k0) = true := beq_iff_eq.mpr hyk
        rw [hbeq, if_pos rfl]
      have hrest_zero : listSum R (rest.map (fun b' => listSum R (b'.2.map (fun y => if key y == k0 then g y else R.zero)))) = R.zero := by
        apply listSum_zero_map
        intro b' hb'
        apply listSum_zero_map
        intro y hy
        have hyk : key y = b'.1 := hrest_keys b' hb' y hy
        have hgt : k0 < b'.1 := isStrictAsc_gt_all hasc b'.1 (List.mem_map_of_mem _ hb')
        have hne : (key y == k0) = false := beq_false_of_ne (by omega)
        rw [hne, if_neg (fun h => Bool.noConfusion h)]
      rw [hb_eq, hrest_zero, R.add_zero]
    | tail _ hmem_rest =>
      have hne_b : b.1 ≠ k0 := by
        intro heq
        have hgt : b.1 < k0 := isStrictAsc_gt_all hasc k0 (List.mem_map_of_mem _ hmem_rest)
        omega
      have hb_zero : listSum R (b.2.map (fun y => if key y == k0 then g y else R.zero)) = R.zero := by
        apply listSum_zero_map
        intro y hy
        have hyk : key y = b.1 := hkeys b (List.Mem.head _) y hy
        have hbf : (key y == k0) = false := beq_false_of_ne (by omega)
        rw [hbf, if_neg (fun h => Bool.noConfusion h)]
      rw [hb_zero, R.zero_add]
      exact ih hrest_keys hrest_asc hmem_rest

theorem bucket_filter_absent {α β : Type} (R : CommRingSpec β) (key : α → Nat)
    (buckets : List (Nat × List α))
    (hkeys : ∀ b ∈ buckets, ∀ y ∈ b.2, key y = b.1)
    (k0 : Nat) (hnone : ∀ grp, (k0, grp) ∉ buckets) (g : α → β) :
    listSum R (buckets.map (fun b => listSum R (b.2.map (fun y => if key y == k0 then g y else R.zero)))) =
      R.zero := by
  apply listSum_zero_map
  intro b hb
  apply listSum_zero_map
  intro y hy
  have hyk : key y = b.1 := hkeys b hb y hy
  have hne : key y ≠ k0 := by
    intro heq
    apply hnone b.2
    have hbp : b = (k0, b.2) := Prod.ext (hyk.symm.trans heq) rfl
    rw [← hbp]; exact hb
  have hbf : (key y == k0) = false := beq_false_of_ne hne
  rw [hbf, if_neg (fun h => Bool.noConfusion h)]

/-! ## 5. Sparse Balanced-Cut Matricization Verifier & Soundness Theorem -/

def checkGramBuckets {E α : Type} (RS : RawStarSpec E α) (dk : Nat) (dNorm : E) :
    Nat → List (Nat × List (Nat × E)) → Bool
  | r, [] => r == dk
  | r, (pk, grp) :: rest =>
    let r1 := pk / dk
    let r2 := pk % dk
    let s := grp.foldl (fun acc p => RS.rAdd acc p.2) RS.rZero
    if r1 == r2 then
      (r1 == r) && RS.rEq s dNorm && checkGramBuckets RS dk dNorm (r + 1) rest
    else
      RS.rEq s RS.rZero && checkGramBuckets RS dk dNorm r rest

theorem foldl_add_eq {E α : Type} (RS : RawStarSpec E α) (acc : E) (grp : List (Nat × E)) :
    RS.toVal (grp.foldl (fun a p => RS.rAdd a p.2) acc) =
      RS.ring.add (RS.toVal acc) (listSum RS.ring.toCommRingSpec (grp.map (fun p => RS.toVal p.2))) := by
  induction grp generalizing acc with
  | nil => dsimp only [List.foldl, List.map_nil, listSum]; exact (RS.ring.add_zero _).symm
  | cons p ps ih =>
    dsimp only [List.foldl, List.map_cons, listSum]
    rw [ih (RS.rAdd acc p.2), RS.toVal_add, RS.ring.add_assoc]

theorem foldl_zero_sum {E α : Type} (RS : RawStarSpec E α) (grp : List (Nat × E)) :
    RS.toVal (grp.foldl (fun a p => RS.rAdd a p.2) RS.rZero) =
      listSum RS.ring.toCommRingSpec (grp.map (fun p => RS.toVal p.2)) := by
  rw [foldl_add_eq, RS.toVal_zero, RS.ring.zero_add]

theorem checkGramBuckets_sound {E α : Type} (RS : RawStarSpec E α) (dk : Nat) (hdk : 1 ≤ dk)
    (dNorm : E) (r0 : Nat) (bs : List (Nat × List (Nat × E)))
    (hbound : ∀ b ∈ bs, b.1 < dk * dk)
    (hasc : IsStrictAsc (bs.map Prod.fst))
    (hchk : checkGramBuckets RS dk dNorm r0 bs = true) :
    (∀ pk grp, (pk, grp) ∈ bs →
      listSum RS.ring.toCommRingSpec (grp.map (fun p => RS.toVal p.2)) =
        if pk / dk = pk % dk then RS.toVal dNorm else RS.ring.zero) ∧
    (∀ q, r0 ≤ q → q < dk → ∃ grp, (q * dk + q, grp) ∈ bs) ∧
    (∀ b ∈ bs, b.1 / dk = b.1 % dk → r0 ≤ b.1 / dk ∧ b.1 / dk < dk) := by
  induction bs generalizing r0 with
  | nil =>
    dsimp only [checkGramBuckets] at hchk
    have hr : r0 = dk := beq_iff_eq.mp hchk
    refine ⟨fun _ _ h => False.elim (by cases h), ?_, fun _ h => False.elim (by cases h)⟩
    intro q h1 h2; omega
  | cons b rest ih =>
    rcases b with ⟨pk, grp⟩
    dsimp only [checkGramBuckets] at hchk
    have hpk_lt : pk < dk * dk := hbound (pk, grp) (List.Mem.head _)
    have hr1_lt : pk / dk < dk := Nat.div_lt_of_lt_mul hpk_lt
    have hr2_lt : pk % dk < dk := Nat.mod_lt pk hdk
    have hrest_bound : ∀ b' ∈ rest, b'.1 < dk * dk := fun b' hb' => hbound b' (List.Mem.tail _ hb')
    have hrest_asc : IsStrictAsc (rest.map Prod.fst) := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hasc.2
    by_cases hdiag : (pk / dk == pk % dk) = true
    · rw [hdiag, if_pos rfl] at hchk
      have h1 : (pk / dk == r0) = true := boolAndL' (boolAndL' hchk)
      have h2 : RS.rEq (grp.foldl (fun acc p => RS.rAdd acc p.2) RS.rZero) dNorm = true :=
        boolAndR' (boolAndL' hchk)
      have h3 : checkGramBuckets RS dk dNorm (r0 + 1) rest = true := boolAndR' hchk
      have hr1_eq : pk / dk = r0 := beq_iff_eq.mp h1
      have hr12_eq : pk / dk = pk % dk := beq_iff_eq.mp hdiag
      have hpk_val : pk = r0 * dk + r0 := by
        have hdm := Nat.div_add_mod pk dk
        rw [Nat.mul_comm dk (pk / dk), hr1_eq, ← hr12_eq, hr1_eq] at hdm
        exact hdm.symm
      have hs_eq : listSum RS.ring.toCommRingSpec (grp.map (fun p => RS.toVal p.2)) = RS.toVal dNorm := by
        rw [← foldl_zero_sum]; exact RS.rEq_sound _ _ h2
      have ⟨ihSum, ihCov, ihRange⟩ := ih (r0 + 1) hrest_bound hrest_asc h3
      refine ⟨?_, ?_, ?_⟩
      · intro pk' grp' hmem
        cases hmem with
        | head => rw [if_pos hr12_eq]; exact hs_eq
        | tail _ hm => exact ihSum pk' grp' hm
      · intro q hq1 hq2
        by_cases hqr : q = r0
        · subst hqr
          refine ⟨grp, ?_⟩
          rw [← hpk_val]; exact List.Mem.head _
        · have hrec := ihCov q (by omega) hq2
          obtain ⟨g', hg'⟩ := hrec
          exact ⟨g', List.Mem.tail _ hg'⟩
      · intro b' hb' hdb
        cases hb' with
        | head =>
          dsimp only
          rw [hr1_eq]
          exact ⟨Nat.le_refl _, by rw [← hr1_eq]; exact hr1_lt⟩
        | tail _ hm =>
          have ⟨hlo, hhi⟩ := ihRange b' hm hdb
          exact ⟨by omega, hhi⟩
    · have hdiagf : (pk / dk == pk % dk) = false := Bool.eq_false_iff.mpr hdiag
      rw [hdiagf, if_neg (fun h => Bool.noConfusion h)] at hchk
      have h1 : RS.rEq (grp.foldl (fun acc p => RS.rAdd acc p.2) RS.rZero) RS.rZero = true :=
        boolAndL' hchk
      have h2 : checkGramBuckets RS dk dNorm r0 rest = true := boolAndR' hchk
      have hne : pk / dk ≠ pk % dk := fun heq => hdiag (beq_iff_eq.mpr heq)
      have hs_eq : listSum RS.ring.toCommRingSpec (grp.map (fun p => RS.toVal p.2)) = RS.ring.zero := by
        rw [← foldl_zero_sum, ← RS.toVal_zero]; exact RS.rEq_sound _ _ h1
      have ⟨ihSum, ihCov, ihRange⟩ := ih r0 hrest_bound hrest_asc h2
      refine ⟨?_, ?_, ?_⟩
      · intro pk' grp' hmem
        cases hmem with
        | head => rw [if_neg hne]; exact hs_eq
        | tail _ hm => exact ihSum pk' grp' hm
      · intro q hq1 hq2
        obtain ⟨g', hg'⟩ := ihCov q hq1 hq2
        exact ⟨g', List.Mem.tail _ hg'⟩
      · intro b' hb' hdb
        cases hb' with
        | head => exact absurd hdb hne
        | tail _ hm => exact ihRange b' hm hdb

def checkCutSparse {E α : Type} (RS : RawStarSpec E α) (d : Nat) (dk : Nat) (dNorm : E)
    (entries : List (List Nat × E)) (mask : List Bool) : Bool :=
  let mapped := entries.map (fun e => let sp := splitIdxList d mask e.1; (sp.2, sp.1, e.2))
  let cSorted := sortBy Prod.fst mapped
  match groupByStrictAux Prod.fst cSorted with
  | none => false
  | some cBuckets =>
    let rawPairs := cBuckets.flatMap (fun (_, grp) =>
      grp.flatMap (fun (_, r1, v1) =>
        grp.map (fun (_, r2, v2) => (r1 * dk + r2, RS.rMul v1 (RS.rStar v2)))))
    let gSorted := sortBy Prod.fst rawPairs
    match groupByStrictAux Prod.fst gSorted with
    | none => false
    | some gBuckets => checkGramBuckets RS dk dNorm 0 gBuckets

def cutMatrix {α : Type} (n d : Nat) (hd : 1 ≤ d)
    (ψ : (Fin n → Fin d) → α)
    (mask : List Bool) (hm : mask.length = n) :
    Fin (d ^ countTrue mask) → Fin (d ^ countFalseList mask) → α :=
  fun r c =>
    let xs := mergeIdxList d mask r.val c.val
    ψ (listToFinIdx n d xs (by rw [mergeIdxList_len, hm]) (mergeIdxList_allLt hd mask r.val c.val))

def evalTensorEntries {E α : Type} (RS : RawStarSpec E α) (n d : Nat)
    (entries : List (List Nat × E)) (x : Fin n → Fin d) : α :=
  listSum RS.ring.toCommRingSpec
    (entries.map (fun e => if finIdxToList x == e.1 then RS.toVal e.2 else RS.ring.zero))

def IsExactTensorAme {α : Type} (HR : HermitianRingSpec α) (n d : Nat) (hd : 1 ≤ d)
    (ψ : (Fin n → Fin d) → α) (normConst : α) : Prop :=
  (∃ invD : α, HR.mul normConst invD = HR.one) ∧
  ∀ (A : Fin n → Bool),
    countTrue (finToList A) = n / 2 →
    ∀ (r1 r2 : Fin (d ^ countTrue (finToList A))),
      HR.finSum (d ^ countFalseList (finToList A))
        (fun c => HR.mul (cutMatrix n d hd ψ (finToList A) (finToList_length A) r1 c)
                         (HR.star (cutMatrix n d hd ψ (finToList A) (finToList_length A) r2 c))) =
      if r1.val = r2.val then normConst else HR.zero

theorem isExactTensorAme_map {α β : Type}
    {HA : HermitianRingSpec α} {HB : HermitianRingSpec β}
    (φ : StarRingHom HA HB) {n d : Nat} {hd : 1 ≤ d}
    {ψ : (Fin n → Fin d) → α} {normConst : α}
    (hAme : IsExactTensorAme HA n d hd ψ normConst) :
    IsExactTensorAme HB n d hd (fun x => φ.toFun (ψ x)) (φ.toFun normConst) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨invD, hinv⟩ := hAme.1
    refine ⟨φ.toFun invD, ?_⟩
    rw [← φ.map_mul, hinv, φ.map_one]
  · intro A hA r1 r2
    have hcut := hAme.2 A hA r1 r2
    have hmapped := congrArg φ.toFun hcut
    rw [φ.map_finSum] at hmapped
    have hL : HB.finSum (d ^ countFalseList (finToList A)) (fun c =>
        φ.toFun (HA.mul (cutMatrix n d hd ψ (finToList A) (finToList_length A) r1 c)
                        (HA.star (cutMatrix n d hd ψ (finToList A) (finToList_length A) r2 c)))) =
        HB.finSum (d ^ countFalseList (finToList A)) (fun c =>
          HB.mul (cutMatrix n d hd (fun x => φ.toFun (ψ x)) (finToList A) (finToList_length A) r1 c)
                 (HB.star (cutMatrix n d hd (fun x => φ.toFun (ψ x)) (finToList A) (finToList_length A) r2 c))) := by
      apply HB.finSum_ext; intro c
      rw [φ.map_mul, φ.map_star]; rfl
    rw [hL] at hmapped
    by_cases heq : r1.val = r2.val
    · rw [if_pos heq] at hmapped ⊢; exact hmapped
    · rw [if_neg heq] at hmapped ⊢; exact hmapped.trans φ.map_zero

theorem finSum_zero_local {β : Type} (R : CommRingSpec β) (m : Nat) :
    R.finSum m (fun _ => R.zero) = R.zero := by
  induction m with
  | zero => rfl
  | succ k ih => dsimp only [CommRingSpec.finSum]; rw [ih, R.add_zero]

theorem pow_pos_of_pos {d : Nat} (hd : 1 ≤ d) (k : Nat) : 1 ≤ d ^ k := by
  induction k with
  | zero => simp only [Nat.pow_zero]; omega
  | succ k ih => rw [Nat.pow_succ']; exact Nat.mul_pos hd ih

theorem finSum_listSum_swap {α β : Type} (R : CommRingSpec β) (m : Nat)
    (xs : List α) (f : α → Fin m → β) :
    R.finSum m (fun c => listSum R (xs.map (fun x => f x c))) =
      listSum R (xs.map (fun x => R.finSum m (fun c => f x c))) := by
  induction xs with
  | nil =>
    dsimp only [List.map_nil, listSum]
    exact finSum_zero_local R m
  | cons x xs ih =>
    dsimp only [List.map_cons, listSum]
    rw [R.finSum_add, ih]

theorem cutMatrix_evalTensorEntries {E α : Type} (RS : RawStarSpec E α)
    (n d : Nat) (hd : 1 ≤ d) (entries : List (List Nat × E))
    (hEnt : ∀ e ∈ entries, e.1.length = n ∧ allLt d e.1 = true)
    (mask : List Bool) (hmLen : mask.length = n)
    (r : Fin (d ^ countTrue mask)) (c : Fin (d ^ countFalseList mask)) :
    cutMatrix n d hd (evalTensorEntries RS n d entries) mask hmLen r c =
      listSum RS.ring.toCommRingSpec
        ((entries.map (fun e => let sp := splitIdxList d mask e.1; (sp.2, sp.1, e.2))).map
          (fun p => if p.1 == c.val && p.2.1 == r.val then RS.toVal p.2.2 else RS.ring.zero)) := by
  dsimp only [cutMatrix, evalTensorEntries]
  rw [finIdxToList_listToFinIdx]
  induction entries with
  | nil => rfl
  | cons e es ih =>
    dsimp only [List.map_cons, listSum]
    congr 1
    · have he := hEnt e (List.Mem.head _)
      by_cases hme : mergeIdxList d mask r.val c.val = e.1
      · have hsp : splitIdxList d mask e.1 = (r.val, c.val) := by
          rw [← hme]; exact split_merge_eq hd mask r.val c.val r.isLt c.isLt
        have h1 : (mergeIdxList d mask r.val c.val == e.1) = true := beq_iff_eq.mpr hme
        have h2 : ((splitIdxList d mask e.1).2 == c.val && (splitIdxList d mask e.1).1 == r.val) = true := by
          rw [hsp, beq_self_eq_true, beq_self_eq_true]; rfl
        simp only [h1, h2, ↓reduceIte]
      · have hsp : ¬ ((splitIdxList d mask e.1).2 = c.val ∧ (splitIdxList d mask e.1).1 = r.val) := by
          intro ⟨hc', hr'⟩
          apply hme
          have hms := merge_split_eq hd mask e.1 (he.1.trans hmLen.symm) he.2
          rw [hr', hc'] at hms; exact hms
        have h1 : (mergeIdxList d mask r.val c.val == e.1) = false := beq_false_of_ne hme
        have h2 : ((splitIdxList d mask e.1).2 == c.val && (splitIdxList d mask e.1).1 == r.val) = false := by
          cases hcb : (splitIdxList d mask e.1).2 == c.val with
          | false => rfl
          | true =>
            cases hrb : (splitIdxList d mask e.1).1 == r.val with
            | false => rfl
            | true => exact False.elim (hsp ⟨beq_iff_eq.mp hcb, beq_iff_eq.mp hrb⟩)
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    · exact ih (fun e' he' => hEnt e' (List.Mem.tail _ he'))

theorem finSum_match_pair {α : Type} (HR : HermitianRingSpec α) (m : Nat)
    (c1 c2 : Nat) (hc1 : c1 < m) (b1 b2 : Bool) (v1 v2 : α) :
    HR.finSum m (fun c : Fin m =>
      HR.mul (if (c1 == c.val) && b1 then v1 else HR.zero)
             (if (c2 == c.val) && b2 then v2 else HR.zero)) =
    if (c1 == c2) && b1 && b2 then HR.mul v1 v2 else HR.zero := by
  by_cases hcond : ((c1 == c2) && b1 && b2) = true
  · rw [hcond, if_pos rfl]
    have hc12 : c1 = c2 := beq_iff_eq.mp (boolAndL' (boolAndL' hcond))
    have hb1 : b1 = true := boolAndR' (boolAndL' hcond)
    have hb2 : b2 = true := boolAndR' hcond
    apply HR.finSum_single ⟨c1, hc1⟩ (HR.mul v1 v2)
    · have hcc1 : (c1 == c1) = true := beq_self_eq_true c1
      have hcc2 : (c2 == c1) = true := beq_iff_eq.mpr hc12.symm
      simp only [hcc1, hcc2, hb1, hb2, Bool.true_and, ↓reduceIte]
    · intro c hne
      have hval : c1 ≠ c.val := fun h => hne (Fin.ext h.symm)
      have hcf : (c1 == c.val) = false := beq_false_of_ne hval
      simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, HR.zero_mul]
  · have hcondF : ((c1 == c2) && b1 && b2) = false := Bool.eq_false_iff.mpr hcond
    rw [hcondF, if_neg (fun h => Bool.noConfusion h)]
    have hz : ∀ c : Fin m, HR.mul (if (c1 == c.val) && b1 then v1 else HR.zero)
        (if (c2 == c.val) && b2 then v2 else HR.zero) = HR.zero := by
      intro c
      by_cases h1 : ((c1 == c.val) && b1) = true
      · have h2 : ((c2 == c.val) && b2) = false := by
          cases hc2v : (c2 == c.val) && b2 with
          | false => rfl
          | true =>
            have eq1 : c1 = c.val := beq_iff_eq.mp (boolAndL' h1)
            have eq2 : c2 = c.val := beq_iff_eq.mp (boolAndL' hc2v)
            have b1t : b1 = true := boolAndR' h1
            have b2t : b2 = true := boolAndR' hc2v
            have hc12 : (c1 == c2) = true := beq_iff_eq.mpr (eq1.trans eq2.symm)
            rw [hc12, b1t, b2t] at hcondF
            exact Bool.noConfusion hcondF
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, HR.mul_zero]
      · have h1f : ((c1 == c.val) && b1) = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte, HR.zero_mul]
    calc HR.finSum m _ = HR.finSum m (fun _ => HR.zero) := by apply HR.finSum_ext; intro c; exact hz c
      _ = HR.zero := finSum_zero_local HR.toCommRingSpec m

theorem div_pair_key {a b dk : Nat} (hdk : 0 < dk) (hb : b < dk) : (a * dk + b) / dk = a := by
  rw [Nat.add_comm (a * dk) b, Nat.mul_comm a dk, Nat.add_mul_div_left _ _ hdk, Nat.div_eq_of_lt hb, Nat.zero_add]

theorem mod_pair_key {a b dk : Nat} (_hdk : 0 < dk) (hb : b < dk) : (a * dk + b) % dk = b := by
  rw [Nat.add_comm (a * dk) b, Nat.mul_comm a dk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

theorem pair_key_eq_iff {dk r1 r2 r1' r2' : Nat} (_hr1' : r1' < dk) (hr2' : r2' < dk)
    (_hr1 : r1 < dk) (hr2 : r2 < dk) :
    ((r1' * dk + r2' == r1 * dk + r2) = ((r1' == r1) && (r2' == r2))) := by
  by_cases h1 : (r1' == r1) = true <;> by_cases h2 : (r2' == r2) = true
  · have e1 : r1' = r1 := beq_iff_eq.mp h1
    have e2 : r2' = r2 := beq_iff_eq.mp h2
    rw [e1, e2, beq_self_eq_true, beq_self_eq_true, beq_self_eq_true]; rfl
  · have e1 : r1' = r1 := beq_iff_eq.mp h1
    have h2f : (r2' == r2) = false := Bool.eq_false_iff.mpr h2
    have ne2 : r2' ≠ r2 := fun h => h2 (beq_iff_eq.mpr h)
    rw [e1, h2f, Bool.and_false]
    exact beq_false_of_ne (by omega)
  · have h1f : (r1' == r1) = false := Bool.eq_false_iff.mpr h1
    have ne1 : r1' ≠ r1 := fun h => h1 (beq_iff_eq.mpr h)
    rw [h1f, Bool.false_and]
    apply beq_false_of_ne
    intro heq
    have hd : (r1' * dk + r2') / dk = (r1 * dk + r2) / dk := congrArg (· / dk) heq
    have hdk : 0 < dk := by omega
    rw [div_pair_key hdk hr2', div_pair_key hdk hr2] at hd
    exact ne1 hd
  · have h1f : (r1' == r1) = false := Bool.eq_false_iff.mpr h1
    have ne1 : r1' ≠ r1 := fun h => h1 (beq_iff_eq.mpr h)
    rw [h1f, Bool.false_and]
    apply beq_false_of_ne
    intro heq
    have hd : (r1' * dk + r2') / dk = (r1 * dk + r2) / dk := congrArg (· / dk) heq
    have hdk : 0 < dk := by omega
    rw [div_pair_key hdk hr2', div_pair_key hdk hr2] at hd
    exact ne1 hd

theorem checkCutSparse_sound {E α : Type} (RS : RawStarSpec E α)
    (n d : Nat) (hd : 1 ≤ d) (dNorm : E) (entries : List (List Nat × E))
    (hEnt : ∀ e ∈ entries, e.1.length = n ∧ allLt d e.1 = true)
    (mask : List Bool) (hmLen : mask.length = n) (hmCnt : countTrue mask = n / 2)
    (hChk : checkCutSparse RS d (d ^ (n / 2)) dNorm entries mask = true) :
    ∀ (r1 r2 : Fin (d ^ countTrue mask)),
      RS.ring.finSum (d ^ countFalseList mask)
        (fun c => RS.ring.mul (cutMatrix n d hd (evalTensorEntries RS n d entries) mask hmLen r1 c)
                              (RS.ring.star (cutMatrix n d hd (evalTensorEntries RS n d entries) mask hmLen r2 c))) =
      if r1.val = r2.val then RS.toVal dNorm else RS.ring.zero := by
  let R := RS.ring.toCommRingSpec
  let dk := d ^ (n / 2)
  have hdk : 1 ≤ dk := pow_pos_of_pos hd (n / 2)
  let mapped := entries.map (fun e => let sp := splitIdxList d mask e.1; (sp.2, sp.1, e.2))
  let cSorted := sortBy Prod.fst mapped
  dsimp only [checkCutSparse] at hChk
  cases hcGrp : groupByStrictAux Prod.fst cSorted with
  | none =>
    change (match groupByStrictAux Prod.fst (sortBy Prod.fst (entries.map (fun e => let sp := splitIdxList d mask e.1; (sp.2, sp.1, e.2)))) with | none => false | some _ => _) = true at hChk
    rw [hcGrp] at hChk
    cases hChk
  | some cBuckets =>
    have hChk' : (let rawPairs := cBuckets.flatMap (fun (_, grp) =>
        grp.flatMap (fun (_, r1, v1) => grp.map (fun (_, r2, v2) => (r1 * dk + r2, RS.rMul v1 (RS.rStar v2)))));
        match groupByStrictAux Prod.fst (sortBy Prod.fst rawPairs) with
        | none => false
        | some gBuckets => checkGramBuckets RS dk dNorm 0 gBuckets) = true := by
      dsimp only
      change (match groupByStrictAux Prod.fst (sortBy Prod.fst (entries.map (fun e => let sp := splitIdxList d mask e.1; (sp.2, sp.1, e.2)))) with | none => false | some _ => _) = true at hChk
      rw [hcGrp] at hChk
      exact hChk
    let rawPairs := cBuckets.flatMap (fun (_, grp) =>
      grp.flatMap (fun (_, r1, v1) => grp.map (fun (_, r2, v2) => (r1 * dk + r2, RS.rMul v1 (RS.rStar v2)))))
    cases hgGrp : groupByStrictAux Prod.fst (sortBy Prod.fst rawPairs) with
    | none =>
      dsimp only at hChk'
      change (match groupByStrictAux Prod.fst (sortBy Prod.fst rawPairs) with | none => false | some _ => _) = true at hChk'
      rw [hgGrp] at hChk'
      cases hChk'
    | some gBuckets =>
      dsimp only at hChk'
      change (match groupByStrictAux Prod.fst (sortBy Prod.fst rawPairs) with | none => false | some _ => _) = true at hChk'
      rw [hgGrp] at hChk'
      have ⟨hcFlat, hcKeys, hcAsc, hcNe⟩ := groupByStrictAux_spec Prod.fst cSorted cBuckets hcGrp
      have ⟨hgFlat, hgKeys, hgAsc, hgNe⟩ := groupByStrictAux_spec Prod.fst (sortBy Prod.fst rawPairs) gBuckets hgGrp
      have hmBound : ∀ p ∈ mapped, p.2.1 < dk ∧ p.1 < d ^ countFalseList mask := by
        intro p hp
        obtain ⟨e, he, hpeq⟩ := List.mem_map.mp hp
        have ⟨he1, he2⟩ := hEnt e he
        have hlt := splitIdxList_lt hd mask e.1 (he1.trans hmLen.symm) he2
        rw [← hpeq]
        refine ⟨?_, hlt.2⟩
        dsimp only [dk]; rw [← hmCnt]; exact hlt.1
      have hcbBound : ∀ b ∈ cBuckets, ∀ p ∈ b.2, p.2.1 < dk ∧ p.1 < d ^ countFalseList mask := by
        intro b hb p hp
        have hpc : p ∈ cSorted := by
          rw [← hcFlat]
          exact List.mem_flatMap.mpr ⟨b, hb, hp⟩
        exact hmBound p (mem_sortBy Prod.fst mapped hpc)
      have hrpBound : ∀ q ∈ rawPairs, q.1 < dk * dk := by
        intro q hq
        dsimp only [rawPairs] at hq
        obtain ⟨b, hb, hq1⟩ := List.mem_flatMap.mp hq
        obtain ⟨p1, hp1, hq2⟩ := List.mem_flatMap.mp hq1
        obtain ⟨p2, hp2, hqeq⟩ := List.mem_map.mp hq2
        have hb1 := (hcbBound b hb p1 hp1).1
        have hb2 := (hcbBound b hb p2 hp2).1
        rw [← hqeq]
        dsimp only
        have hle1 : p1.2.1 + 1 ≤ dk := hb1
        have hmul : (p1.2.1 + 1) * dk ≤ dk * dk := Nat.mul_le_mul_right dk hle1
        rw [Nat.add_mul, Nat.one_mul] at hmul
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb2 _) hmul
      have hgbBound : ∀ b ∈ gBuckets, b.1 < dk * dk := by
        intro b hb
        have hbne := hgNe b hb
        cases hlst : b.2 with
        | nil => exact absurd hlst hbne
        | cons q _ =>
          have hqmem : q ∈ b.2 := by rw [hlst]; exact List.Mem.head _
          have hqk : q.1 = b.1 := hgKeys b hb q hqmem
          have hqgs : q ∈ sortBy Prod.fst rawPairs := by
            rw [← hgFlat]; exact List.mem_flatMap.mpr ⟨b, hb, hqmem⟩
          rw [← hqk]
          exact hrpBound q (mem_sortBy Prod.fst rawPairs hqgs)
      have ⟨hgSum, hgCov, _⟩ := checkGramBuckets_sound RS dk hdk dNorm 0 gBuckets hgbBound hgAsc hChk'
      intro r1 r2
      have hr1_dk : r1.val < dk := by dsimp only [dk]; rw [← hmCnt]; exact r1.isLt
      have hr2_dk : r2.val < dk := by dsimp only [dk]; rw [← hmCnt]; exact r2.isLt
      have step1 :
          RS.ring.finSum (d ^ countFalseList mask)
            (fun c => RS.ring.mul (cutMatrix n d hd (evalTensorEntries RS n d entries) mask hmLen r1 c)
                                  (RS.ring.star (cutMatrix n d hd (evalTensorEntries RS n d entries) mask hmLen r2 c))) =
          listSum R (mapped.map (fun p1 => listSum R (mapped.map (fun p2 =>
            if p1.1 == p2.1 && p1.2.1 == r1.val && p2.2.1 == r2.val then
              R.mul (RS.toVal p1.2.2) (RS.ring.star (RS.toVal p2.2.2))
            else R.zero)))) := by
        have hfext : RS.ring.finSum (d ^ countFalseList mask)
            (fun c => RS.ring.mul (cutMatrix n d hd (evalTensorEntries RS n d entries) mask hmLen r1 c)
                                  (RS.ring.star (cutMatrix n d hd (evalTensorEntries RS n d entries) mask hmLen r2 c))) =
            RS.ring.finSum (d ^ countFalseList mask) (fun c =>
              listSum R (mapped.map (fun p1 =>
                listSum R (mapped.map (fun p2 =>
                  R.mul (if p1.1 == c.val && p1.2.1 == r1.val then RS.toVal p1.2.2 else R.zero)
                        (if p2.1 == c.val && p2.2.1 == r2.val then RS.ring.star (RS.toVal p2.2.2) else R.zero)))))) := by
          apply RS.ring.finSum_ext; intro c
          rw [cutMatrix_evalTensorEntries RS n d hd entries hEnt,
              cutMatrix_evalTensorEntries RS n d hd entries hEnt, star_listSum]
          have hstar2 : listSum R (mapped.map (fun p2 =>
              RS.ring.star (if (p2.1 == c.val && p2.2.1 == r2.val) = true then RS.toVal p2.2.2 else R.zero))) =
              listSum R (mapped.map (fun p2 =>
                if (p2.1 == c.val && p2.2.1 == r2.val) = true then RS.ring.star (RS.toVal p2.2.2) else R.zero)) := by
            apply listSum_ext_map; intro p2 _
            by_cases hb : (p2.1 == c.val && p2.2.1 == r2.val) = true
            · simp only [hb, ↓reduceIte]
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact RS.ring.star_zero
          rw [hstar2]
          change R.mul (listSum R (mapped.map (fun p => if (p.1 == c.val && p.2.1 == r1.val) = true then RS.toVal p.2.2 else R.zero)))
                       (listSum R (mapped.map (fun p2 => if (p2.1 == c.val && p2.2.1 == r2.val) = true then RS.ring.star (RS.toVal p2.2.2) else R.zero))) = _
          rw [← listSum_mul_right]
          apply listSum_ext_map; intro p1 _
          rw [← listSum_mul_left]
        rw [hfext, finSum_listSum_swap]
        apply listSum_ext_map; intro p1 hp1
        rw [finSum_listSum_swap]
        apply listSum_ext_map; intro p2 _
        exact finSum_match_pair RS.ring (d ^ countFalseList mask)
          p1.1 p2.1 (hmBound p1 hp1).2 (p1.2.1 == r1.val) (p2.2.1 == r2.val)
          (RS.toVal p1.2.2) (RS.ring.star (RS.toVal p2.2.2))
      have step2 :
          listSum R (mapped.map (fun p1 => listSum R (mapped.map (fun p2 =>
            if p1.1 == p2.1 && p1.2.1 == r1.val && p2.2.1 == r2.val then
              R.mul (RS.toVal p1.2.2) (RS.ring.star (RS.toVal p2.2.2))
            else R.zero)))) =
          listSum R (rawPairs.map (fun q => if q.1 == r1.val * dk + r2.val then RS.toVal q.2 else R.zero)) := by
        rw [← listSum_sortBy R _ Prod.fst mapped]
        change listSum R (cSorted.map _) = _
        rw [← hcFlat, listSum_flatMap]
        dsimp only [rawPairs]
        rw [listSum_flatMap]
        apply listSum_ext_map; intro b hb
        rw [listSum_flatMap]
        apply listSum_ext_map; intro p1 hp1
        have hp1k : p1.1 = b.1 := hcKeys b hb p1 hp1
        rw [← listSum_sortBy R _ Prod.fst mapped]
        change listSum R (cSorted.map _) = _
        rw [← hcFlat, listSum_flatMap]
        have heqInner :
            listSum R (cBuckets.map (fun b' => listSum R (b'.2.map (fun p2 =>
              if p1.1 == p2.1 && p1.2.1 == r1.val && p2.2.1 == r2.val then
                R.mul (RS.toVal p1.2.2) (RS.ring.star (RS.toVal p2.2.2))
              else R.zero)))) =
            listSum R (cBuckets.map (fun b' => listSum R (b'.2.map (fun p2 =>
              if p2.1 == b.1 then
                (if p1.2.1 == r1.val && p2.2.1 == r2.val then
                  R.mul (RS.toVal p1.2.2) (RS.ring.star (RS.toVal p2.2.2))
                else R.zero)
              else R.zero)))) := by
          apply listSum_ext_map; intro b' _
          apply listSum_ext_map; intro p2 _
          rw [hp1k]
          by_cases h1 : (p2.1 == b.1) = true
          · have e : b.1 = p2.1 := (beq_iff_eq.mp h1).symm
            have h1' : (b.1 == p2.1) = true := beq_iff_eq.mpr e
            rw [h1, h1', if_pos rfl]; simp only [Bool.true_and]
          · have h1f : (p2.1 == b.1) = false := Bool.eq_false_iff.mpr h1
            have neq : b.1 ≠ p2.1 := fun he => h1 (beq_iff_eq.mpr he.symm)
            have h1f' : (b.1 == p2.1) = false := beq_false_of_ne neq
            rw [h1f, h1f', if_neg (fun h => Bool.noConfusion h)]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [heqInner, bucket_filter_sum R Prod.fst cBuckets hcKeys hcAsc b.1 b.2 hb]
        rw [List.map_map]
        apply listSum_ext_map; intro p2 hp2
        dsimp only [Function.comp_def]
        have hr1' := (hcbBound b hb p1 hp1).1
        have hr2' := (hcbBound b hb p2 hp2).1
        rw [pair_key_eq_iff hr1' hr2' hr1_dk hr2_dk, RS.toVal_mul, RS.toVal_star]
      have step3 :
          listSum R (rawPairs.map (fun q => if q.1 == r1.val * dk + r2.val then RS.toVal q.2 else R.zero)) =
          if r1.val = r2.val then RS.toVal dNorm else RS.ring.zero := by
        rw [← listSum_sortBy R _ Prod.fst rawPairs, ← hgFlat, listSum_flatMap]
        by_cases heq : r1.val = r2.val
        · rw [if_pos heq]
          obtain ⟨pgrp, hpgrp⟩ := hgCov r1.val (Nat.zero_le _) hr1_dk
          have hmem : (r1.val * dk + r2.val, pgrp) ∈ gBuckets := by rw [← heq]; exact hpgrp
          rw [bucket_filter_sum R Prod.fst gBuckets hgKeys hgAsc (r1.val * dk + r2.val) pgrp hmem]
          have hpk : (r1.val * dk + r2.val) / dk = (r1.val * dk + r2.val) % dk := by
            rw [← heq]
            have h0lt : 0 < dk := hdk
            rw [div_pair_key h0lt hr1_dk, mod_pair_key h0lt hr1_dk]
          have hs := hgSum (r1.val * dk + r2.val) pgrp hmem
          rw [if_pos hpk] at hs
          exact hs
        · rw [if_neg heq]
          have hpk_ne : (r1.val * dk + r2.val) / dk ≠ (r1.val * dk + r2.val) % dk := by
            have h0lt : 0 < dk := hdk
            rw [div_pair_key h0lt hr2_dk, mod_pair_key h0lt hr2_dk]
            exact heq
          by_cases hex : ∃ pgrp, (r1.val * dk + r2.val, pgrp) ∈ gBuckets
          · obtain ⟨pgrp, hpgrp⟩ := hex
            rw [bucket_filter_sum R Prod.fst gBuckets hgKeys hgAsc (r1.val * dk + r2.val) pgrp hpgrp]
            have hs := hgSum (r1.val * dk + r2.val) pgrp hpgrp
            rw [if_neg hpk_ne] at hs
            exact hs
          · have hnone : ∀ pgrp, (r1.val * dk + r2.val, pgrp) ∉ gBuckets := fun g hg => hex ⟨g, hg⟩
            exact bucket_filter_absent R Prod.fst gBuckets hgKeys (r1.val * dk + r2.val) hnone _
      exact step1.trans (step2.trans step3)

def isStrictlyIncNat : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyIncNat (b :: rest)

def checkTensorEntries {E : Type} (n d : Nat)
    (entries : List (List Nat × E)) : Bool :=
  allListBool entries (fun e => (e.1.length == n) && allLt d e.1) &&
  isStrictlyIncNat ((sortBy (fun e => encodeIdxList d e.1) entries).map (fun e => encodeIdxList d e.1))

def checkExactTensorAux {E α : Type} (RS : RawStarSpec E α) (n d : Nat) (dNorm : E)
    (entries : List (List Nat × E)) : Bool :=
  decide (1 ≤ d) &&
  checkTensorEntries n d entries &&
  allListBool (combBoolLists n (n / 2)) (checkCutSparse RS d (d ^ (n / 2)) dNorm entries)

theorem checkExactTensorAux_sound {E α : Type} (RS : RawStarSpec E α) (n d : Nat) (dNorm : E)
    (entries : List (List Nat × E))
    (hInv : ∃ invD : α, RS.ring.mul (RS.toVal dNorm) invD = RS.ring.one)
    (hChk : checkExactTensorAux RS n d dNorm entries = true) :
    ∃ hd : 1 ≤ d, IsExactTensorAme RS.ring n d hd (evalTensorEntries RS n d entries) (RS.toVal dNorm) := by
  dsimp only [checkExactTensorAux] at hChk
  have hd : 1 ≤ d := of_decide_eq_true (boolAndL' (boolAndL' hChk))
  have hcEnt : checkTensorEntries n d entries = true := boolAndR' (boolAndL' hChk)
  have hcCuts : allListBool (combBoolLists n (n / 2))
      (checkCutSparse RS d (d ^ (n / 2)) dNorm entries) = true := boolAndR' hChk
  have hEnt : ∀ e ∈ entries, e.1.length = n ∧ allLt d e.1 = true := by
    intro e he
    dsimp only [checkTensorEntries] at hcEnt
    have ha := allListBool_sound (boolAndL' hcEnt) e he
    exact ⟨beq_iff_eq.mp (boolAndL' ha), boolAndR' ha⟩
  refine ⟨hd, hInv, ?_⟩
  intro A hA
  have hMem : finToList A ∈ combBoolLists n (n / 2) :=
    combBoolLists_complete n (n / 2) (finToList A) (finToList_length A) hA
  have hCut : checkCutSparse RS d (d ^ (n / 2)) dNorm entries (finToList A) = true :=
    allListBool_sound hcCuts (finToList A) hMem
  exact checkCutSparse_sound RS n d hd dNorm entries hEnt (finToList A) (finToList_length A) hA hCut

def checkExactTensorNf (n d : Nat) (minPoly : List RawRat) (conjPoly? : Option (List RawRat))
    (dNorm : RawRat) (entries : List (List Nat × List RawRat)) : Bool :=
  if hOk : checkNfField minPoly conjPoly? = true then
    RawRat.posBool dNorm &&
    checkExactTensorAux (nfRawStarSpec minPoly conjPoly? hOk) n d [dNorm] entries
  else false

theorem checkExactTensorNf_sound (n d : Nat) (minPoly : List RawRat) (conjPoly? : Option (List RawRat))
    (dNorm : RawRat) (entries : List (List Nat × List RawRat))
    (hCert : checkExactTensorNf n d minPoly conjPoly? dNorm entries = true) :
    ∃ (hOk : checkNfField minPoly conjPoly? = true) (hd : 1 ≤ d),
      let RS := nfRawStarSpec minPoly conjPoly? hOk
      IsExactTensorAme RS.ring n d hd (evalTensorEntries RS n d entries) (RS.toVal [dNorm]) := by
  by_cases hOk : checkNfField minPoly conjPoly? = true
  · dsimp only [checkExactTensorNf] at hCert
    rw [dif_pos hOk] at hCert
    have hPos : RawRat.posBool dNorm = true := boolAndL' hCert
    have hcAux : checkExactTensorAux (nfRawStarSpec minPoly conjPoly? hOk) n d [dNorm] entries = true :=
      boolAndR' hCert
    have hQPos := RatQ.posBool_sound hPos
    have hQNe : RatQ.mk dNorm ≠ QSpec.zero := (QSpec.pos_iff (RatQ.mk dNorm)).mp hQPos |>.2
    let deg := minPoly.length - 1
    let RS := nfRawStarSpec minPoly conjPoly? hOk
    have hInv : ∃ invD : VecQ deg, RS.ring.mul (RS.toVal [dNorm]) invD = RS.ring.one := by
      have hLen : 2 ≤ minPoly.length := by
        dsimp only [checkNfField] at hOk
        exact of_decide_eq_true (boolAndL' (boolAndL' hOk))
      have hd_deg : 1 ≤ deg := by dsimp only [deg]; omega
      let tRaw := (minPoly.take deg).map RawRat.neg
      let tQ := toVecQ deg tRaw
      have hEmbMul : ∀ q1 q2, RS.ring.mul (ratEmbVec deg q1) (ratEmbVec deg q2) = ratEmbVec deg (QSpec.mul q1 q2) := by
        intro q1 q2
        cases conjPoly? with
        | none => exact ((ratEmbVec_hom hd_deg tQ).map_mul q1 q2).symm
        | some _ => exact ((ratEmbVec_hom hd_deg tQ).map_mul q1 q2).symm
      have hOneEq : ratEmbVec deg QSpec.one = RS.ring.one := by
        cases conjPoly? <;> exact (ratEmbVec_hom hd_deg tQ).map_one
      have hToVal : RS.toVal [dNorm] = ratEmbVec deg (RatQ.mk dNorm) := by
        cases conjPoly? <;> exact toVecQ_singleton dNorm
      refine ⟨ratEmbVec deg (QSpec.inv (RatQ.mk dNorm)), ?_⟩
      rw [hToVal, hEmbMul, QSpec.mul_inv_cancel (RatQ.mk dNorm) hQNe, hOneEq]
    obtain ⟨hd, hAme⟩ := checkExactTensorAux_sound RS n d [dNorm] entries hInv hcAux
    exact ⟨hOk, hd, hAme⟩
  · dsimp only [checkExactTensorNf] at hCert
    rw [dif_neg hOk] at hCert
    cases hCert

def checkExactTensorComplexNf (n d : Nat) (minPoly : List RawRat) (conjPoly? : Option (List RawRat))
    (dNorm : RawRat) (entries : List (List Nat × (List RawRat × List RawRat))) : Bool :=
  if hOk : checkNfField minPoly conjPoly? = true then
    RawRat.posBool dNorm &&
    checkExactTensorAux (complexExtRawStarSpec (nfRawStarSpec minPoly conjPoly? hOk)) n d ([dNorm], []) entries
  else false

theorem checkExactTensorComplexNf_sound (n d : Nat) (minPoly : List RawRat)
    (conjPoly? : Option (List RawRat)) (dNorm : RawRat)
    (entries : List (List Nat × (List RawRat × List RawRat)))
    (hCert : checkExactTensorComplexNf n d minPoly conjPoly? dNorm entries = true) :
    ∃ (hOk : checkNfField minPoly conjPoly? = true) (hd : 1 ≤ d),
      let RS := complexExtRawStarSpec (nfRawStarSpec minPoly conjPoly? hOk)
      IsExactTensorAme RS.ring n d hd (evalTensorEntries RS n d entries) (RS.toVal ([dNorm], [])) := by
  by_cases hOk : checkNfField minPoly conjPoly? = true
  · dsimp only [checkExactTensorComplexNf] at hCert
    rw [dif_pos hOk] at hCert
    have hPos : RawRat.posBool dNorm = true := boolAndL' hCert
    let RS0 := nfRawStarSpec minPoly conjPoly? hOk
    let RS := complexExtRawStarSpec RS0
    have hcAux : checkExactTensorAux RS n d ([dNorm], []) entries = true := boolAndR' hCert
    have hQPos := RatQ.posBool_sound hPos
    have hQNe : RatQ.mk dNorm ≠ QSpec.zero := (QSpec.pos_iff (RatQ.mk dNorm)).mp hQPos |>.2
    let deg := minPoly.length - 1
    have hInv0 : ∃ invD : VecQ deg, RS0.ring.mul (RS0.toVal [dNorm]) invD = RS0.ring.one := by
      have hLen : 2 ≤ minPoly.length := by
        dsimp only [checkNfField] at hOk
        exact of_decide_eq_true (boolAndL' (boolAndL' hOk))
      have hd_deg : 1 ≤ deg := by dsimp only [deg]; omega
      let tRaw := (minPoly.take deg).map RawRat.neg
      let tQ := toVecQ deg tRaw
      have hEmbMul : ∀ q1 q2, RS0.ring.mul (ratEmbVec deg q1) (ratEmbVec deg q2) = ratEmbVec deg (QSpec.mul q1 q2) := by
        intro q1 q2
        cases conjPoly? <;> exact ((ratEmbVec_hom hd_deg tQ).map_mul q1 q2).symm
      have hOneEq : ratEmbVec deg QSpec.one = RS0.ring.one := by
        cases conjPoly? <;> exact (ratEmbVec_hom hd_deg tQ).map_one
      have hToVal : RS0.toVal [dNorm] = ratEmbVec deg (RatQ.mk dNorm) := by
        cases conjPoly? <;> exact toVecQ_singleton dNorm
      refine ⟨ratEmbVec deg (QSpec.inv (RatQ.mk dNorm)), ?_⟩
      rw [hToVal, hEmbMul, QSpec.mul_inv_cancel (RatQ.mk dNorm) hQNe, hOneEq]
    obtain ⟨invD0, hinv0⟩ := hInv0
    have hInv : ∃ invD : VecQ deg × VecQ deg, RS.ring.mul (RS.toVal ([dNorm], [])) invD = RS.ring.one := by
      refine ⟨(invD0, RS0.ring.zero), ?_⟩
      have hNil : toVecQ deg [] = zeroVecQ deg := funext fun j => by cases j.val <;> rfl
      have hzNil : RS0.toVal [] = RS0.ring.zero := by
        cases conjPoly? <;> exact hNil
      apply Prod.ext
      · change RS0.ring.sub (RS0.ring.mul (RS0.toVal [dNorm]) invD0) (RS0.ring.mul (RS0.toVal []) RS0.ring.zero) = RS0.ring.one
        rw [hinv0, RS0.ring.mul_zero]; dsimp only [CommRingSpec.sub]; rw [RS0.ring.neg_zero, RS0.ring.add_zero]
      · change RS0.ring.add (RS0.ring.mul (RS0.toVal [dNorm]) RS0.ring.zero) (RS0.ring.mul (RS0.toVal []) invD0) = RS0.ring.zero
        rw [RS0.ring.mul_zero, hzNil, RS0.ring.zero_mul, RS0.ring.zero_add]
    obtain ⟨hd, hAme⟩ := checkExactTensorAux_sound RS n d ([dNorm], []) entries hInv hcAux
    exact ⟨hOk, hd, hAme⟩
  · dsimp only [checkExactTensorComplexNf] at hCert
    rw [dif_neg hOk] at hCert
    cases hCert

def complexPairEvalHom {α β : Type} {HA : HermitianRingSpec α} {HB : HermitianRingSpec β}
    (φ : StarRingHom HA HB) (iB : β)
    (hiSq : HB.mul iB iB = HB.neg HB.one) (hiStar : HB.star iB = HB.neg iB) :
    StarRingHom (complexPairHermitianRingSpec HA) HB where
  toFun := fun p => HB.add (φ.toFun p.1) (HB.mul iB (φ.toFun p.2))
  map_zero := by
    dsimp only [complexPairHermitianRingSpec, complexPairCommRingSpec]
    rw [φ.map_zero, HB.mul_zero, HB.add_zero]
  map_one := by
    dsimp only [complexPairHermitianRingSpec, complexPairCommRingSpec]
    rw [φ.map_one, φ.map_zero, HB.mul_zero, HB.add_zero]
  map_add := fun a b => by
    dsimp only [complexPairHermitianRingSpec, complexPairCommRingSpec]
    rw [φ.map_add, φ.map_add, HB.left_distrib]
    rw [HB.add_assoc (φ.toFun a.1), HB.add_assoc (φ.toFun a.1)]
    congr 1
    rw [← HB.add_assoc (φ.toFun b.1), HB.add_comm (φ.toFun b.1), HB.add_assoc]
  map_mul := fun a b => by
    dsimp only [complexPairHermitianRingSpec, complexPairCommRingSpec, CommRingSpec.sub]
    rw [φ.map_add, φ.map_neg, φ.map_mul, φ.map_mul, φ.map_add, φ.map_mul, φ.map_mul]
    rw [HB.left_distrib, HB.left_distrib, HB.right_distrib, HB.right_distrib]
    have ht0 : HB.mul (φ.toFun a.1) (HB.mul iB (φ.toFun b.2)) =
        HB.mul iB (HB.mul (φ.toFun a.1) (φ.toFun b.2)) := by
      rw [← HB.mul_assoc, HB.mul_comm (φ.toFun a.1) iB, HB.mul_assoc]
    have ht1 : HB.mul (HB.mul iB (φ.toFun a.2)) (HB.mul iB (φ.toFun b.2)) =
        HB.neg (HB.mul (φ.toFun a.2) (φ.toFun b.2)) := by
      calc HB.mul (HB.mul iB (φ.toFun a.2)) (HB.mul iB (φ.toFun b.2))
        _ = HB.mul (φ.toFun a.2) (HB.mul iB (HB.mul iB (φ.toFun b.2))) := by
          rw [HB.mul_comm iB (φ.toFun a.2), HB.mul_assoc]
        _ = HB.mul (φ.toFun a.2) (HB.neg (φ.toFun b.2)) := by
          rw [← HB.mul_assoc iB iB, hiSq, HB.neg_mul, HB.one_mul]
        _ = HB.neg (HB.mul (φ.toFun a.2) (φ.toFun b.2)) := HB.mul_neg _ _
    have ht2 : HB.mul (HB.mul iB (φ.toFun a.2)) (φ.toFun b.1) =
        HB.mul iB (HB.mul (φ.toFun a.2) (φ.toFun b.1)) :=
      HB.mul_assoc iB (φ.toFun a.2) (φ.toFun b.1)
    rw [ht0, ht1, ht2]
    rw [HB.add_assoc (HB.mul (φ.toFun a.1) (φ.toFun b.1)),
        HB.add_assoc (HB.mul (φ.toFun a.1) (φ.toFun b.1))]
    congr 1
    rw [HB.add_comm (HB.neg (HB.mul (φ.toFun a.2) (φ.toFun b.2))) _,
        HB.add_assoc (HB.mul iB (HB.mul (φ.toFun a.1) (φ.toFun b.2))) _,
        ← HB.add_assoc (HB.mul iB (HB.mul (φ.toFun a.2) (φ.toFun b.1))) _,
        HB.add_comm (HB.mul iB (HB.mul (φ.toFun a.2) (φ.toFun b.1))) (HB.mul iB (HB.mul (φ.toFun a.1) (φ.toFun b.2))),
        HB.add_assoc]
  map_star := fun a => by
    dsimp only [complexPairHermitianRingSpec]
    rw [HB.star_add, HB.star_mul, hiStar, φ.map_star, φ.map_neg, φ.map_star]
    rw [HB.neg_mul, HB.mul_neg]

end AmeRecord


