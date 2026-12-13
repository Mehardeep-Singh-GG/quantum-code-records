import AmeRecord.FiniteField

namespace AmeRecord

/-!
# Hermitian Self-Dual MDS Codes & Formal Bridge to `AME(2k, q)` and `AME(2k-1, q)` (`AmeRecord.HsdMds`)

Zero-dependency Lean 4.16.0 formalization (zero Mathlib, zero `sorry`, zero custom `axiom`,
zero `native_decide`) of:
1. Exact Schur-complement two-sided inverse bordering (`schur_border_two_sided_inv`).
2. Jacobi-Unitary complementary minor duality (`jacobi_unitary_all_minors_left_nonsingular`):
   For `A` with `A A† = -I_k` and `A† A = -I_k`, invertibility of all square submatrices of size
   `1 ≤ s ≤ ⌊k / 2⌋` implies nonsingularity of ALL `(2k choose k) - 1` nonempty square submatrices
   of every size `1 ≤ r ≤ k`!
3. Formal Bridge Theorems (`hsd_mds_implies_ame_even` and `hsd_mds_implies_ame_odd`):
   Any Hermitian self-dual `[2k, k, k+1]_{q^2}` MDS matrix `A` constructs:
   - Pure Hermitian Quantum MDS Code `((2k, 1, k + 1))_q` (`StabilizerAME HF (2 * k)`), AND
   - Pure Hermitian Quantum MDS Code `((2k - 1, 1, k))_q` (`StabilizerAME HF (2 * k - 1)`).
4. Fast Half-Depth Certified Schur-Tree Kernel Verifier (`certify_hsd_mds_ame_pair`)
   operating strictly up to depth `r ≤ ⌊k / 2⌋` (`≤ 4` for `k ≤ 9`).
5. Certified Additive Binary-Graph (`𝔽_2`) Cut-Invertibility Verifier (`checkF2LeftInv`).
-/

abbrev Vec (F : Type) (n : Nat) := Fin n → F
abbrev Mat (F : Type) (m n : Nat) := Fin m → Fin n → F

/-! ## Matrix Operations & Two-Sided Invertibility -/

def matId {F : Type} (R : CommRingSpec F) (n : Nat) : Mat F n n :=
  fun i j => if i.val = j.val then R.one else R.zero

def matMul {F : Type} (R : CommRingSpec F) {l m n : Nat} (A : Mat F l m) (B : Mat F m n) : Mat F l n :=
  fun i k => R.finSum m (fun j => R.mul (A i j) (B j k))

def IsTwoSidedInv {F : Type} (R : CommRingSpec F) {r : Nat} (B M : Mat F r r) : Prop :=
  matMul R B M = matId R r ∧ matMul R M B = matId R r

theorem finSum_cast {F : Type} (R : CommRingSpec F) {a b : Nat} (hab : a = b) (f : Fin a → F) :
    R.finSum a f = R.finSum b (fun i => f ⟨i.val, hab ▸ i.isLt⟩) := by
  subst hab; rfl

theorem left_nonsingular_of_twoSidedInv {F : Type} (R : CommRingSpec F) {r : Nat}
    {B M : Mat F r r} (hinv : IsTwoSidedInv R B M)
    (u : Vec F r) (hu : ∀ j : Fin r, R.finSum r (fun i => R.mul (u i) (B i j)) = R.zero) :
    ∀ i : Fin r, u i = R.zero := by
  intro i0
  have h1 : R.finSum r (fun j => R.mul (R.finSum r (fun i => R.mul (u i) (B i j))) (M j i0)) = R.zero := by
    rw [R.finSum_ext (g := fun _ => R.zero)]
    · exact R.finSum_zero_fn r
    · intro j; rw [hu j, R.zero_mul]
  have h2 : R.finSum r (fun j => R.mul (R.finSum r (fun i => R.mul (u i) (B i j))) (M j i0)) = u i0 := by
    calc R.finSum r (fun j => R.mul (R.finSum r (fun i => R.mul (u i) (B i j))) (M j i0))
      _ = R.finSum r (fun j => R.finSum r (fun i => R.mul (R.mul (u i) (B i j)) (M j i0))) := by
        apply R.finSum_ext; intro j; exact R.finSum_mul_right r _ _
      _ = R.finSum r (fun i => R.finSum r (fun j => R.mul (u i) (R.mul (B i j) (M j i0)))) := by
        rw [R.finSum_swap]
        apply R.finSum_ext; intro i; apply R.finSum_ext; intro j
        exact R.mul_assoc _ _ _
      _ = R.finSum r (fun i => R.mul (u i) (matMul R B M i i0)) := by
        apply R.finSum_ext; intro i; exact (R.finSum_mul_left r _ _).symm
      _ = u i0 := by
        rw [hinv.1]
        apply R.finSum_single i0 (u i0)
        · simp only [matId, ↓reduceIte]; exact R.mul_one (u i0)
        · intro i hne
          have hval : i.val ≠ i0.val := fun h => hne (Fin.ext h)
          simp only [matId, hval, ↓reduceIte]
          exact R.mul_zero (u i)
  rw [← h2, h1]

theorem right_nonsingular_of_twoSidedInv {F : Type} (R : CommRingSpec F) {r : Nat}
    {B M : Mat F r r} (hinv : IsTwoSidedInv R B M)
    (v : Vec F r) (hv : ∀ i : Fin r, R.finSum r (fun j => R.mul (B i j) (v j)) = R.zero) :
    ∀ j : Fin r, v j = R.zero := by
  intro j0
  have h1 : R.finSum r (fun i => R.mul (M j0 i) (R.finSum r (fun j => R.mul (B i j) (v j)))) = R.zero := by
    rw [R.finSum_ext (g := fun _ => R.zero)]
    · exact R.finSum_zero_fn r
    · intro i; rw [hv i, R.mul_zero]
  have h2 : R.finSum r (fun i => R.mul (M j0 i) (R.finSum r (fun j => R.mul (B i j) (v j)))) = v j0 := by
    calc R.finSum r (fun i => R.mul (M j0 i) (R.finSum r (fun j => R.mul (B i j) (v j))))
      _ = R.finSum r (fun i => R.finSum r (fun j => R.mul (M j0 i) (R.mul (B i j) (v j)))) := by
        apply R.finSum_ext; intro i; exact R.finSum_mul_left r _ _
      _ = R.finSum r (fun j => R.finSum r (fun i => R.mul (R.mul (M j0 i) (B i j)) (v j))) := by
        rw [R.finSum_swap]
        apply R.finSum_ext; intro j; apply R.finSum_ext; intro i
        exact (R.mul_assoc _ _ _).symm
      _ = R.finSum r (fun j => R.mul (matMul R M B j0 j) (v j)) := by
        apply R.finSum_ext; intro j; exact (R.finSum_mul_right r _ _).symm
      _ = v j0 := by
        rw [hinv.2]
        apply R.finSum_single j0 (v j0)
        · simp only [matId, ↓reduceIte]; exact R.one_mul (v j0)
        · intro j hne
          have hval : j0.val ≠ j.val := fun h => hne (Fin.ext h.symm)
          simp only [matId, hval, ↓reduceIte]
          exact R.zero_mul (v j)
  rw [← h2, h1]

/-! ## Exact Schur-Complement Bordering Theorem -/

def borderMatrix {F : Type} {r : Nat} (B : Mat F r r) (u v : Vec F r) (a : F) :
    Mat F (r + 1) (r + 1) :=
  fun i j =>
    if hi : i.val < r then
      if hj : j.val < r then B ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else u ⟨i.val, hi⟩
    else
      if hj : j.val < r then v ⟨j.val, hj⟩
      else a

def schurBorderInv {F : Type} (FS : FieldSpec F) {r : Nat}
    (M : Mat F r r) (w y : Vec F r) (sinv : F) : Mat F (r + 1) (r + 1) :=
  let R := FS.toCommRingSpec
  let negSinv := R.neg sinv
  fun i j =>
    if hi : i.val < r then
      let wi := w ⟨i.val, hi⟩
      if hj : j.val < r then
        R.add (M ⟨i.val, hi⟩ ⟨j.val, hj⟩) (R.mul (R.mul sinv wi) (y ⟨j.val, hj⟩))
      else
        R.mul negSinv wi
    else
      if hj : j.val < r then
        R.mul negSinv (y ⟨j.val, hj⟩)
      else
        sinv

theorem schur_border_two_sided_inv {F : Type} (FS : FieldSpec F) {r : Nat}
    (B M : Mat F r r) (u v : Vec F r) (a : F)
    (hBM : IsTwoSidedInv FS.toCommRingSpec B M)
    (w y : Vec F r)
    (hw : ∀ i : Fin r, w i = FS.toCommRingSpec.finSum r (fun t => FS.toCommRingSpec.mul (M i t) (u t)))
    (hy : ∀ j : Fin r, y j = FS.toCommRingSpec.finSum r (fun t => FS.toCommRingSpec.mul (v t) (M t j)))
    (s : F)
    (hs_eq : s = FS.toCommRingSpec.sub a (FS.toCommRingSpec.finSum r (fun t => FS.toCommRingSpec.mul (v t) (w t))))
    (hs_nz : s ≠ FS.zero) :
    IsTwoSidedInv FS.toCommRingSpec (borderMatrix B u v a) (schurBorderInv FS M w y (FS.inv s)) := by
  let R := FS.toCommRingSpec
  let sinv := FS.inv s
  have hss : R.mul s sinv = R.one := FS.mul_inv_cancel s hs_nz
  have hss2 : R.mul sinv s = R.one := by rw [R.mul_comm, hss]
  have hBw : ∀ i : Fin r, R.finSum r (fun t => R.mul (B i t) (w t)) = u i := by
    intro i
    calc R.finSum r (fun t => R.mul (B i t) (w t))
      _ = R.finSum r (fun t => R.mul (B i t) (R.finSum r (fun l => R.mul (M t l) (u l)))) := by
        apply R.finSum_ext; intro t; rw [hw t]
      _ = R.finSum r (fun t => R.finSum r (fun l => R.mul (R.mul (B i t) (M t l)) (u l))) := by
        apply R.finSum_ext; intro t; rw [R.finSum_mul_left]
        apply R.finSum_ext; intro l; exact (R.mul_assoc _ _ _).symm
      _ = R.finSum r (fun l => R.mul (matMul R B M i l) (u l)) := by
        rw [R.finSum_swap]
        apply R.finSum_ext; intro l; exact (R.finSum_mul_right r _ _).symm
      _ = u i := by
        rw [hBM.1]
        apply R.finSum_single i (u i)
        · simp only [matId, ↓reduceIte]; exact R.one_mul (u i)
        · intro l hne
          have hval : i.val ≠ l.val := fun h => hne (Fin.ext h.symm)
          simp only [matId, hval, ↓reduceIte]; exact R.zero_mul (u l)
  have hyB : ∀ j : Fin r, R.finSum r (fun t => R.mul (y t) (B t j)) = v j := by
    intro j
    calc R.finSum r (fun t => R.mul (y t) (B t j))
      _ = R.finSum r (fun t => R.mul (R.finSum r (fun l => R.mul (v l) (M l t))) (B t j)) := by
        apply R.finSum_ext; intro t; rw [hy t]
      _ = R.finSum r (fun t => R.finSum r (fun l => R.mul (v l) (R.mul (M l t) (B t j)))) := by
        apply R.finSum_ext; intro t; rw [R.finSum_mul_right]
        apply R.finSum_ext; intro l; exact R.mul_assoc _ _ _
      _ = R.finSum r (fun l => R.mul (v l) (matMul R M B l j)) := by
        rw [R.finSum_swap]
        apply R.finSum_ext; intro l; exact (R.finSum_mul_left r _ _).symm
      _ = v j := by
        rw [hBM.2]
        apply R.finSum_single j (v j)
        · simp only [matId, ↓reduceIte]; exact R.mul_one (v j)
        · intro l hne
          have hval : l.val ≠ j.val := fun h => hne (Fin.ext h)
          simp only [matId, hval, ↓reduceIte]; exact R.mul_zero (v l)
  have hyu : R.finSum r (fun t => R.mul (y t) (u t)) = R.finSum r (fun t => R.mul (v t) (w t)) := by
    calc R.finSum r (fun t => R.mul (y t) (u t))
      _ = R.finSum r (fun t => R.mul (R.finSum r (fun l => R.mul (v l) (M l t))) (u t)) := by
        apply R.finSum_ext; intro t; rw [hy t]
      _ = R.finSum r (fun t => R.finSum r (fun l => R.mul (v l) (R.mul (M l t) (u t)))) := by
        apply R.finSum_ext; intro t; rw [R.finSum_mul_right]
        apply R.finSum_ext; intro l; exact R.mul_assoc _ _ _
      _ = R.finSum r (fun l => R.mul (v l) (R.finSum r (fun t => R.mul (M l t) (u t)))) := by
        rw [R.finSum_swap]
        apply R.finSum_ext; intro l; exact (R.finSum_mul_left r _ _).symm
      _ = R.finSum r (fun l => R.mul (v l) (w l)) := by
        apply R.finSum_ext; intro l; rw [← hw l]
  have hnr : ¬ (r < r) := Nat.lt_irrefl r
  constructor
  · funext i j
    dsimp only [matMul, CommRingSpec.finSum, borderMatrix, schurBorderInv, matId]
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · simp only [hi, hj, hnr, Fin.is_lt, ↓reduceDIte]
      let i' : Fin r := ⟨i.val, hi⟩
      let j' : Fin r := ⟨j.val, hj⟩
      have hsum : R.finSum r (fun t : Fin r =>
          R.mul (B i' t) (R.add (M t j') (R.mul (R.mul sinv (w t)) (y j')))) =
          R.add (matMul R B M i' j') (R.mul (u i') (R.mul sinv (y j'))) := by
        calc R.finSum r (fun t => R.mul (B i' t) (R.add (M t j') (R.mul (R.mul sinv (w t)) (y j'))))
          _ = R.add (R.finSum r (fun t => R.mul (B i' t) (M t j')))
                    (R.finSum r (fun t => R.mul (B i' t) (R.mul (R.mul sinv (w t)) (y j')))) := by
            rw [← R.finSum_add]; apply R.finSum_ext; intro t; exact R.left_distrib _ _ _
          _ = R.add (matMul R B M i' j')
                    (R.mul (R.finSum r (fun t => R.mul (B i' t) (w t))) (R.mul sinv (y j'))) := by
            congr 1
            rw [R.finSum_mul_right]
            apply R.finSum_ext; intro t
            have hcomm1 : R.mul sinv (w t) = R.mul (w t) sinv := R.mul_comm _ _
            rw [hcomm1, R.mul_assoc (w t) sinv (y j'), ← R.mul_assoc (B i' t) (w t) (R.mul sinv (y j'))]
          _ = R.add (matMul R B M i' j') (R.mul (u i') (R.mul sinv (y j'))) := by
            rw [hBw i']
      change R.add (R.finSum r (fun t : Fin r =>
          R.mul (B i' t) (R.add (M t j') (R.mul (R.mul sinv (w t)) (y j')))))
          (R.mul (u i') (R.mul (R.neg sinv) (y j'))) = if i.val = j.val then R.one else R.zero
      rw [hsum, hBM.1]
      have hlast : R.mul (u i') (R.mul (R.neg sinv) (y j')) = R.neg (R.mul (u i') (R.mul sinv (y j'))) := by
        rw [R.neg_mul, R.mul_neg]
      rw [hlast, R.add_assoc, R.add_right_neg, R.add_zero]
      rfl
    · have hneq : i.val ≠ j.val := by omega
      simp only [hi, hj, hnr, hneq, Fin.is_lt, ↓reduceDIte, ↓reduceIte]
      let i' : Fin r := ⟨i.val, hi⟩
      have hsum : R.finSum r (fun t : Fin r => R.mul (B i' t) (R.mul (R.neg sinv) (w t))) =
                  R.neg (R.mul (u i') sinv) := by
        calc R.finSum r (fun t => R.mul (B i' t) (R.mul (R.neg sinv) (w t)))
          _ = R.finSum r (fun t => R.neg (R.mul (R.mul (B i' t) (w t)) sinv)) := by
            apply R.finSum_ext; intro t
            have hc : R.mul (R.neg sinv) (w t) = R.neg (R.mul (w t) sinv) := by
              rw [R.neg_mul, R.mul_comm]
            rw [hc, R.mul_neg, ← R.mul_assoc]
          _ = R.neg (R.mul (R.finSum r (fun t => R.mul (B i' t) (w t))) sinv) := by
            rw [← R.finSum_neg, ← R.finSum_mul_right]
          _ = R.neg (R.mul (u i') sinv) := by rw [hBw i']
      change R.add (R.finSum r (fun t : Fin r => R.mul (B i' t) (R.mul (R.neg sinv) (w t))))
                   (R.mul (u i') sinv) = R.zero
      rw [hsum, R.add_left_neg]
    · have hneq : i.val ≠ j.val := by omega
      simp only [hi, hj, hnr, hneq, Fin.is_lt, ↓reduceDIte, ↓reduceIte]
      let j' : Fin r := ⟨j.val, hj⟩
      let vw := R.finSum r (fun t => R.mul (v t) (w t))
      have hsum : R.finSum r (fun t : Fin r =>
          R.mul (v t) (R.add (M t j') (R.mul (R.mul sinv (w t)) (y j')))) =
          R.add (y j') (R.mul vw (R.mul sinv (y j'))) := by
        calc R.finSum r (fun t => R.mul (v t) (R.add (M t j') (R.mul (R.mul sinv (w t)) (y j'))))
          _ = R.add (R.finSum r (fun t => R.mul (v t) (M t j')))
                    (R.finSum r (fun t => R.mul (v t) (R.mul (R.mul sinv (w t)) (y j')))) := by
            rw [← R.finSum_add]; apply R.finSum_ext; intro t; exact R.left_distrib _ _ _
          _ = R.add (y j') (R.mul vw (R.mul sinv (y j'))) := by
            rw [← hy j']
            congr 1
            rw [R.finSum_mul_right]
            apply R.finSum_ext; intro t
            have hc : R.mul sinv (w t) = R.mul (w t) sinv := R.mul_comm _ _
            rw [hc, R.mul_assoc (w t) sinv (y j'), ← R.mul_assoc (v t) (w t) (R.mul sinv (y j'))]
      change R.add (R.finSum r (fun t : Fin r =>
          R.mul (v t) (R.add (M t j') (R.mul (R.mul sinv (w t)) (y j')))))
          (R.mul a (R.mul (R.neg sinv) (y j'))) = R.zero
      rw [hsum]
      have hs_vw : s = R.add a (R.neg vw) := hs_eq
      have htail : R.add (R.mul vw (R.mul sinv (y j'))) (R.mul a (R.mul (R.neg sinv) (y j'))) =
                   R.neg (R.mul s (R.mul sinv (y j'))) := by
        let X := R.mul sinv (y j')
        calc R.add (R.mul vw X) (R.mul a (R.mul (R.neg sinv) (y j')))
          _ = R.add (R.mul vw X) (R.neg (R.mul a X)) := by
            rw [R.neg_mul sinv (y j'), R.mul_neg a X]
          _ = R.neg (R.add (R.mul a X) (R.neg (R.mul vw X))) := by
            rw [R.neg_add, R.neg_neg, R.add_comm]
          _ = R.neg (R.mul s X) := by
            rw [hs_vw, R.right_distrib, R.neg_mul vw X]
      rw [R.add_assoc, htail, ← R.mul_assoc s sinv (y j'), hss, R.one_mul, R.add_right_neg]
    · have heq : i.val = j.val := by omega
      simp only [hi, hj, hnr, heq, Fin.is_lt, ↓reduceDIte, ↓reduceIte]
      let vw := R.finSum r (fun t => R.mul (v t) (w t))
      have hsum : R.finSum r (fun t : Fin r => R.mul (v t) (R.mul (R.neg sinv) (w t))) =
                  R.mul (R.neg vw) sinv := by
        calc R.finSum r (fun t => R.mul (v t) (R.mul (R.neg sinv) (w t)))
          _ = R.finSum r (fun t => R.neg (R.mul (R.mul (v t) (w t)) sinv)) := by
            apply R.finSum_ext; intro t
            have hc : R.mul (R.neg sinv) (w t) = R.neg (R.mul (w t) sinv) := by
              rw [R.neg_mul, R.mul_comm]
            rw [hc, R.mul_neg, ← R.mul_assoc]
          _ = R.neg (R.mul vw sinv) := by
            rw [← R.finSum_neg, ← R.finSum_mul_right]
          _ = R.mul (R.neg vw) sinv := (R.neg_mul vw sinv).symm
      change R.add (R.finSum r (fun t : Fin r => R.mul (v t) (R.mul (R.neg sinv) (w t))))
                   (R.mul a sinv) = R.one
      rw [hsum, R.add_comm, ← R.right_distrib]
      have hsub : R.add a (R.neg vw) = s := hs_eq.symm
      rw [hsub, hss]
  · funext i j
    dsimp only [matMul, CommRingSpec.finSum, borderMatrix, schurBorderInv, matId]
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · simp only [hi, hj, hnr, Fin.is_lt, ↓reduceDIte]
      let i' : Fin r := ⟨i.val, hi⟩
      let j' : Fin r := ⟨j.val, hj⟩
      have hsum : R.finSum r (fun t : Fin r =>
          R.mul (R.add (M i' t) (R.mul (R.mul sinv (w i')) (y t))) (B t j')) =
          R.add (matMul R M B i' j') (R.mul (R.mul sinv (w i')) (v j')) := by
        calc R.finSum r (fun t => R.mul (R.add (M i' t) (R.mul (R.mul sinv (w i')) (y t))) (B t j'))
          _ = R.add (R.finSum r (fun t => R.mul (M i' t) (B t j')))
                    (R.finSum r (fun t => R.mul (R.mul (R.mul sinv (w i')) (y t)) (B t j'))) := by
            rw [← R.finSum_add]; apply R.finSum_ext; intro t; exact R.right_distrib _ _ _
          _ = R.add (matMul R M B i' j')
                    (R.mul (R.mul sinv (w i')) (R.finSum r (fun t => R.mul (y t) (B t j')))) := by
            congr 1
            rw [R.finSum_mul_left]
            apply R.finSum_ext; intro t; exact R.mul_assoc _ _ _
          _ = R.add (matMul R M B i' j') (R.mul (R.mul sinv (w i')) (v j')) := by
            rw [hyB j']
      change R.add (R.finSum r (fun t : Fin r =>
          R.mul (R.add (M i' t) (R.mul (R.mul sinv (w i')) (y t))) (B t j')))
          (R.mul (R.mul (R.neg sinv) (w i')) (v j')) = if i.val = j.val then R.one else R.zero
      rw [hsum, hBM.2]
      have hlast : R.mul (R.mul (R.neg sinv) (w i')) (v j') =
                   R.neg (R.mul (R.mul sinv (w i')) (v j')) := by
        rw [R.neg_mul, R.neg_mul]
      rw [hlast, R.add_assoc, R.add_right_neg, R.add_zero]
      rfl
    · have hneq : i.val ≠ j.val := by omega
      simp only [hi, hj, hnr, hneq, Fin.is_lt, ↓reduceDIte, ↓reduceIte]
      let i' : Fin r := ⟨i.val, hi⟩
      let vw := R.finSum r (fun t => R.mul (v t) (w t))
      have hsum : R.finSum r (fun t : Fin r =>
          R.mul (R.add (M i' t) (R.mul (R.mul sinv (w i')) (y t))) (u t)) =
          R.add (w i') (R.mul (R.mul sinv (w i')) vw) := by
        calc R.finSum r (fun t => R.mul (R.add (M i' t) (R.mul (R.mul sinv (w i')) (y t))) (u t))
          _ = R.add (R.finSum r (fun t => R.mul (M i' t) (u t)))
                    (R.finSum r (fun t => R.mul (R.mul (R.mul sinv (w i')) (y t)) (u t))) := by
            rw [← R.finSum_add]; apply R.finSum_ext; intro t; exact R.right_distrib _ _ _
          _ = R.add (w i') (R.mul (R.mul sinv (w i')) (R.finSum r (fun t => R.mul (y t) (u t)))) := by
            rw [← hw i']
            congr 1
            rw [R.finSum_mul_left]
            apply R.finSum_ext; intro t; exact R.mul_assoc _ _ _
          _ = R.add (w i') (R.mul (R.mul sinv (w i')) vw) := by rw [hyu]
      change R.add (R.finSum r (fun t : Fin r =>
          R.mul (R.add (M i' t) (R.mul (R.mul sinv (w i')) (y t))) (u t)))
          (R.mul (R.mul (R.neg sinv) (w i')) a) = R.zero
      rw [hsum]
      have hs_vw : s = R.add a (R.neg vw) := hs_eq
      have htail : R.add (R.mul (R.mul sinv (w i')) vw) (R.mul (R.mul (R.neg sinv) (w i')) a) =
                   R.neg (R.mul (R.mul sinv (w i')) s) := by
        let Y := R.mul sinv (w i')
        calc R.add (R.mul Y vw) (R.mul (R.mul (R.neg sinv) (w i')) a)
          _ = R.add (R.mul Y vw) (R.neg (R.mul Y a)) := by
            rw [R.neg_mul sinv (w i'), R.neg_mul Y a]
          _ = R.neg (R.add (R.mul Y a) (R.neg (R.mul Y vw))) := by
            rw [R.neg_add, R.neg_neg, R.add_comm]
          _ = R.neg (R.mul Y s) := by
            rw [hs_vw, R.left_distrib, R.mul_neg Y vw]
      rw [R.add_assoc, htail, R.mul_comm sinv (w i'), R.mul_assoc (w i') sinv s,
          hss2, R.mul_one, R.add_right_neg]
    · have hneq : i.val ≠ j.val := by omega
      simp only [hi, hj, hnr, hneq, Fin.is_lt, ↓reduceDIte, ↓reduceIte]
      let j' : Fin r := ⟨j.val, hj⟩
      have hsum : R.finSum r (fun t : Fin r => R.mul (R.mul (R.neg sinv) (y t)) (B t j')) =
                  R.neg (R.mul sinv (v j')) := by
        calc R.finSum r (fun t => R.mul (R.mul (R.neg sinv) (y t)) (B t j'))
          _ = R.finSum r (fun t => R.neg (R.mul sinv (R.mul (y t) (B t j')))) := by
            apply R.finSum_ext; intro t
            rw [R.neg_mul, R.neg_mul, R.mul_assoc]
          _ = R.neg (R.mul sinv (R.finSum r (fun t => R.mul (y t) (B t j')))) := by
            rw [← R.finSum_neg, ← R.finSum_mul_left]
          _ = R.neg (R.mul sinv (v j')) := by rw [hyB j']
      change R.add (R.finSum r (fun t : Fin r => R.mul (R.mul (R.neg sinv) (y t)) (B t j')))
                   (R.mul sinv (v j')) = R.zero
      rw [hsum, R.add_left_neg]
    · have heq : i.val = j.val := by omega
      simp only [hi, hj, hnr, heq, Fin.is_lt, ↓reduceDIte, ↓reduceIte]
      let vw := R.finSum r (fun t => R.mul (v t) (w t))
      have hsum : R.finSum r (fun t : Fin r => R.mul (R.mul (R.neg sinv) (y t)) (u t)) =
                  R.mul sinv (R.neg vw) := by
        calc R.finSum r (fun t => R.mul (R.mul (R.neg sinv) (y t)) (u t))
          _ = R.finSum r (fun t => R.neg (R.mul sinv (R.mul (y t) (u t)))) := by
            apply R.finSum_ext; intro t
            rw [R.neg_mul, R.neg_mul, R.mul_assoc]
          _ = R.neg (R.mul sinv (R.finSum r (fun t => R.mul (y t) (u t)))) := by
            rw [← R.finSum_neg, ← R.finSum_mul_left]
          _ = R.mul sinv (R.neg vw) := by rw [hyu, R.mul_neg]
      change R.add (R.finSum r (fun t : Fin r => R.mul (R.mul (R.neg sinv) (y t)) (u t)))
                   (R.mul sinv a) = R.one
      rw [hsum, R.add_comm, ← R.left_distrib]
      have hsub : R.add a (R.neg vw) = s := hs_eq.symm
      rw [hsub, hss2]

/-! ## Structural Subset Counting (`countFin`) & Strictly Increasing Embeddings (`IncEmb`) -/

def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n' + 1, p =>
    countFin n' (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
    (if p ⟨n', Nat.lt_succ_self n'⟩ then 1 else 0)

theorem countFin_cast {a b : Nat} (hab : a = b) (p : Fin a → Bool) :
    countFin a p = countFin b (fun i => p ⟨i.val, hab ▸ i.isLt⟩) := by
  subst hab; rfl

theorem countFin_ext {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    countFin n p = countFin n q := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [countFin, ih (fun _ => h _), h _]

theorem countFin_complement (n : Nat) (p : Fin n → Bool) :
    countFin n p + countFin n (fun i => !(p i)) = n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [countFin]
    have h := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    by_cases hp : p ⟨n', Nat.lt_succ_self n'⟩ = true
    · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
    · have hpf : p ⟨n', Nat.lt_succ_self n'⟩ = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem countFin_pos_of_true {n : Nat} {p : Fin n → Bool} (i0 : Fin n) (hi : p i0 = true) :
    1 ≤ countFin n p := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n' ih =>
    simp only [countFin]
    by_cases htop : i0.val = n'
    · have heq : i0 = ⟨n', Nat.lt_succ_self n'⟩ := Fin.ext htop
      rw [← heq, hi]; simp only [↓reduceIte]; omega
    · have hlt : i0.val < n' := by omega
      have h1 := ih (p := fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨i0.val, hlt⟩ (by
        dsimp only
        have heq : (⟨i0.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n' + 1)) = i0 := Fin.ext rfl
        rw [heq]; exact hi)
      omega

theorem countFin_split_2k (k : Nat) (p : Fin (2 * k) → Bool) :
    countFin (2 * k) p =
    countFin k (fun i => p ⟨i.val, by omega⟩) +
    countFin k (fun j => p ⟨k + j.val, by omega⟩) := by
  have hgen : ∀ (m : Nat) (q : Fin (k + m) → Bool),
      countFin (k + m) q =
      countFin k (fun i => q ⟨i.val, by omega⟩) +
      countFin m (fun j => q ⟨k + j.val, by omega⟩) := by
    intro m
    induction m with
    | zero => intro q; simp only [countFin, Nat.add_zero]; rfl
    | succ m' ih =>
      intro q
      change countFin ((k + m') + 1) q = _
      simp only [countFin, ih (fun x => q ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)]
      omega
  rw [countFin_cast (by omega : 2 * k = k + k) p, hgen k]

structure IncEmb (r k : Nat) where
  fn : Fin r → Fin k
  strictMono : ∀ i j : Fin r, i.val < j.val → (fn i).val < (fn j).val

def IncEmb.castLen {a b k : Nat} (h : a = b) (e : IncEmb a k) : IncEmb b k where
  fn := fun i => e.fn ⟨i.val, h ▸ i.isLt⟩
  strictMono := fun i j hij => e.strictMono ⟨i.val, h ▸ i.isLt⟩ ⟨j.val, h ▸ j.isLt⟩ hij

def submatrix {F : Type} {k r c : Nat} (A : Mat F k k) (rEmb : IncEmb r k) (cEmb : IncEmb c k) :
    Mat F r c :=
  fun i j => A (rEmb.fn i) (cEmb.fn j)

theorem incEmb_injective {r k : Nat} (emb : IncEmb r k) :
    ∀ i j : Fin r, emb.fn i = emb.fn j → i = j := by
  intro i j heq
  by_cases hlt : i.val < j.val
  · have h := emb.strictMono i j hlt; rw [heq] at h; omega
  · by_cases hgt : j.val < i.val
    · have h := emb.strictMono j i hgt; rw [heq] at h; omega
    · exact Fin.ext (by omega)

def incEmbOfPred : (k : Nat) → (p : Fin k → Bool) → IncEmb (countFin k p) k
  | 0, _ => { fn := fun i => Fin.elim0 i, strictMono := fun i => Fin.elim0 i }
  | k' + 1, p =>
    let pPre : Fin k' → Bool := fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let sub := incEmbOfPred k' pPre
    let rPre := countFin k' pPre
    if hpTop : p ⟨k', Nat.lt_succ_self k'⟩ = true then
      have hlen : countFin (k' + 1) p = rPre + 1 := by simp [countFin, pPre, hpTop, rPre]
      (IncEmb.castLen hlen.symm {
        fn := fun i : Fin (rPre + 1) =>
          if hlt : i.val < rPre then
            ⟨(sub.fn ⟨i.val, hlt⟩).val, Nat.lt_succ_of_lt (sub.fn ⟨i.val, hlt⟩).isLt⟩
          else
            ⟨k', Nat.lt_succ_self k'⟩
        strictMono := fun i j hij => by
          by_cases hjlt : j.val < rPre
          · have hilt : i.val < rPre := by omega
            simp only [hilt, hjlt, ↓reduceDIte]
            exact sub.strictMono ⟨i.val, hilt⟩ ⟨j.val, hjlt⟩ hij
          · have hilt : i.val < rPre := by omega
            simp only [hilt, hjlt, ↓reduceDIte]
            exact (sub.fn ⟨i.val, hilt⟩).isLt
      })
    else
      have hlen : countFin (k' + 1) p = rPre := by
        cases hpb : p ⟨k', Nat.lt_succ_self k'⟩
        · simp [countFin, pPre, hpb, rPre]
        · exact absurd hpb hpTop
      (IncEmb.castLen hlen.symm {
        fn := fun i : Fin rPre =>
          ⟨(sub.fn i).val, Nat.lt_succ_of_lt (sub.fn i).isLt⟩
        strictMono := fun i j hij => sub.strictMono i j hij
      })

theorem incEmbOfPred_spec : ∀ (k : Nat) (p : Fin k → Bool),
    (∀ i : Fin (countFin k p), p ((incEmbOfPred k p).fn i) = true) ∧
    (∀ x : Fin k, p x = true → ∃ i : Fin (countFin k p), (incEmbOfPred k p).fn i = x)
  | 0, _ => ⟨fun i => Fin.elim0 i, fun x => Fin.elim0 x⟩
  | k' + 1, p => by
    let pPre : Fin k' → Bool := fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have ⟨ih1, ih2⟩ := incEmbOfPred_spec k' pPre
    unfold incEmbOfPred
    by_cases hpTop : p ⟨k', Nat.lt_succ_self k'⟩ = true
    · rw [dif_pos hpTop]
      have hlen : countFin (k' + 1) p = countFin k' pPre + 1 := by simp [countFin, pPre, hpTop]
      constructor
      · intro i
        dsimp only [IncEmb.castLen]
        by_cases hilt : i.val < countFin k' pPre
        · rw [dif_pos hilt]; exact ih1 ⟨i.val, hilt⟩
        · rw [dif_neg hilt]; exact hpTop
      · intro x hx
        by_cases hxtop : x.val = k'
        · refine ⟨⟨countFin k' pPre, by omega⟩, ?_⟩
          dsimp only [IncEmb.castLen]
          have hnr : ¬ (countFin k' pPre < countFin k' pPre) := Nat.lt_irrefl _
          rw [dif_neg hnr]
          exact Fin.ext hxtop.symm
        · have hxlt : x.val < k' := by omega
          have ⟨i0, hi0⟩ := ih2 ⟨x.val, hxlt⟩ hx
          refine ⟨⟨i0.val, by omega⟩, ?_⟩
          dsimp only [IncEmb.castLen]
          rw [dif_pos i0.isLt]
          exact Fin.ext (by dsimp only; exact congrArg Fin.val hi0)
    · rw [dif_neg hpTop]
      have hlen : countFin (k' + 1) p = countFin k' pPre := by
        cases hpb : p ⟨k', Nat.lt_succ_self k'⟩
        · simp [countFin, pPre, hpb]
        · exact absurd hpb hpTop
      constructor
      · intro i
        dsimp only [IncEmb.castLen]
        exact ih1 ⟨i.val, hlen ▸ i.isLt⟩
      · intro x hx
        by_cases hxtop : x.val = k'
        · have hxeq : x = ⟨k', Nat.lt_succ_self k'⟩ := Fin.ext hxtop
          rw [hxeq] at hx; exact absurd hx hpTop
        · have hxlt : x.val < k' := by omega
          have ⟨i0, hi0⟩ := ih2 ⟨x.val, hxlt⟩ hx
          refine ⟨⟨i0.val, by omega⟩, ?_⟩
          dsimp only [IncEmb.castLen]
          exact Fin.ext (by dsimp only; exact congrArg Fin.val hi0)

def inEmb {r k : Nat} (emb : IncEmb r k) (x : Fin k) : Bool :=
  allFinBool r (fun t =>
    if ht : t < r then !(emb.fn ⟨t, ht⟩ == x) else true) == false

theorem inEmb_iff {r k : Nat} (emb : IncEmb r k) (x : Fin k) :
    inEmb emb x = true ↔ ∃ i : Fin r, emb.fn i = x := by
  unfold inEmb
  constructor
  · intro h
    apply Classical.byContradiction
    intro hno
    have hall : allFinBool r (fun t => if ht : t < r then !(emb.fn ⟨t, ht⟩ == x) else true) = true := by
      suffices ∀ cnt start,
          (∀ t, start ≤ t → t < start + cnt → (if ht : t < r then !(emb.fn ⟨t, ht⟩ == x) else true) = true) →
          allFinBool.loop (fun t => if ht : t < r then !(emb.fn ⟨t, ht⟩ == x) else true) cnt start = true by
        exact this r 0 (by
          intro t _ htr
          have htr' : t < r := by omega
          rw [dif_pos htr']
          cases hbeq : (emb.fn ⟨t, htr'⟩ == x)
          · rfl
          · exfalso; apply hno; exact ⟨⟨t, htr'⟩, LawfulBEq.eq_of_beq hbeq⟩)
      intro cnt
      induction cnt with
      | zero => intros; rfl
      | succ c' ih =>
        intro start hcond
        unfold allFinBool.loop
        rw [hcond start (Nat.le_refl _) (by omega)]
        exact ih (start + 1) (fun t h1 h2 => hcond t (by omega) (by omega))
    rw [hall] at h; contradiction
  · intro ⟨i, hix⟩
    subst hix
    cases hval : allFinBool r (fun t => if ht : t < r then !(emb.fn ⟨t, ht⟩ == emb.fn i) else true)
    · rfl
    · have hi := allFinBool_sound hval i.val i.isLt
      simp only [i.isLt, ↓reduceDIte, beq_self_eq_true] at hi
      contradiction

theorem countFin_inEmb {r k : Nat} (emb : IncEmb r k) :
    countFin k (inEmb emb) = r := by
  revert r
  induction k with
  | zero =>
    intro r emb
    cases r with
    | zero => rfl
    | succ _ => exact Fin.elim0 (emb.fn ⟨0, by omega⟩)
  | succ k' ih =>
    intro r emb
    simp only [countFin]
    cases r with
    | zero =>
      have h0 : ∀ x : Fin (k' + 1), inEmb emb x = false := by
        intro x
        cases hx : inEmb emb x
        · rfl
        · have ⟨i, _⟩ := (inEmb_iff emb x).mp hx; exact Fin.elim0 i
      rw [countFin_ext (q := fun _ => false) (fun _ => h0 _), h0 _]
      suffices ∀ n, countFin n (fun _ => false) = 0 by rw [this k']; rfl
      intro n; induction n with | zero => rfl | succ n' ihn => simp [countFin, ihn]
    | succ r' =>
      let lastIdx : Fin (r' + 1) := ⟨r', Nat.lt_succ_self r'⟩
      by_cases htop : (emb.fn lastIdx).val = k'
      · let emb' : IncEmb r' k' := {
          fn := fun i => ⟨(emb.fn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, by
            have hlt := emb.strictMono ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ lastIdx i.isLt
            omega⟩
          strictMono := fun i j hij => emb.strictMono _ _ hij
        }
        have hext : ∀ x : Fin k', inEmb emb ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = inEmb emb' x := by
          intro x
          cases h2 : inEmb emb' x
          · cases h1 : inEmb emb ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
            · rfl
            · have ⟨i, hi⟩ := (inEmb_iff emb _).mp h1
              have hival : (emb.fn i).val = x.val := congrArg Fin.val hi
              by_cases hil : i.val = r'
              · have hlast : i = lastIdx := Fin.ext hil
                rw [hlast] at hival
                have := x.isLt; omega
              · have hilt : i.val < r' := by omega
                have h3 : inEmb emb' x = true := (inEmb_iff emb' x).mpr
                  ⟨⟨i.val, hilt⟩, Fin.ext hival⟩
                rw [h3] at h2; contradiction
          · have ⟨i, hi⟩ := (inEmb_iff emb' x).mp h2
            have hival : (emb.fn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = x.val := congrArg Fin.val hi
            exact (inEmb_iff emb _).mpr ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, Fin.ext hival⟩
        have htop_true : inEmb emb ⟨k', Nat.lt_succ_self k'⟩ = true :=
          (inEmb_iff emb _).mpr ⟨lastIdx, Fin.ext htop⟩
        rw [countFin_ext hext, ih emb', htop_true]; simp
      · have hlt_all : ∀ i : Fin (r' + 1), (emb.fn i).val < k' := by
          intro i
          by_cases hil : i.val = r'
          · have hlast : i = lastIdx := Fin.ext hil
            rw [hlast]; have := (emb.fn lastIdx).isLt; omega
          · have hlt_i : i.val < lastIdx.val := by dsimp [lastIdx]; omega
            have h1 := emb.strictMono i lastIdx hlt_i
            have := (emb.fn lastIdx).isLt; omega
        let emb' : IncEmb (r' + 1) k' := {
          fn := fun i => ⟨(emb.fn i).val, hlt_all i⟩
          strictMono := fun i j hij => emb.strictMono i j hij
        }
        have hext : ∀ x : Fin k', inEmb emb ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = inEmb emb' x := by
          intro x
          cases h2 : inEmb emb' x
          · cases h1 : inEmb emb ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
            · rfl
            · have ⟨i, hi⟩ := (inEmb_iff emb _).mp h1
              have hival : (emb.fn i).val = x.val := congrArg Fin.val hi
              have h3 : inEmb emb' x = true := (inEmb_iff emb' x).mpr ⟨i, Fin.ext hival⟩
              rw [h3] at h2; contradiction
          · have ⟨i, hi⟩ := (inEmb_iff emb' x).mp h2
            have hival : (emb.fn i).val = x.val := congrArg Fin.val hi
            exact (inEmb_iff emb _).mpr ⟨i, Fin.ext hival⟩
        have htop_false : inEmb emb ⟨k', Nat.lt_succ_self k'⟩ = false := by
          cases h1 : inEmb emb ⟨k', Nat.lt_succ_self k'⟩
          · rfl
          · have ⟨i, hi⟩ := (inEmb_iff emb _).mp h1
            have hv : (emb.fn i).val = k' := congrArg Fin.val hi
            have := hlt_all i; omega
        rw [countFin_ext hext, ih emb', htop_false]; simp

theorem finSum_restrict_incEmb {F : Type} (R : CommRingSpec F) :
    ∀ {k r : Nat} (emb : IncEmb r k) (f : Fin k → F),
      (∀ x : Fin k, inEmb emb x = false → f x = R.zero) →
      R.finSum k f = R.finSum r (fun i => f (emb.fn i))
  | 0, r, emb, _, _ => by
    cases r with
    | zero => rfl
    | succ _ => exact Fin.elim0 (emb.fn ⟨0, by omega⟩)
  | k' + 1, r, emb, f, hzero => by
    simp only [CommRingSpec.finSum]
    cases r with
    | zero =>
      have hall0 : ∀ x : Fin (k' + 1), f x = R.zero := by
        intro x; apply hzero x
        cases hx : inEmb emb x
        · rfl
        · have ⟨i, _⟩ := (inEmb_iff emb x).mp hx; exact Fin.elim0 i
      rw [R.finSum_ext (g := fun _ => R.zero) (fun _ => hall0 _), R.finSum_zero_fn,
          hall0 _, R.zero_add]
      rfl
    | succ r' =>
      let lastIdx : Fin (r' + 1) := ⟨r', Nat.lt_succ_self r'⟩
      by_cases htop : (emb.fn lastIdx).val = k'
      · let emb' : IncEmb r' k' := {
          fn := fun i => ⟨(emb.fn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, by
            have hlt := emb.strictMono ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ lastIdx i.isLt
            omega⟩
          strictMono := fun i j hij => emb.strictMono _ _ hij
        }
        have hpre := finSum_restrict_incEmb R emb' (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) (by
          intro x hx
          apply hzero ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
          cases h2 : inEmb emb ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
          · rfl
          · have ⟨i, hi⟩ := (inEmb_iff emb _).mp h2
            have hival : (emb.fn i).val = x.val := congrArg Fin.val hi
            by_cases hil : i.val = r'
            · have hlast : i = lastIdx := Fin.ext hil
              rw [hlast] at hival; have := x.isLt; omega
            · have hilt : i.val < r' := by omega
              have h3 : inEmb emb' x = true := (inEmb_iff emb' x).mpr
                ⟨⟨i.val, hilt⟩, Fin.ext hival⟩
              rw [h3] at hx; contradiction)
        rw [hpre]
        simp only [CommRingSpec.finSum]
        have hfk : f ⟨k', Nat.lt_succ_self k'⟩ = f (emb.fn lastIdx) :=
          congrArg f (Fin.ext htop.symm)
        rw [hfk]
      · have hlt_all : ∀ i : Fin (r' + 1), (emb.fn i).val < k' := by
          intro i
          by_cases hil : i.val = r'
          · have hlast : i = lastIdx := Fin.ext hil
            rw [hlast]; have := (emb.fn lastIdx).isLt; omega
          · have hlt_i : i.val < lastIdx.val := by dsimp [lastIdx]; omega
            have h1 := emb.strictMono i lastIdx hlt_i
            have := (emb.fn lastIdx).isLt; omega
        let emb' : IncEmb (r' + 1) k' := {
          fn := fun i => ⟨(emb.fn i).val, hlt_all i⟩
          strictMono := fun i j hij => emb.strictMono i j hij
        }
        have htop0 : f ⟨k', Nat.lt_succ_self k'⟩ = R.zero := by
          apply hzero
          cases h2 : inEmb emb ⟨k', Nat.lt_succ_self k'⟩
          · rfl
          · have ⟨i, hi⟩ := (inEmb_iff emb _).mp h2
            have hv : (emb.fn i).val = k' := congrArg Fin.val hi
            have := hlt_all i; omega
        have hpre := finSum_restrict_incEmb R emb' (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) (by
          intro x hx
          apply hzero ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
          cases h2 : inEmb emb ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
          · rfl
          · have ⟨i, hi⟩ := (inEmb_iff emb _).mp h2
            have hival : (emb.fn i).val = x.val := congrArg Fin.val hi
            have h3 : inEmb emb' x = true := (inEmb_iff emb' x).mpr ⟨i, Fin.ext hival⟩
            rw [h3] at hx; contradiction)
        rw [htop0, R.add_zero, hpre]

/-! ## Jacobi-Unitary Complementary Minor Duality -/

def IsHermitianSelfDualSys {F : Type} (HF : HermitianFieldSpec F) {k : Nat} (A : Mat F k k) : Prop :=
  let R := HF.toCommRingSpec
  let Adag : Mat F k k := fun i j => HF.conj (A j i)
  let negI : Mat F k k := fun i j => if i.val = j.val then R.neg R.one else R.zero
  matMul R A Adag = negI ∧ matMul R Adag A = negI

private def findInEmb {r k : Nat} (emb : IncEmb r k) (x : Fin k) : Option (Fin r) :=
  let rec scan : Nat → Option (Fin r)
    | 0 => none
    | t + 1 => if ht : t < r then (if emb.fn ⟨t, ht⟩ == x then some ⟨t, ht⟩ else scan t) else none
  scan r

private theorem findInEmb_some {r k : Nat} (emb : IncEmb r k) (i : Fin r) :
    findInEmb emb (emb.fn i) = some i := by
  dsimp only [findInEmb]
  suffices ∀ cnt, i.val < cnt → cnt ≤ r → findInEmb.scan emb (emb.fn i) cnt = some i by
    exact this r i.isLt (Nat.le_refl r)
  intro cnt
  induction cnt with
  | zero => intro h _; omega
  | succ c' ih =>
    intro hlt hle; unfold findInEmb.scan
    have hcr : c' < r := by omega
    rw [dif_pos hcr]
    by_cases heq : c' = i.val
    · have hfeq : (⟨c', hcr⟩ : Fin r) = i := Fin.ext heq
      rw [hfeq, beq_self_eq_true]; rfl
    · have hfne : emb.fn ⟨c', hcr⟩ ≠ emb.fn i :=
        fun h => heq (congrArg Fin.val (incEmb_injective emb _ _ h))
      have hbf : (emb.fn ⟨c', hcr⟩ == emb.fn i) = false := beq_false_of_ne hfne
      rw [hbf]
      exact ih (by omega) (by omega)

private theorem findInEmb_none {r k : Nat} (emb : IncEmb r k) (x : Fin k)
    (hx : inEmb emb x = false) : findInEmb emb x = none := by
  dsimp only [findInEmb]
  suffices ∀ cnt, cnt ≤ r → findInEmb.scan emb x cnt = none by exact this r (Nat.le_refl r)
  intro cnt
  induction cnt with
  | zero => intro _; rfl
  | succ c' ih =>
    intro hle; unfold findInEmb.scan
    have hcr : c' < r := by omega
    rw [dif_pos hcr]
    have hfne : emb.fn ⟨c', hcr⟩ ≠ x := by
      intro heq
      have htr : inEmb emb x = true := (inEmb_iff emb x).mpr ⟨⟨c', hcr⟩, heq⟩
      rw [htr] at hx; contradiction
    have hbf : (emb.fn ⟨c', hcr⟩ == x) = false := beq_false_of_ne hfne
    rw [hbf]
    exact ih (by omega)

theorem jacobi_unitary_all_minors_left_nonsingular {F : Type} (HF : HermitianFieldSpec F) {k : Nat}
    (A : Mat F k k) (hHSD : IsHermitianSelfDualSys HF A)
    (hHalf : ∀ (s : Nat), 1 ≤ s → s ≤ k / 2 →
      ∀ (rE cE : IncEmb s k), ∃ M : Mat F s s, IsTwoSidedInv HF.toCommRingSpec (submatrix A rE cE) M) :
    ∀ (r : Nat), 1 ≤ r → r ≤ k →
      ∀ (rE cE : IncEmb r k) (u : Vec F r),
        (∀ j : Fin r, HF.toCommRingSpec.finSum r (fun i => HF.toCommRingSpec.mul (u i) (submatrix A rE cE i j)) = HF.zero) →
        ∀ i : Fin r, u i = HF.zero := by
  let R := HF.toCommRingSpec
  intro r hr1 hrk rE cE u hu
  by_cases hle : r ≤ k / 2
  · have ⟨M, hM⟩ := hHalf r hr1 hle rE cE
    exact left_nonsingular_of_twoSidedInv R hM u hu
  · by_cases heqk : r = k
    · subst heqk
      have hsurj : ∀ (emb : IncEmb r r) (y : Fin r), ∃ j : Fin r, emb.fn j = y := by
        intro emb y
        rw [← inEmb_iff emb y]
        cases hy : inEmb emb y
        · have hlen := countFin_complement r (inEmb emb)
          rw [countFin_inEmb emb] at hlen
          have hpos : 1 ≤ countFin r (fun z => !(inEmb emb z)) :=
            countFin_pos_of_true y (by simp [hy])
          omega
        · rfl
      let uFull : Vec F r := fun x =>
        match findInEmb rE x with
        | some i => u i
        | none => R.zero
      have huFull_at : ∀ i : Fin r, uFull (rE.fn i) = u i := by
        intro i; dsimp only [uFull]; rw [findInEmb_some rE i]
      have huFullA : ∀ y : Fin r, R.finSum r (fun x => R.mul (uFull x) (A x y)) = R.zero := by
        intro y
        have ⟨j, hj⟩ := hsurj cE y
        rw [← hj, finSum_restrict_incEmb R rE (fun x => R.mul (uFull x) (A x (cE.fn j)))]
        · simp only [huFull_at]; exact hu j
        · intro x hx
          have ⟨i, hi⟩ := hsurj rE x
          have htrue : inEmb rE x = true := (inEmb_iff rE x).mpr ⟨i, hi⟩
          rw [htrue] at hx; contradiction
      let negAdag : Mat F r r := fun x z => R.neg (HF.conj (A z x))
      have hInvFull : IsTwoSidedInv R A negAdag := by
        constructor
        · funext x z; dsimp only [matMul, negAdag, matId]
          have h1 := congrFun (congrFun hHSD.1 x) z
          dsimp only [matMul] at h1
          calc R.finSum r (fun y => R.mul (A x y) (R.neg (HF.conj (A z y))))
            _ = R.neg (R.finSum r (fun y => R.mul (A x y) (HF.conj (A z y)))) := by
              rw [R.finSum_neg]; apply R.finSum_ext; intro y; exact R.mul_neg _ _
            _ = R.neg (if x.val = z.val then R.neg R.one else R.zero) := by rw [h1]
            _ = if x.val = z.val then R.one else R.zero := by
              split
              · exact R.neg_neg R.one
              · exact R.neg_zero
        · funext x z; dsimp only [matMul, negAdag, matId]
          have h2 := congrFun (congrFun hHSD.2 x) z
          dsimp only [matMul] at h2
          calc R.finSum r (fun y => R.mul (R.neg (HF.conj (A y x))) (A y z))
            _ = R.neg (R.finSum r (fun y => R.mul (HF.conj (A y x)) (A y z))) := by
              rw [R.finSum_neg]; apply R.finSum_ext; intro y; exact R.neg_mul _ _
            _ = R.neg (if x.val = z.val then R.neg R.one else R.zero) := by rw [h2]
            _ = if x.val = z.val then R.one else R.zero := by
              split
              · exact R.neg_neg R.one
              · exact R.neg_zero
      intro i0
      rw [← huFull_at i0]
      exact left_nonsingular_of_twoSidedInv R hInvFull uFull huFullA (rE.fn i0)
    · let s := k - r
      have hs1 : 1 ≤ s := by omega
      have hsHalf : s ≤ k / 2 := by omega
      let pRC : Fin k → Bool := fun x => !(inEmb rE x)
      let pCC : Fin k → Bool := fun y => !(inEmb cE y)
      have hrCompLen : countFin k pRC = s := by
        have h := countFin_complement k (inEmb rE)
        rw [countFin_inEmb rE] at h; dsimp only [pRC]; omega
      have hcCompLen : countFin k pCC = s := by
        have h := countFin_complement k (inEmb cE)
        rw [countFin_inEmb cE] at h; dsimp only [pCC]; omega
      let rComp : IncEmb s k := (incEmbOfPred k pRC).castLen hrCompLen
      let cComp : IncEmb s k := (incEmbOfPred k pCC).castLen hcCompLen
      have hrComp_mem : ∀ x : Fin k, inEmb rComp x = pRC x := by
        intro x
        have ⟨hs1', hs2'⟩ := incEmbOfPred_spec k pRC
        cases h2 : pRC x
        · cases h1 : inEmb rComp x
          · rfl
          · have ⟨idx, hidx⟩ := (inEmb_iff rComp x).mp h1
            have hp : pRC x = true := by
              rw [← hidx]; dsimp only [rComp, IncEmb.castLen]; exact hs1' _
            rw [hp] at h2; contradiction
        · have ⟨idx0, hidx0⟩ := hs2' x h2
          exact (inEmb_iff rComp x).mpr ⟨⟨idx0.val, hrCompLen ▸ idx0.isLt⟩, hidx0⟩
      have hcComp_mem : ∀ y : Fin k, inEmb cComp y = pCC y := by
        intro y
        have ⟨hs1', hs2'⟩ := incEmbOfPred_spec k pCC
        cases h2 : pCC y
        · cases h1 : inEmb cComp y
          · rfl
          · have ⟨idx, hidx⟩ := (inEmb_iff cComp y).mp h1
            have hp : pCC y = true := by
              rw [← hidx]; dsimp only [cComp, IncEmb.castLen]; exact hs1' _
            rw [hp] at h2; contradiction
        · have ⟨idx0, hidx0⟩ := hs2' y h2
          exact (inEmb_iff cComp y).mpr ⟨⟨idx0.val, hcCompLen ▸ idx0.isLt⟩, hidx0⟩
      let uPad : Vec F k := fun x =>
        match findInEmb rE x with
        | some i => u i
        | none => R.zero
      have huPad_at : ∀ i : Fin r, uPad (rE.fn i) = u i := by
        intro i; dsimp only [uPad]; rw [findInEmb_some rE i]
      have huPad_out : ∀ x : Fin k, inEmb rE x = false → uPad x = R.zero := by
        intro x hx; dsimp only [uPad]; rw [findInEmb_none rE x hx]
      let w : Vec F k := fun y => R.finSum k (fun x => R.mul (uPad x) (A x y))
      have hw_on_cE : ∀ y : Fin k, inEmb cComp y = false → w y = R.zero := by
        intro y hy
        rw [hcComp_mem y] at hy
        dsimp only [pCC] at hy
        have hycE : inEmb cE y = true := by cases h : inEmb cE y <;> simp_all
        have ⟨j, hj⟩ := (inEmb_iff cE y).mp hycE
        dsimp only [w]
        rw [← hj, finSum_restrict_incEmb R rE (fun x => R.mul (uPad x) (A x (cE.fn j)))
                    (fun x hx => by dsimp only; rw [huPad_out x hx, R.zero_mul])]
        simp only [huPad_at]
        exact hu j
      have hwAdag : ∀ z : Fin k, R.finSum k (fun y => R.mul (w y) (HF.conj (A z y))) = R.neg (uPad z) := by
        intro z
        calc R.finSum k (fun y => R.mul (R.finSum k (fun x => R.mul (uPad x) (A x y))) (HF.conj (A z y)))
          _ = R.finSum k (fun y => R.finSum k (fun x => R.mul (uPad x) (R.mul (A x y) (HF.conj (A z y))))) := by
            apply R.finSum_ext; intro y
            rw [R.finSum_mul_right]
            apply R.finSum_ext; intro x; exact R.mul_assoc _ _ _
          _ = R.finSum k (fun x => R.mul (uPad x) (R.finSum k (fun y => R.mul (A x y) (HF.conj (A z y))))) := by
            rw [R.finSum_swap]
            apply R.finSum_ext; intro x; exact (R.finSum_mul_left k _ _).symm
          _ = R.finSum k (fun x => R.mul (uPad x) (if x.val = z.val then R.neg R.one else R.zero)) := by
            apply R.finSum_ext; intro x
            have h1 := congrFun (congrFun hHSD.1 x) z
            dsimp only [matMul] at h1
            rw [h1]
          _ = R.neg (uPad z) := by
            apply R.finSum_single z (R.neg (uPad z))
            · simp only [↓reduceIte]; rw [R.mul_neg, R.mul_one]
            · intro x hne
              have hv : x.val ≠ z.val := fun h => hne (Fin.ext h)
              simp only [hv, ↓reduceIte]; exact R.mul_zero _
      let vComp : Vec F s := fun q => HF.conj (w (cComp.fn q))
      have hvComp_ker : ∀ p : Fin s,
          R.finSum s (fun q => R.mul (submatrix A rComp cComp p q) (vComp q)) = R.zero := by
        intro p
        have hzr : inEmb rE (rComp.fn p) = false := by
          have h1 : inEmb rComp (rComp.fn p) = true := (inEmb_iff rComp _).mpr ⟨p, rfl⟩
          rw [hrComp_mem] at h1; dsimp only [pRC] at h1
          cases h : inEmb rE (rComp.fn p) <;> simp_all
        have hzero_z : R.finSum k (fun y => R.mul (w y) (HF.conj (A (rComp.fn p) y))) = R.zero := by
          rw [hwAdag (rComp.fn p), huPad_out _ hzr, R.neg_zero]
        have hrestrict : R.finSum s (fun q => R.mul (w (cComp.fn q)) (HF.conj (A (rComp.fn p) (cComp.fn q)))) = R.zero := by
          have hrw := finSum_restrict_incEmb R cComp
            (fun y => R.mul (w y) (HF.conj (A (rComp.fn p) y)))
            (fun y hy => by dsimp only; rw [hw_on_cE y hy, R.zero_mul])
          rw [← hrw]
          exact hzero_z
        have hconj := congrArg HF.conj hrestrict
        change HF.conj (R.finSum s _) = HF.conj HF.zero at hconj
        rw [HF.conj_zero, HF.conj_finSum] at hconj
        rw [← hconj]
        apply R.finSum_ext; intro q
        change R.mul (A (rComp.fn p) (cComp.fn q)) (HF.conj (w (cComp.fn q))) =
               HF.conj (HF.mul (w (cComp.fn q)) (HF.conj (A (rComp.fn p) (cComp.fn q))))
        rw [HF.conj_mul, HF.conj_conj]
        exact R.mul_comm _ _
      have ⟨Ms, hMs⟩ := hHalf s hs1 hsHalf rComp cComp
      have hvComp0 : ∀ q : Fin s, vComp q = R.zero :=
        right_nonsingular_of_twoSidedInv R hMs vComp hvComp_ker
      have hw0 : ∀ y : Fin k, w y = R.zero := by
        intro y
        cases hy : inEmb cComp y
        · exact hw_on_cE y hy
        · have ⟨q, hq⟩ := (inEmb_iff cComp y).mp hy
          rw [← hq, ← HF.conj_conj (w (cComp.fn q))]
          change HF.conj (vComp q) = HF.zero
          rw [hvComp0 q]; exact HF.conj_zero
      intro i0
      change u i0 = R.zero
      rw [← huPad_at i0, ← R.neg_neg (uPad (rE.fn i0)), ← hwAdag (rE.fn i0)]
      rw [R.finSum_ext (g := fun _ => R.zero) (fun y => by rw [hw0 y, R.zero_mul]),
          R.finSum_zero_fn, R.neg_zero]

/-! ## Formal Bridge Theorems: Hermitian Self-Dual `[2k, k, k+1]_{q^2}` MDS `⟹` `AME(2k, q)` & `AME(2k-1, q)` -/

def hermInner {F : Type} (HF : HermitianFieldSpec F) {n : Nat} (u v : Vec F n) : F :=
  HF.toCommRingSpec.finSum n (fun i => HF.toCommRingSpec.mul (u i) (HF.conj (v i)))

def hammingWeight {F : Type} [DecidableEq F] (zero : F) {n : Nat} (v : Vec F n) : Nat :=
  countFin n (fun i => decide (v i ≠ zero))

structure PureHermitianQuantumCode {F : Type} [DecidableEq F]
    (HF : HermitianFieldSpec F) (n d_min : Nat) where
  C_iso : Vec F n → Prop
  C_dual : Vec F n → Prop
  zero_mem : C_iso (fun _ => HF.zero)
  add_mem : ∀ u v, C_iso u → C_iso v → C_iso (fun i => HF.add (u i) (v i))
  smul_mem : ∀ (a : F) u, C_iso u → C_iso (fun i => HF.mul a (u i))
  isotropic : ∀ u v, C_iso u → C_iso v → hermInner HF u v = HF.zero
  dual_iff : ∀ w, C_dual w ↔ (∀ c, C_iso c → hermInner HF c w = HF.zero)
  pure_distance : ∀ w, C_dual w → (∃ i : Fin n, w i ≠ HF.zero) → hammingWeight HF.zero w ≥ d_min

def StabilizerAME {F : Type} [DecidableEq F] (HF : HermitianFieldSpec F) (n : Nat) : Type :=
  PureHermitianQuantumCode HF n (n / 2 + 1)

def sysCodeword {F : Type} (R : CommRingSpec F) {k : Nat} (A : Mat F k k) (u : Vec F k) :
    Vec F (2 * k) :=
  fun idx =>
    if h : idx.val < k then u ⟨idx.val, h⟩
    else R.finSum k (fun i => R.mul (u i) (A i ⟨idx.val - k, by omega⟩))

private theorem finSum_split_2k {F : Type} (R : CommRingSpec F) (k : Nat) (f : Fin (2 * k) → F) :
    R.finSum (2 * k) f =
    R.add (R.finSum k (fun i => f ⟨i.val, by omega⟩))
          (R.finSum k (fun j => f ⟨k + j.val, by omega⟩)) := by
  have hgen : ∀ (m : Nat) (g : Fin (k + m) → F),
      R.finSum (k + m) g =
      R.add (R.finSum k (fun i => g ⟨i.val, by omega⟩))
            (R.finSum m (fun j => g ⟨k + j.val, by omega⟩)) := by
    intro m
    induction m with
    | zero => intro g; simp only [CommRingSpec.finSum, R.add_zero]; rfl
    | succ m' ih =>
      intro g
      change R.finSum ((k + m') + 1) g = _
      simp only [CommRingSpec.finSum]
      rw [ih (fun x => g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩), R.add_assoc]
  rw [finSum_cast R (by omega : 2 * k = k + k) f, hgen k]

theorem sysCodeword_mds_distance {F : Type} [DecidableEq F] (HF : HermitianFieldSpec F) {k : Nat}
    (A : Mat F k k)
    (hMinors : ∀ (r : Nat), 1 ≤ r → r ≤ k →
      ∀ (rE cE : IncEmb r k) (u : Vec F r),
        (∀ j : Fin r, HF.toCommRingSpec.finSum r (fun i => HF.toCommRingSpec.mul (u i) (submatrix A rE cE i j)) = HF.zero) →
        ∀ i : Fin r, u i = HF.zero)
    (u : Vec F k) (i_nz : Fin k) (hunz : u i_nz ≠ HF.zero) :
    hammingWeight HF.zero (sysCodeword HF.toCommRingSpec A u) ≥ k + 1 := by
  let R := HF.toCommRingSpec
  let c := sysCodeword R A u
  let v : Vec F k := fun j => R.finSum k (fun i => R.mul (u i) (A i j))
  let pL : Fin k → Bool := fun i => decide (u i ≠ HF.zero)
  let pR : Fin k → Bool := fun j => decide (v j ≠ HF.zero)
  let r := countFin k pL
  have hr1 : 1 ≤ r := countFin_pos_of_true i_nz (decide_eq_true hunz)
  have hrk : r ≤ k := by have h := countFin_complement k pL; omega
  have hwt_split : hammingWeight HF.zero (sysCodeword R A u) = r + countFin k pR := by
    unfold hammingWeight
    rw [countFin_split_2k k]
    have hL : countFin k (fun i : Fin k => decide (sysCodeword R A u ⟨i.val, by omega⟩ ≠ HF.zero)) = r := by
      apply countFin_ext; intro i; dsimp only [sysCodeword, pL]; simp only [i.isLt, ↓reduceDIte]
    have hR : countFin k (fun j : Fin k => decide (sysCodeword R A u ⟨k + j.val, by omega⟩ ≠ HF.zero)) = countFin k pR := by
      apply countFin_ext; intro j
      have hnk : ¬ (k + j.val < k) := by omega
      have hsub : k + j.val - k = j.val := by omega
      dsimp only [sysCodeword, pR, v]
      simp only [hnk, ↓reduceDIte]
      have hfin : (⟨k + j.val - k, by omega⟩ : Fin k) = j := Fin.ext hsub
      rw [hfin]
    rw [hL, hR]
  apply Classical.byContradiction
  intro hlt_k1
  have hwt_le : r + countFin k pR ≤ k := by dsimp only [R] at hwt_split; omega
  let pZeroR : Fin k → Bool := fun j => !(pR j)
  have hzeroLen : countFin k pZeroR = k - countFin k pR := by
    have h := countFin_complement k pR; dsimp only [pZeroR]; omega
  have hr_le_z : r ≤ countFin k pZeroR := by omega
  let rE : IncEmb r k := incEmbOfPred k pL
  let cFull : IncEmb (countFin k pZeroR) k := incEmbOfPred k pZeroR
  let cE : IncEmb r k := {
    fn := fun j => cFull.fn ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr_le_z⟩
    strictMono := fun j1 j2 hj => cFull.strictMono _ _ hj
  }
  let uSub : Vec F r := fun i => u (rE.fn i)
  have huSub_ker : ∀ j : Fin r, R.finSum r (fun i => R.mul (uSub i) (submatrix A rE cE i j)) = HF.zero := by
    intro j
    have hnpR : pZeroR (cE.fn j) = true := (incEmbOfPred_spec k pZeroR).1 ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr_le_z⟩
    have hv0 : v (cE.fn j) = HF.zero := by
      dsimp only [pZeroR, pR] at hnpR
      by_cases hne : v (cE.fn j) ≠ HF.zero
      · simp [hne] at hnpR
      · exact Classical.not_not.mp hne
    rw [← hv0]
    dsimp only [v]
    symm
    apply finSum_restrict_incEmb R rE (fun i => R.mul (u i) (A i (cE.fn j)))
    intro x hx
    have hnpL : pL x = false := by
      cases hp : pL x
      · rfl
      · have ⟨i0, hi0⟩ := (incEmbOfPred_spec k pL).2 x hp
        have htr : inEmb rE x = true := (inEmb_iff rE x).mpr ⟨i0, hi0⟩
        rw [htr] at hx; contradiction
    have hu0 : u x = R.zero := by
      dsimp only [pL] at hnpL
      by_cases hne : u x ≠ HF.zero
      · simp [hne] at hnpL
      · exact Classical.not_not.mp hne
    rw [hu0, R.zero_mul]
  have huSub0 := hMinors r hr1 hrk rE cE uSub huSub_ker
  have ⟨idx0, hidx0⟩ := (incEmbOfPred_spec k pL).2 i_nz (decide_eq_true hunz)
  have hzero_inz : u i_nz = HF.zero := by
    have h := huSub0 idx0
    dsimp only [uSub] at h
    rw [hidx0] at h
    exact h
  exact hunz hzero_inz

def hsd_mds_implies_ame_even {F : Type} [DecidableEq F] (HF : HermitianFieldSpec F) {k : Nat}
    (A : Mat F k k) (hHSD : IsHermitianSelfDualSys HF A)
    (hMinors : ∀ (r : Nat), 1 ≤ r → r ≤ k →
      ∀ (rE cE : IncEmb r k) (u : Vec F r),
        (∀ j : Fin r, HF.toCommRingSpec.finSum r (fun i => HF.toCommRingSpec.mul (u i) (submatrix A rE cE i j)) = HF.zero) →
        ∀ i : Fin r, u i = HF.zero) :
    StabilizerAME HF (2 * k) :=
  let R := HF.toCommRingSpec
  let C (w : Vec F (2 * k)) : Prop := ∃ u : Vec F k, w = sysCodeword R A u
  have hiso : ∀ u v : Vec F k, hermInner HF (sysCodeword R A u) (sysCodeword R A v) = R.zero := by
    intro u v
    unfold hermInner
    rw [finSum_split_2k R k]
    have hL : R.finSum k (fun i : Fin k =>
        R.mul (sysCodeword R A u ⟨i.val, by omega⟩) (HF.conj (sysCodeword R A v ⟨i.val, by omega⟩))) =
        R.finSum k (fun i => R.mul (u i) (HF.conj (v i))) := by
      apply R.finSum_ext; intro i
      simp only [sysCodeword, i.isLt, ↓reduceDIte]
    have hR : R.finSum k (fun j : Fin k =>
        R.mul (sysCodeword R A u ⟨k + j.val, by omega⟩) (HF.conj (sysCodeword R A v ⟨k + j.val, by omega⟩))) =
        R.neg (R.finSum k (fun i => R.mul (u i) (HF.conj (v i)))) := by
      have hR1 : R.finSum k (fun j : Fin k =>
          R.mul (sysCodeword R A u ⟨k + j.val, by omega⟩) (HF.conj (sysCodeword R A v ⟨k + j.val, by omega⟩))) =
          R.finSum k (fun j : Fin k =>
            R.mul (R.finSum k (fun i => R.mul (u i) (A i j)))
                  (HF.conj (R.finSum k (fun l => R.mul (v l) (A l j))))) := by
        apply R.finSum_ext; intro j
        have hnk : ¬ (k + j.val < k) := by omega
        have hsub : k + j.val - k = j.val := by omega
        dsimp only [sysCodeword]
        simp only [hnk, ↓reduceDIte]
        have hfin : (⟨k + j.val - k, by omega⟩ : Fin k) = j := Fin.ext hsub
        rw [hfin]
      rw [hR1]
      calc R.finSum k (fun j => R.mul (R.finSum k (fun i => R.mul (u i) (A i j)))
                                      (HF.conj (R.finSum k (fun l => R.mul (v l) (A l j)))))
        _ = R.finSum k (fun j => R.finSum k (fun i => R.finSum k (fun l =>
              R.mul (u i) (R.mul (HF.conj (v l)) (R.mul (A i j) (HF.conj (A l j))))))) := by
          apply R.finSum_ext; intro j
          rw [HF.conj_finSum, R.finSum_mul_right]
          apply R.finSum_ext; intro i
          rw [R.finSum_mul_left]
          apply R.finSum_ext; intro l
          change R.mul (R.mul (u i) (A i j)) (HF.conj (HF.mul (v l) (A l j))) = _
          rw [HF.conj_mul]
          change R.mul (R.mul (u i) (A i j)) (R.mul (HF.conj (v l)) (HF.conj (A l j))) = _
          rw [R.mul_assoc (u i) (A i j) _,
              ← R.mul_assoc (A i j) (HF.conj (v l)) (HF.conj (A l j)),
              R.mul_comm (A i j) (HF.conj (v l)),
              R.mul_assoc (HF.conj (v l)) (A i j) (HF.conj (A l j))]
        _ = R.finSum k (fun i => R.finSum k (fun j => R.finSum k (fun l =>
              R.mul (u i) (R.mul (HF.conj (v l)) (R.mul (A i j) (HF.conj (A l j))))))) := by
          rw [R.finSum_swap]
        _ = R.finSum k (fun i => R.finSum k (fun l =>
              R.mul (u i) (R.mul (HF.conj (v l)) (matMul R A (fun r s => HF.conj (A s r)) i l)))) := by
          apply R.finSum_ext; intro i
          rw [R.finSum_swap]
          apply R.finSum_ext; intro l
          rw [← R.finSum_mul_left, ← R.finSum_mul_left]
          rfl
        _ = R.neg (R.finSum k (fun i => R.mul (u i) (HF.conj (v i)))) := by
          rw [hHSD.1, R.finSum_neg]
          apply R.finSum_ext; intro i
          apply R.finSum_single i (R.neg (R.mul (u i) (HF.conj (v i))))
          · simp only [↓reduceIte]; rw [R.mul_neg, R.mul_one, R.mul_neg]
          · intro l hne
            have hv : i.val ≠ l.val := fun h => hne (Fin.ext h.symm)
            simp only [hv, ↓reduceIte]; rw [R.mul_zero, R.mul_zero]
    rw [hL, hR, R.add_right_neg]
  { C_iso := C
    C_dual := C
    zero_mem := ⟨fun _ => R.zero, by
      funext idx; dsimp only [sysCodeword]
      split
      · rfl
      · symm; rw [R.finSum_ext (g := fun _ => R.zero) (fun _ => R.zero_mul _), R.finSum_zero_fn]⟩
    add_mem := fun _ _ ⟨u1, hu1⟩ ⟨u2, hu2⟩ => ⟨fun i => R.add (u1 i) (u2 i), by
      subst hu1; subst hu2; funext idx; dsimp only [sysCodeword]
      split
      · rfl
      · rw [← R.finSum_add]; apply R.finSum_ext; intro i; exact (R.right_distrib _ _ _).symm⟩
    smul_mem := fun a _ ⟨u, hu⟩ => ⟨fun i => R.mul a (u i), by
      subst hu; funext idx; dsimp only [sysCodeword]
      split
      · rfl
      · rw [R.finSum_mul_left]; apply R.finSum_ext; intro i; exact (R.mul_assoc _ _ _).symm⟩
    isotropic := fun _ _ ⟨u, hu⟩ ⟨v, hv⟩ => by subst hu; subst hv; exact hiso u v
    dual_iff := fun w => by
      constructor
      · intro ⟨v, hv⟩ _ ⟨u, hu⟩; subst hv; subst hu; exact hiso u v
      · intro hw
        let x : Vec F k := fun i => w ⟨i.val, by omega⟩
        let y : Vec F k := fun j => w ⟨k + j.val, by omega⟩
        have hx_eq : ∀ i : Fin k, HF.conj (x i) = R.neg (R.finSum k (fun j => R.mul (A i j) (HF.conj (y j)))) := by
          intro i
          let ei : Vec F k := fun l => if l.val = i.val then R.one else R.zero
          have h0 : hermInner HF (sysCodeword R A ei) w = R.zero := hw (sysCodeword R A ei) ⟨ei, rfl⟩
          unfold hermInner at h0
          rw [finSum_split_2k R k] at h0
          have hL : R.finSum k (fun l : Fin k =>
              R.mul (sysCodeword R A ei ⟨l.val, by omega⟩) (HF.conj (w ⟨l.val, by omega⟩))) = HF.conj (x i) := by
            apply R.finSum_single i (HF.conj (x i))
            · dsimp only [sysCodeword, ei, x]
              rw [dif_pos i.isLt, if_pos rfl, R.one_mul]
            · intro l hne
              have hv : l.val ≠ i.val := fun h => hne (Fin.ext h)
              dsimp only [sysCodeword, ei]
              rw [dif_pos l.isLt, if_neg hv, R.zero_mul]
          have hR : R.finSum k (fun j : Fin k =>
              R.mul (sysCodeword R A ei ⟨k + j.val, by omega⟩) (HF.conj (w ⟨k + j.val, by omega⟩))) =
              R.finSum k (fun j => R.mul (A i j) (HF.conj (y j))) := by
            apply R.finSum_ext; intro j
            have hnk : ¬ (k + j.val < k) := by omega
            have hsub : k + j.val - k = j.val := by omega
            dsimp only [sysCodeword, y]
            rw [dif_neg hnk]
            have hfin : (⟨k + j.val - k, by omega⟩ : Fin k) = j := Fin.ext hsub
            rw [hfin]
            congr 1
            apply R.finSum_single i (A i j)
            · dsimp only [ei]; rw [if_pos rfl, R.one_mul]
            · intro l hne
              have hv : l.val ≠ i.val := fun h => hne (Fin.ext h)
              dsimp only [ei]; rw [if_neg hv, R.zero_mul]
          rw [hL, hR] at h0
          have h1 := congrArg (fun z => R.add z (R.neg (R.finSum k (fun j => R.mul (A i j) (HF.conj (y j)))))) h0
          dsimp only at h1
          rw [R.add_assoc, R.add_right_neg, R.add_zero, R.zero_add] at h1
          exact h1
        have hxA_eq_y : ∀ l : Fin k, R.finSum k (fun i => R.mul (x i) (A i l)) = y l := by
          intro l
          have hxi : ∀ i : Fin k, x i = R.neg (R.finSum k (fun j => R.mul (HF.conj (A i j)) (y j))) := by
            intro i
            rw [← HF.conj_conj (x i), hx_eq i]
            change HF.conj (HF.neg (R.finSum k _)) = _
            rw [HF.conj_neg, HF.conj_finSum]
            congr 1; apply R.finSum_ext; intro j
            change HF.conj (HF.mul (A i j) (HF.conj (y j))) = _
            rw [HF.conj_mul, HF.conj_conj]
          calc R.finSum k (fun i => R.mul (x i) (A i l))
            _ = R.neg (R.finSum k (fun i => R.finSum k (fun j => R.mul (y j) (R.mul (HF.conj (A i j)) (A i l))))) := by
              rw [R.finSum_neg]
              apply R.finSum_ext; intro i
              rw [hxi i, R.neg_mul, R.finSum_mul_right]
              congr 1; apply R.finSum_ext; intro j
              rw [← R.mul_assoc, R.mul_comm (HF.conj (A i j)) (y j), R.mul_assoc]
            _ = R.neg (R.finSum k (fun j => R.mul (y j) (matMul R (fun r s => HF.conj (A s r)) A j l))) := by
              congr 1; rw [R.finSum_swap]
              apply R.finSum_ext; intro j; exact (R.finSum_mul_left k _ _).symm
            _ = y l := by
              rw [hHSD.2]
              have hneg : R.finSum k (fun j : Fin k => R.mul (y j) (if j.val = l.val then R.neg R.one else R.zero)) =
                          R.neg (y l) := by
                apply R.finSum_single l (R.neg (y l))
                · rw [if_pos rfl, R.mul_neg, R.mul_one]
                · intro j hne
                  have hv : j.val ≠ l.val := fun h => hne (Fin.ext h)
                  rw [if_neg hv, R.mul_zero]
              rw [hneg, R.neg_neg]
        refine ⟨x, ?_⟩
        funext idx; dsimp only [sysCodeword]
        by_cases hlt : idx.val < k
        · rw [dif_pos hlt]
        · rw [dif_neg hlt, hxA_eq_y ⟨idx.val - k, by omega⟩]
          dsimp only [y]
          congr 1; apply Fin.ext; dsimp only; omega
    pure_distance := fun w ⟨u, hu⟩ ⟨idx, hnz⟩ => by
      subst hu
      have ⟨i_nz, hunz⟩ : ∃ i : Fin k, u i ≠ HF.zero := by
        apply Classical.byContradiction
        intro hall0
        have hu0 : ∀ i : Fin k, u i = R.zero := fun i =>
          Classical.not_not.mp (fun h => hall0 ⟨i, h⟩)
        apply hnz
        dsimp only [sysCodeword]
        split
        · exact hu0 _
        · rw [R.finSum_ext (g := fun _ => R.zero) (fun i => by rw [hu0 i, R.zero_mul])]
          exact R.finSum_zero_fn k
      have hd := sysCodeword_mds_distance HF A hMinors u i_nz hunz
      have hdiv : (2 * k) / 2 + 1 = k + 1 := by omega
      rw [hdiv]; exact hd }

def punctureLast {F : Type} {k : Nat} (w : Vec F (2 * k)) : Vec F (2 * k - 1) :=
  fun i => w ⟨i.val, by omega⟩

def hsd_mds_implies_ame_odd {F : Type} [DecidableEq F] (HF : HermitianFieldSpec F) {k : Nat}
    (hk : k ≥ 1)
    (A : Mat F k k) (hHSD : IsHermitianSelfDualSys HF A)
    (hMinors : ∀ (r : Nat), 1 ≤ r → r ≤ k →
      ∀ (rE cE : IncEmb r k) (u : Vec F r),
        (∀ j : Fin r, HF.toCommRingSpec.finSum r (fun i => HF.toCommRingSpec.mul (u i) (submatrix A rE cE i j)) = HF.zero) →
        ∀ i : Fin r, u i = HF.zero) :
    StabilizerAME HF (2 * k - 1) :=
  let R := HF.toCommRingSpec
  let evenAME := hsd_mds_implies_ame_even HF A hHSD hMinors
  let last2k : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  let C_short (v : Vec F (2 * k - 1)) : Prop :=
    ∃ c : Vec F (2 * k), evenAME.C_iso c ∧ c last2k = R.zero ∧ v = punctureLast c
  let C_punct (v : Vec F (2 * k - 1)) : Prop :=
    ∃ c : Vec F (2 * k), evenAME.C_iso c ∧ v = punctureLast c
  have hInnerSplit : ∀ c w : Vec F (2 * k),
      hermInner HF c w =
      R.add (hermInner HF (punctureLast c) (punctureLast w))
            (R.mul (c last2k) (HF.conj (w last2k))) := by
    intro c w
    unfold hermInner
    rw [finSum_cast R (by omega : 2 * k = (2 * k - 1) + 1)]
    rfl
  have hPivot : ∃ c0 : Vec F (2 * k), evenAME.C_iso c0 ∧ c0 last2k = R.one := by
    let r0 : Fin k := ⟨0, by omega⟩
    let ck1 : Fin k := ⟨k - 1, by omega⟩
    have ha_nz : A r0 ck1 ≠ R.zero := by
      intro ha0
      let rE1 : IncEmb 1 k := { fn := fun _ => r0, strictMono := fun i j h => by omega }
      let cE1 : IncEmb 1 k := { fn := fun _ => ck1, strictMono := fun i j h => by omega }
      have hker := hMinors 1 (Nat.le_refl 1) hk rE1 cE1 (fun _ => R.one) (by
        intro j; dsimp only [CommRingSpec.finSum, submatrix, rE1, cE1]
        rw [ha0, R.mul_zero, R.zero_add])
      exact HF.zero_ne_one (hker ⟨0, by omega⟩).symm
    let u0 : Vec F k := fun i => if i.val = 0 then HF.inv (A r0 ck1) else R.zero
    let c0 := sysCodeword R A u0
    refine ⟨c0, ⟨u0, rfl⟩, ?_⟩
    dsimp only [c0, sysCodeword, last2k]
    have hnk : ¬ (2 * k - 1 < k) := by omega
    rw [dif_neg hnk]
    have hck : (⟨2 * k - 1 - k, by omega⟩ : Fin k) = ck1 := Fin.ext (by dsimp [ck1]; omega)
    rw [hck]
    apply R.finSum_single r0 R.one
    · dsimp only [u0, r0]; rw [if_pos rfl]; exact HF.inv_mul_cancel ha_nz
    · intro i hne
      have hv : i.val ≠ 0 := fun h => hne (Fin.ext h)
      dsimp only [u0]; rw [if_neg hv, R.zero_mul]
  { C_iso := C_short
    C_dual := C_punct
    zero_mem := ⟨fun _ => R.zero, evenAME.zero_mem, rfl, rfl⟩
    add_mem := fun _ _ ⟨c1, hc1, hz1, hv1⟩ ⟨c2, hc2, hz2, hv2⟩ =>
      ⟨fun i => R.add (c1 i) (c2 i), evenAME.add_mem c1 c2 hc1 hc2,
       by dsimp only; rw [hz1, hz2, R.zero_add],
       by subst hv1; subst hv2; rfl⟩
    smul_mem := fun a _ ⟨c, hc, hz, hv⟩ =>
      ⟨fun i => R.mul a (c i), evenAME.smul_mem a c hc,
       by dsimp only; rw [hz, R.mul_zero],
       by subst hv; rfl⟩
    isotropic := fun _ _ ⟨c1, hc1, hz1, hv1⟩ ⟨c2, hc2, _, hv2⟩ => by
      subst hv1; subst hv2
      have h0 : hermInner HF c1 c2 = R.zero := evenAME.isotropic c1 c2 hc1 hc2
      rw [hInnerSplit c1 c2, hz1, R.zero_mul, R.add_zero] at h0
      exact h0
    dual_iff := fun w => by
      constructor
      · intro ⟨cw, hcw, hvw⟩ _ ⟨cs, hcs, hzs, hvs⟩
        subst hvw; subst hvs
        have h0 : hermInner HF cs cw = R.zero := evenAME.isotropic cs cw hcs hcw
        rw [hInnerSplit cs cw, hzs, R.zero_mul, R.add_zero] at h0
        exact h0
      · intro hw
        have ⟨c0, hc0, hc0_last⟩ := hPivot
        let alpha := R.neg (hermInner HF (punctureLast c0) w)
        let wExt : Vec F (2 * k) := fun idx =>
          if hlt : idx.val < 2 * k - 1 then w ⟨idx.val, hlt⟩ else HF.conj alpha
        have hwExt_punct : punctureLast wExt = w := by
          funext i; dsimp only [punctureLast, wExt]; rw [dif_pos i.isLt]
        have hwExt_last : wExt last2k = HF.conj alpha := by
          dsimp only [wExt, last2k]
          have h : ¬ (2 * k - 1 < 2 * k - 1) := Nat.lt_irrefl _
          rw [dif_neg h]
        have hwExt_c0 : hermInner HF c0 wExt = R.zero := by
          rw [hInnerSplit c0 wExt, hwExt_punct, hwExt_last, hc0_last, HF.conj_conj, R.one_mul]
          exact R.add_right_neg _
        have hwExt_dual : evenAME.C_dual wExt := by
          rw [evenAME.dual_iff]
          intro c hc
          let lam := c last2k
          let cs : Vec F (2 * k) := fun idx => R.sub (c idx) (R.mul lam (c0 idx))
          have hcs_mem : evenAME.C_iso cs := by
            have hsmul := evenAME.smul_mem (R.neg lam) c0 hc0
            have heq : (fun i => HF.mul (R.neg lam) (c0 i)) = (fun i => R.neg (R.mul lam (c0 i))) := by
              funext i; exact R.neg_mul _ _
            rw [heq] at hsmul
            exact evenAME.add_mem c _ hc hsmul
          have hcs_last : cs last2k = R.zero := by
            dsimp only [cs, lam, CommRingSpec.sub]; rw [hc0_last, R.mul_one, R.add_right_neg]
          have hcs_orth : hermInner HF cs wExt = R.zero := by
            rw [hInnerSplit cs wExt, hcs_last, R.zero_mul, R.add_zero, hwExt_punct]
            exact hw (punctureLast cs) ⟨cs, hcs_mem, hcs_last, rfl⟩
          have hlin : hermInner HF c wExt = R.add (hermInner HF cs wExt) (R.mul lam (hermInner HF c0 wExt)) := by
            unfold hermInner
            rw [R.finSum_mul_left, ← R.finSum_add]
            apply R.finSum_ext; intro idx
            dsimp only [cs, CommRingSpec.sub]
            rw [← R.mul_assoc, ← R.right_distrib, R.add_assoc, R.add_left_neg, R.add_zero]
          rw [hlin, hcs_orth, hwExt_c0, R.mul_zero, R.add_zero]
        refine ⟨wExt, hwExt_dual, hwExt_punct.symm⟩
    pure_distance := fun w ⟨c, hc, hw⟩ ⟨idx0, hnz⟩ => by
      have hc_nz : ∃ j : Fin (2 * k), c j ≠ HF.zero := ⟨⟨idx0.val, by omega⟩, by
        rw [hw] at hnz; exact hnz⟩
      have hdc : hammingWeight HF.zero c ≥ (2 * k) / 2 + 1 := evenAME.pure_distance c hc hc_nz
      have hdrop : hammingWeight HF.zero c ≤ hammingWeight HF.zero (punctureLast c) + 1 := by
        unfold hammingWeight
        rw [countFin_cast (by omega : 2 * k = (2 * k - 1) + 1)]
        dsimp only [countFin, punctureLast]
        split <;> omega
      rw [hw]
      omega }

/-! ## Certified Half-Depth Schur-Tree Kernel Verifier (`r ≤ ⌊k / 2⌋`) -/

def hsdSumLoop (c : Fq2Cert) {k : Nat} (A : Mat (Fq2Elem c) k k)
    (i j : Fin k) (target : Nat) : Nat → Nat → Nat → Bool
  | 0, s1, s2 => (s1 == target) && (s2 == target)
  | t + 1, s1, s2 =>
    if ht : t < k then
      let p1 := zMul c.m (A i ⟨t, ht⟩).val (zConj c.m c.q (A j ⟨t, ht⟩).val)
      let p2 := zMul c.m (zConj c.m c.q (A ⟨t, ht⟩ i).val) (A ⟨t, ht⟩ j).val
      hsdSumLoop c A i j target t (zAdd c.m c.zt s1 p1) (zAdd c.m c.zt s2 p2)
    else false

def checkHsdBothBool (c : Fq2Cert) (k : Nat) (A : Mat (Fq2Elem c) k k) : Bool :=
  let negOne := zNeg c.m c.charTwo 1
  allFinBool k (fun i =>
    allFinBool k (fun j =>
      if hi : i < k then
        if hj : j < k then
          let target := if i == j then negOne else 0
          hsdSumLoop c A ⟨i, hi⟩ ⟨j, hj⟩ target k 0 0
        else true
      else true))

private theorem checkHsdBothBool_sound_aux (c : Fq2Cert) (HF : HermitianFieldSpec (Fq2Elem c))
    (hzero : HF.zero.val = 0)
    (hneg1 : (HF.neg HF.one).val = zNeg c.m c.charTwo 1)
    (hadd : ∀ a b : Fq2Elem c, (HF.add a b).val = zAdd c.m c.zt a.val b.val)
    (hmul : ∀ a b : Fq2Elem c, (HF.mul a b).val = zMul c.m a.val b.val)
    (hconj : ∀ a : Fq2Elem c, (HF.conj a).val = zConj c.m c.q a.val)
    (k : Nat) (A : Mat (Fq2Elem c) k k)
    (hhsd : checkHsdBothBool c k A = true) :
    IsHermitianSelfDualSys HF A := by
  let R := HF.toCommRingSpec
  unfold checkHsdBothBool at hhsd
  have hloop : ∀ (i j : Fin k) (cnt s1 s2 : Nat) (hcnt : cnt ≤ k),
      hsdSumLoop c A i j (if i.val == j.val then zNeg c.m c.charTwo 1 else 0) cnt s1 s2 = true →
      ∀ (f1 f2 : Fq2Elem c), f1.val = s1 → f2.val = s2 →
        (R.add f1 (R.finSum cnt (fun t => R.mul (A i ⟨t.val, Nat.lt_of_lt_of_le t.isLt hcnt⟩) (HF.conj (A j ⟨t.val, Nat.lt_of_lt_of_le t.isLt hcnt⟩))))).val =
          (if i.val == j.val then zNeg c.m c.charTwo 1 else 0) ∧
        (R.add f2 (R.finSum cnt (fun t => R.mul (HF.conj (A ⟨t.val, Nat.lt_of_lt_of_le t.isLt hcnt⟩ i)) (A ⟨t.val, Nat.lt_of_lt_of_le t.isLt hcnt⟩ j)))).val =
          (if i.val == j.val then zNeg c.m c.charTwo 1 else 0) := by
    intro i j cnt
    induction cnt with
    | zero =>
      intro s1 s2 _ hs f1 f2 hf1 hf2
      unfold hsdSumLoop at hs
      simp only [CommRingSpec.finSum, R.add_zero]
      rw [hf1, hf2]
      cases h1 : (s1 == if i.val == j.val then zNeg c.m c.charTwo 1 else 0) <;>
      cases h2 : (s2 == if i.val == j.val then zNeg c.m c.charTwo 1 else 0)
      · rw [h1] at hs; contradiction
      · rw [h1] at hs; contradiction
      · rw [h1, h2] at hs; contradiction
      · exact ⟨LawfulBEq.eq_of_beq h1, LawfulBEq.eq_of_beq h2⟩
    | succ t ih =>
      intro s1 s2 htk hs f1 f2 hf1 hf2
      unfold hsdSumLoop at hs
      have htl : t < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) htk
      have htk' : t ≤ k := Nat.le_of_lt htl
      rw [dif_pos htl] at hs
      let term1 : Fq2Elem c := R.mul (A i ⟨t, htl⟩) (HF.conj (A j ⟨t, htl⟩))
      let term2 : Fq2Elem c := R.mul (HF.conj (A ⟨t, htl⟩ i)) (A ⟨t, htl⟩ j)
      let f1' := R.add f1 term1
      let f2' := R.add f2 term2
      have hf1' : f1'.val = zAdd c.m c.zt s1 (zMul c.m (A i ⟨t, htl⟩).val (zConj c.m c.q (A j ⟨t, htl⟩).val)) := by
        dsimp only [f1', R, term1]; rw [hadd, hf1, hmul, hconj]
      have hf2' : f2'.val = zAdd c.m c.zt s2 (zMul c.m (zConj c.m c.q (A ⟨t, htl⟩ i).val) (A ⟨t, htl⟩ j).val) := by
        dsimp only [f2', R, term2]; rw [hadd, hf2, hmul, hconj]
      have ⟨hr1, hr2⟩ := ih _ _ htk' hs f1' f2' hf1' hf2'
      simp only [CommRingSpec.finSum]
      let S1 := R.finSum t (fun x => R.mul (A i ⟨x.val, Nat.lt_of_lt_of_le x.isLt htk'⟩) (HF.conj (A j ⟨x.val, Nat.lt_of_lt_of_le x.isLt htk'⟩)))
      let S2 := R.finSum t (fun x => R.mul (HF.conj (A ⟨x.val, Nat.lt_of_lt_of_le x.isLt htk'⟩ i)) (A ⟨x.val, Nat.lt_of_lt_of_le x.isLt htk'⟩ j))
      have hassoc1 : R.add f1 (R.add S1 term1) = R.add f1' S1 := by
        dsimp only [f1']; rw [R.add_comm S1 term1, ← R.add_assoc f1 term1 S1]
      have hassoc2 : R.add f2 (R.add S2 term2) = R.add f2' S2 := by
        dsimp only [f2']; rw [R.add_comm S2 term2, ← R.add_assoc f2 term2 S2]
      exact ⟨by change (R.add f1 (R.add S1 term1)).val = _; rw [hassoc1]; exact hr1,
             by change (R.add f2 (R.add S2 term2)).val = _; rw [hassoc2]; exact hr2⟩
  constructor
  · funext i j; apply Fin.ext
    have hij := allFinBool_sound (allFinBool_sound hhsd i.val i.isLt) j.val j.isLt
    dsimp only at hij
    rw [dif_pos i.isLt, dif_pos j.isLt] at hij
    have ⟨h1, _⟩ := hloop i j k 0 0 (Nat.le_refl k) hij R.zero R.zero hzero hzero
    rw [R.zero_add] at h1
    dsimp only [matMul]
    change (R.finSum k (fun t => R.mul (A i t) (HF.conj (A j t)))).val = _ at h1
    rw [h1]
    by_cases heq : i.val = j.val
    · have hbeq : (i.val == j.val) = true := beq_iff_eq.mpr heq
      rw [hbeq, if_pos rfl, if_pos heq]; exact hneg1.symm
    · have hbeq : (i.val == j.val) = false := beq_false_of_ne heq
      rw [hbeq, if_neg (fun h => Bool.noConfusion h), if_neg heq]; exact hzero.symm
  · funext i j; apply Fin.ext
    have hij := allFinBool_sound (allFinBool_sound hhsd i.val i.isLt) j.val j.isLt
    dsimp only at hij
    rw [dif_pos i.isLt, dif_pos j.isLt] at hij
    have ⟨_, h2⟩ := hloop i j k 0 0 (Nat.le_refl k) hij R.zero R.zero hzero hzero
    rw [R.zero_add] at h2
    dsimp only [matMul]
    change (R.finSum k (fun t => R.mul (HF.conj (A t i)) (A t j))).val = _ at h2
    rw [h2]
    by_cases heq : i.val = j.val
    · have hbeq : (i.val == j.val) = true := beq_iff_eq.mpr heq
      rw [hbeq, if_pos rfl, if_pos heq]; exact hneg1.symm
    · have hbeq : (i.val == j.val) = false := beq_false_of_ne heq
      rw [hbeq, if_neg (fun h => Bool.noConfusion h), if_neg heq]; exact hzero.symm

theorem checkHsdBothBool_sound (c : Fq2Cert) (hcert : checkFq2Cert c = true)
    (k : Nat) (A : Mat (Fq2Elem c) k k)
    (hhsd : checkHsdBothBool c k A = true) :
    IsHermitianSelfDualSys (buildHermitianField c hcert) A :=
  checkHsdBothBool_sound_aux c (buildHermitianField c hcert)
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) k A hhsd

/-! ### Certified Schur-Complement Half-Tree Checker (`1 ≤ s ≤ k / 2`) -/

def tabulateVec {m : Nat} (r : Nat) (v : Vec (Fin (m + 1)) r) : List (Fin (m + 1)) :=
  let rec loop : Nat → Nat → List (Fin (m + 1))
    | 0, _ => []
    | cnt + 1, idx =>
      if h : idx < r then
        let x := v ⟨idx, h⟩
        match Nat.beq (Nat.add x.val 1) 0 with
        | true => []
        | false => x :: loop cnt (Nat.add idx 1)
      else []
  loop r 0

def listToVec {m : Nat} (zero : Fin (m + 1)) (r : Nat) (L : List (Fin (m + 1))) : Vec (Fin (m + 1)) r :=
  fun i => L.getD i.val zero

theorem listToVec_tabulateVec {m : Nat} (zero : Fin (m + 1)) (r : Nat) (v : Vec (Fin (m + 1)) r) :
    listToVec zero r (tabulateVec r v) = v := by
  funext i
  dsimp only [listToVec, tabulateVec]
  suffices ∀ cnt start, start + cnt = r → start ≤ i.val →
      (tabulateVec.loop r v cnt start).getD (i.val - start) zero = v i by
    have h := this r 0 (Nat.zero_add r) (Nat.zero_le i.val)
    simp only [Nat.sub_zero] at h
    exact h
  intro cnt
  induction cnt with
  | zero => intro start hsum hle; have := i.isLt; omega
  | succ c' ih =>
    intro start hsum hle
    unfold tabulateVec.loop
    have hlt : start < r := by omega
    rw [dif_pos hlt]
    dsimp only
    have hforce : Nat.beq (Nat.add (v ⟨start, hlt⟩).val 1) 0 = false := rfl
    rw [hforce]; dsimp only
    by_cases heq : i.val = start
    · have h0 : i.val - start = 0 := by omega
      rw [h0]
      dsimp only [List.getD, List.get?, Option.getD]
      exact congrArg v (Fin.ext heq.symm)
    · obtain ⟨d, hd⟩ : ∃ d, i.val - start = d + 1 := ⟨i.val - (start + 1), by omega⟩
      rw [hd]; dsimp only [List.getD, List.get?]
      have hd2 : d = i.val - (start + 1) := by omega
      rw [hd2]
      exact ih (start + 1) (by omega) (by omega)

def tabulateMat {m : Nat} (r : Nat) (M : Mat (Fin (m + 1)) r r) : List (List (Fin (m + 1))) :=
  let rec loop : Nat → Nat → List (List (Fin (m + 1)))
    | 0, _ => []
    | cnt + 1, idx =>
      if h : idx < r then
        tabulateVec r (M ⟨idx, h⟩) :: loop cnt (Nat.add idx 1)
      else []
  loop r 0

def listsToMat {m : Nat} (zero : Fin (m + 1)) (r : Nat) (LL : List (List (Fin (m + 1)))) :
    Mat (Fin (m + 1)) r r :=
  fun i j => (LL.getD i.val []).getD j.val zero

theorem listsToMat_tabulateMat {m : Nat} (zero : Fin (m + 1)) (r : Nat) (M : Mat (Fin (m + 1)) r r) :
    listsToMat zero r (tabulateMat r M) = M := by
  funext i j
  dsimp only [listsToMat, tabulateMat]
  suffices ∀ cnt start, start + cnt = r → start ≤ i.val →
      ((tabulateMat.loop r M cnt start).getD (i.val - start) []).getD j.val zero = M i j by
    have h := this r 0 (Nat.zero_add r) (Nat.zero_le i.val)
    simp only [Nat.sub_zero] at h
    exact h
  intro cnt
  induction cnt with
  | zero => intro start hsum hle; have := i.isLt; omega
  | succ c' ih =>
    intro start hsum hle
    unfold tabulateMat.loop
    have hlt : start < r := by omega
    rw [dif_pos hlt]
    by_cases heq : i.val = start
    · have h0 : i.val - start = 0 := by omega
      rw [h0]
      change (tabulateVec r (M ⟨start, hlt⟩)).getD j.val zero = M i j
      have hv := congrFun (listToVec_tabulateVec zero r (M ⟨start, hlt⟩)) j
      dsimp only [listToVec] at hv
      rw [hv]
      exact congrFun (congrArg M (Fin.ext heq.symm)) j
    · obtain ⟨d, hd⟩ : ∃ d, i.val - start = d + 1 := ⟨i.val - (start + 1), by omega⟩
      rw [hd]; dsimp only [List.getD, List.get?]
      have hd2 : d = i.val - (start + 1) := by omega
      rw [hd2]
      exact ih (start + 1) (by omega) (by omega)

def snocEmb {r k : Nat} (emb : IncEmb r k) (nextIdx : Fin k)
    (hgt : ∀ t : Fin r, (emb.fn t).val < nextIdx.val) : IncEmb (r + 1) k where
  fn := fun t => if h : t.val < r then emb.fn ⟨t.val, h⟩ else nextIdx
  strictMono := fun t1 t2 h12 => by
    by_cases h2 : t2.val < r
    · have h1 : t1.val < r := by omega
      dsimp only
      rw [dif_pos h1, dif_pos h2]
      exact emb.strictMono ⟨t1.val, h1⟩ ⟨t2.val, h2⟩ h12
    · have h1 : t1.val < r := by omega
      dsimp only
      rw [dif_pos h1, dif_neg h2]
      exact hgt ⟨t1.val, h1⟩

theorem submatrix_snocEmb {F : Type} {k r : Nat} (A : Mat F k k)
    (rE cE : IncEmb r k) (iFin jFin : Fin k)
    (hri : ∀ t : Fin r, (rE.fn t).val < iFin.val)
    (hcj : ∀ t : Fin r, (cE.fn t).val < jFin.val) :
    submatrix A (snocEmb rE iFin hri) (snocEmb cE jFin hcj) =
    borderMatrix (submatrix A rE cE) (fun t => A (rE.fn t) jFin) (fun t => A iFin (cE.fn t)) (A iFin jFin) := by
  funext x y
  dsimp only [submatrix, snocEmb, borderMatrix]
  by_cases hx : x.val < r <;> by_cases hy : y.val < r <;> simp only [hx, hy, ↓reduceDIte]

def fastFinSum (c : Fq2Cert) (zero : Fq2Elem c) :
    (n : Nat) → (Fin n → Fq2Elem c) → Fq2Elem c
  | 0, _ => zero
  | n' + 1, f =>
    let prev := fastFinSum c zero n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let cur := f ⟨n', Nat.lt_succ_self n'⟩
    let v := zAdd c.m c.zt prev.val cur.val
    if h : v < c.m + 1 then ⟨v, h⟩ else zero

theorem fastFinSum_eq {c : Fq2Cert} (hcert : checkFq2Cert c = true) :
    ∀ (n : Nat) (f : Fin n → Fq2Elem c),
      fastFinSum c (buildHermitianField c hcert).zero n f =
      (buildHermitianField c hcert).toCommRingSpec.finSum n f := by
  let HF := buildHermitianField c hcert
  have hm := cert_m_pos hcert
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n' ih =>
    intro f
    simp only [fastFinSum, CommRingSpec.finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    apply Fin.ext
    have hlt : zAdd c.m c.zt
        ((HF.toCommRingSpec.finSum n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val)
        (f ⟨n', Nat.lt_succ_self n'⟩).val < c.m + 1 :=
      zAdd_lt hm c.zt (Fin.is_lt _) (Fin.is_lt _)
    rw [dif_pos hlt]
    rfl

def allListBool {α : Type} : List α → (α → Bool) → Bool
  | [], _ => true
  | x :: xs, p =>
    match p x with
    | true => allListBool xs p
    | false => false

theorem allListBool_sound {α : Type} {L : List α} {p : α → Bool}
    (h : allListBool L p = true) : ∀ x ∈ L, p x = true := by
  induction L with
  | nil => intro _ hm; exact nomatch hm
  | cons hd tl ih =>
    unfold allListBool at h
    cases hpx : p hd
    · rw [hpx] at h; contradiction
    · rw [hpx] at h
      intro x hx
      cases List.mem_cons.mp hx with
      | inl heq => subst heq; exact hpx
      | inr htl => exact ih h x htl

def buildWsAux (c : Fq2Cert) (hm : c.m > 0) {k r : Nat}
    (A : Mat (Fq2Elem c) k k) (rE : IncEmb r k) (M : Mat (Fq2Elem c) r r)
    (minCol : Nat) :
    (cnt j : Nat) → (minCol ≤ j) →
    List (Subtype (fun jFin : Fin k => minCol ≤ jFin.val) × List (Fq2Elem c))
  | 0, _, _ => []
  | cnt + 1, j, hjge =>
    if hjlt : j < k then
      let zero : Fq2Elem c := ⟨0, by omega⟩
      let jFin : Fin k := ⟨j, hjlt⟩
      let wTab := tabulateVec r (fun t =>
        fastFinSum c zero r (fun l =>
          ⟨zMul c.m (M t l).val (A (rE.fn l) jFin).val, zMul_lt hm⟩))
      (⟨jFin, hjge⟩, wTab) :: buildWsAux c hm A rE M minCol cnt (j + 1) (by omega)
    else []

def expandSchurTyped (c : Fq2Cert) (hm : c.m > 0) {k : Nat} (A : Mat (Fq2Elem c) k k) (rMax : Nat) :
    (fuel r minRow minCol : Nat) →
    (rE cE : IncEmb r k) →
    (hrmax : ∀ t : Fin r, (rE.fn t).val < minRow) →
    (hcmax : ∀ t : Fin r, (cE.fn t).val < minCol) →
    List (List (Fq2Elem c)) → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | fuel + 1, r, minRow, minCol, rE, cE, hrmax, hcmax, invTab =>
    if r ≥ rMax then true
    else
      let zero : Fq2Elem c := ⟨0, by omega⟩
      let M : Mat (Fq2Elem c) r r := listsToMat zero r invTab
      let fmul (a b : Fq2Elem c) : Fq2Elem c := ⟨zMul c.m a.val b.val, zMul_lt hm⟩
      let fneg (a : Fq2Elem c) : Fq2Elem c := ⟨zNeg c.m c.charTwo a.val, zNeg_lt hm c.charTwo a.isLt⟩
      let fadd (a b : Fq2Elem c) : Fq2Elem c := ⟨zAdd c.m c.zt a.val b.val, zAdd_lt hm c.zt a.isLt b.isLt⟩
      let finv (a : Fq2Elem c) : Fq2Elem c := ⟨zInv c.m a.val, zInv_lt hm a.isLt⟩
      let needChild : Bool := decide (r + 1 < rMax)
      let ws := buildWsAux c hm A rE M minCol (k - minCol) minCol (Nat.le_refl _)
      allFinBool (k - minRow) (fun dr =>
        let i := minRow + dr
        if hilt : i < k then
          let iFin : Fin k := ⟨i, hilt⟩
          let hri : ∀ t : Fin r, (rE.fn t).val < iFin.val := fun t =>
            Nat.lt_of_lt_of_le (hrmax t) (Nat.le_add_right minRow dr)
          let canExtR := needChild && decide (i + 1 < k)
          let yTab := if canExtR then
            tabulateVec r (fun l => fastFinSum c zero r (fun t => fmul (A iFin (cE.fn t)) (M t l)))
          else []
          let yVec := listToVec zero r yTab
          allListBool ws (fun item =>
            let jFin := item.1.val
            let hjge := item.1.property
            let wVec := listToVec zero r item.2
            let vw := fastFinSum c zero r (fun t => fmul (A iFin (cE.fn t)) (wVec t))
            let s := fadd (A iFin jFin) (fneg vw)
            if s.val == 0 then false
            else if canExtR && decide (jFin.val + 1 < k) then
              let hcj : ∀ t : Fin r, (cE.fn t).val < jFin.val := fun t =>
                Nat.lt_of_lt_of_le (hcmax t) hjge
              let sinv := finv s
              let negSinv := fneg sinv
              let nextM : Mat (Fq2Elem c) (r + 1) (r + 1) := fun x z =>
                if hx : x.val < r then
                  let wx := wVec ⟨x.val, hx⟩
                  if hz : z.val < r then
                    fadd (M ⟨x.val, hx⟩ ⟨z.val, hz⟩) (fmul (fmul sinv wx) (yVec ⟨z.val, hz⟩))
                  else fmul negSinv wx
                else
                  if hz : z.val < r then fmul negSinv (yVec ⟨z.val, hz⟩)
                  else sinv
              let nextTab := tabulateMat (r + 1) nextM
              let rE' := snocEmb rE iFin hri
              let cE' := snocEmb cE jFin hcj
              have hrmax' : ∀ t : Fin (r + 1), (rE'.fn t).val < i + 1 := by
                intro t; dsimp only [rE', snocEmb]
                split
                · next ht => have := hri ⟨t.val, ht⟩; dsimp only [iFin] at this; omega
                · dsimp only [iFin]; omega
              have hcmax' : ∀ t : Fin (r + 1), (cE'.fn t).val < jFin.val + 1 := by
                intro t; dsimp only [cE', snocEmb]
                split
                · next ht => have := hcj ⟨t.val, ht⟩; omega
                · omega
              expandSchurTyped c hm A rMax fuel (r + 1) (i + 1) (jFin.val + 1)
                rE' cE' hrmax' hcmax' nextTab
            else true)
        else true)

def checkHalfMinorsSlice (c : Fq2Cert) (hm : c.m > 0) {k : Nat}
    (A : Mat (Fq2Elem c) k k) (i0 : Nat) : Bool :=
  let rMax := k / 2
  if rMax == 0 then true
  else if hi0 : i0 < k then
    let iFin : Fin k := ⟨i0, hi0⟩
    let rE1 : IncEmb 1 k := { fn := fun _ => iFin, strictMono := fun x y h => by omega }
    have hrm1 : ∀ t : Fin 1, (rE1.fn t).val < i0 + 1 := fun _ => Nat.lt_succ_self i0
    allFinBool k (fun j0 =>
      if hj0 : j0 < k then
        let jFin : Fin k := ⟨j0, hj0⟩
        let aij := A iFin jFin
        if aij.val == 0 then false
        else if decide (1 < rMax) && decide (i0 + 1 < k) && decide (j0 + 1 < k) then
          let cE1 : IncEmb 1 k := { fn := fun _ => jFin, strictMono := fun x y h => by omega }
          have hcm1 : ∀ t : Fin 1, (cE1.fn t).val < j0 + 1 := fun _ => Nat.lt_succ_self j0
          let sinv : Fq2Elem c := ⟨zInv c.m aij.val, zInv_lt hm aij.isLt⟩
          expandSchurTyped c hm A rMax rMax 1 (i0 + 1) (j0 + 1) rE1 cE1 hrm1 hcm1 [[sinv]]
        else true
      else true)
  else true

def checkHalfMinorsTyped (c : Fq2Cert) (hm : c.m > 0) {k : Nat} (A : Mat (Fq2Elem c) k k) : Bool :=
  allFinBool k (checkHalfMinorsSlice c hm A)

/-! ### Soundness Proof of `checkHalfMinorsTyped` -/

private theorem expandSchurTyped_sound (c : Fq2Cert) (hcert : checkFq2Cert c = true)
    {k : Nat} (A : Mat (Fq2Elem c) k k) (rMax : Nat) :
    ∀ (fuel r minRow minCol : Nat)
      (rE cE : IncEmb r k)
      (hrmax : ∀ t : Fin r, (rE.fn t).val < minRow)
      (hcmax : ∀ t : Fin r, (cE.fn t).val < minCol)
      (invTab : List (List (Fq2Elem c))),
      IsTwoSidedInv (buildHermitianField c hcert).toCommRingSpec (submatrix A rE cE)
        (listsToMat (buildHermitianField c hcert).zero r invTab) →
      expandSchurTyped c (cert_m_pos hcert) A rMax fuel r minRow minCol rE cE hrmax hcmax invTab = true →
      ∀ (s : Nat) (_hs_ge : r ≤ s) (_hs_max : s ≤ rMax) (_hfuel : s - r ≤ fuel)
        (rFull cFull : IncEmb s k)
        (_hr_pref : ∀ t : Fin r, (ht : t.val < s) → rFull.fn ⟨t.val, ht⟩ = rE.fn t)
        (_hc_pref : ∀ t : Fin r, (ht : t.val < s) → cFull.fn ⟨t.val, ht⟩ = cE.fn t)
        (_hr_tail : ∀ (hr : r < s), minRow ≤ (rFull.fn ⟨r, hr⟩).val)
        (_hc_tail : ∀ (hc : r < s), minCol ≤ (cFull.fn ⟨r, hc⟩).val),
        ∃ Ms : Mat (Fq2Elem c) s s,
          IsTwoSidedInv (buildHermitianField c hcert).toCommRingSpec (submatrix A rFull cFull) Ms := by
  let HF := buildHermitianField c hcert
  let R := HF.toCommRingSpec
  let hm := cert_m_pos hcert
  intro fuel
  induction fuel with
  | zero =>
    intro r minRow minCol rE cE hrmax hcmax invTab _ hexp
    unfold expandSchurTyped at hexp; contradiction
  | succ fuel' ih =>
    intro r minRow minCol rE cE hrmax hcmax invTab hInv hexp
      s hs_ge hs_max hfuel rFull cFull hr_pref hc_pref hr_tail hc_tail
    by_cases hrs_eq : r = s
    · subst hrs_eq
      have hrE_eq : rFull = rE := by
        cases rFull with | mk fn1 sm1 => cases rE with | mk fn2 sm2 =>
          congr; funext t; exact hr_pref t t.isLt
      have hcE_eq : cFull = cE := by
        cases cFull with | mk fn1 sm1 => cases cE with | mk fn2 sm2 =>
          congr; funext t; exact hc_pref t t.isLt
      rw [hrE_eq, hcE_eq]
      exact ⟨listsToMat HF.zero r invTab, hInv⟩
    · have hrs_lt : r < s := by omega
      have hr_lt_max : r < rMax := by omega
      have hnr_ge : ¬ (r ≥ rMax) := by omega
      unfold expandSchurTyped at hexp
      rw [if_neg hnr_ge] at hexp
      let iTarget : Fin k := rFull.fn ⟨r, hrs_lt⟩
      let jTarget : Fin k := cFull.fn ⟨r, hrs_lt⟩
      have hi_ge : minRow ≤ iTarget.val := hr_tail hrs_lt
      have hj_ge : minCol ≤ jTarget.val := hc_tail hrs_lt
      let dr := iTarget.val - minRow
      have hdr_lt : dr < k - minRow := by have := iTarget.isLt; omega
      have hi_eq : minRow + dr = iTarget.val := by omega
      have hrow_ok := allFinBool_sound hexp dr hdr_lt
      dsimp only at hrow_ok
      have hilt : minRow + dr < k := by rw [hi_eq]; exact iTarget.isLt
      rw [dif_pos hilt] at hrow_ok
      let iFin : Fin k := ⟨minRow + dr, hilt⟩
      have hiFin_eq : iFin = iTarget := Fin.ext hi_eq
      let M : Mat (Fq2Elem c) r r := listsToMat HF.zero r invTab
      let wTabExpected := tabulateVec r (fun t => fastFinSum c HF.zero r (fun l => R.mul (M t l) (A (rE.fn l) jTarget)))
      have hmem_ws : (⟨jTarget, hj_ge⟩, wTabExpected) ∈
          buildWsAux c hm A rE M minCol (k - minCol) minCol (Nat.le_refl _) := by
        suffices ∀ cnt j0 (hj0 : minCol ≤ j0),
            j0 ≤ jTarget.val → jTarget.val < j0 + cnt →
            (⟨jTarget, hj_ge⟩, wTabExpected) ∈
              buildWsAux c hm A rE M minCol cnt j0 hj0 by
          exact this (k - minCol) minCol (Nat.le_refl _) hj_ge (by have := jTarget.isLt; omega)
        intro cnt
        induction cnt with
        | zero => intro j0 _ h1 h2; omega
        | succ c' ihw =>
          intro j0 hj0 hlo hhi
          unfold buildWsAux
          have hj0lt : j0 < k := by have := jTarget.isLt; omega
          rw [dif_pos hj0lt]
          by_cases heqj : j0 = jTarget.val
          · have hjEq : (⟨j0, hj0lt⟩ : Fin k) = jTarget := Fin.ext heqj
            have hsubEq : (⟨⟨j0, hj0lt⟩, hj0⟩ : Subtype (fun jf : Fin k => minCol ≤ jf.val)) = ⟨jTarget, hj_ge⟩ :=
              Subtype.ext hjEq
            have htabEq : tabulateVec r (fun t => fastFinSum c ⟨0, by omega⟩ r (fun l =>
                ⟨zMul c.m (M t l).val (A (rE.fn l) ⟨j0, hj0lt⟩).val, zMul_lt hm⟩)) = wTabExpected := by
              rw [hjEq]; rfl
            have hpair : ((⟨⟨j0, hj0lt⟩, hj0⟩ : Subtype (fun jf : Fin k => minCol ≤ jf.val)),
                tabulateVec r (fun t => fastFinSum c ⟨0, by omega⟩ r (fun l =>
                  ⟨zMul c.m (M t l).val (A (rE.fn l) ⟨j0, hj0lt⟩).val, zMul_lt hm⟩))) =
                (⟨jTarget, hj_ge⟩, wTabExpected) := by
              rw [hsubEq, htabEq]
            dsimp only
            rw [hpair]; exact List.Mem.head _
          · exact List.Mem.tail _ (ihw (j0 + 1) (by omega) (by omega) (by omega))
      have hitem_ok := allListBool_sound hrow_ok (⟨jTarget, hj_ge⟩, wTabExpected) hmem_ws
      dsimp only at hitem_ok
      let hri : ∀ t : Fin r, (rE.fn t).val < iFin.val :=
        fun t => Nat.lt_of_lt_of_le (hrmax t) (Nat.le_add_right minRow dr)
      let hcj : ∀ t : Fin r, (cE.fn t).val < jTarget.val :=
        fun t => Nat.lt_of_lt_of_le (hcmax t) hj_ge
      let uCol : Vec (Fq2Elem c) r := fun t => A (rE.fn t) jTarget
      let vRow : Vec (Fq2Elem c) r := fun t => A iFin (cE.fn t)
      let wVec : Vec (Fq2Elem c) r := listToVec HF.zero r wTabExpected
      have hwVec_eq : ∀ t : Fin r, wVec t = R.finSum r (fun l => R.mul (M t l) (uCol l)) := by
        intro t
        have hv := congrFun (listToVec_tabulateVec HF.zero r
          (fun t' => fastFinSum c HF.zero r (fun l => R.mul (M t' l) (uCol l)))) t
        dsimp only [wVec, wTabExpected]
        rw [hv, fastFinSum_eq hcert]
      let yReal : Vec (Fq2Elem c) r := fun l => R.finSum r (fun t => R.mul (vRow t) (M t l))
      let sVal : Fq2Elem c := R.sub (A iFin jTarget) (R.finSum r (fun t => R.mul (vRow t) (wVec t)))
      let sFast : Fq2Elem c := R.add (A iFin jTarget) (R.neg (fastFinSum c HF.zero r (fun t => R.mul (vRow t) (wVec t))))
      have hsVal_eq_fast : sVal = sFast := by
        dsimp only [sVal, sFast, CommRingSpec.sub]
        rw [fastFinSum_eq hcert]
      have hsFast_nz_bool : (sFast.val == 0) = false := by
        change (if (sFast.val == 0) = true then false else _) = true at hitem_ok
        cases hb : (sFast.val == 0)
        · rfl
        · rw [if_pos hb] at hitem_ok; contradiction
      have hs_nz : sVal ≠ HF.zero := by
        intro h0
        rw [hsVal_eq_fast] at h0
        have hb : (sFast.val == 0) = true := beq_iff_eq.mpr (congrArg Fin.val h0)
        rw [hb] at hsFast_nz_bool; contradiction
      have hNextInv : IsTwoSidedInv R
          (submatrix A (snocEmb rE iFin hri) (snocEmb cE jTarget hcj))
          (schurBorderInv HF.toFieldSpec M wVec yReal (HF.inv sVal)) := by
        rw [submatrix_snocEmb A rE cE iFin jTarget hri hcj]
        exact schur_border_two_sided_inv HF.toFieldSpec (submatrix A rE cE) M uCol vRow (A iFin jTarget)
          hInv wVec yReal hwVec_eq (fun _ => rfl) sVal rfl hs_nz
      by_cases hr1_eq_s : r + 1 = s
      · subst hr1_eq_s
        have hrFull_eq : rFull = snocEmb rE iFin hri := by
          cases rFull with | mk fn1 sm1 =>
            dsimp only [snocEmb]; congr; funext t
            by_cases htr : t.val < r
            · rw [dif_pos htr]; exact hr_pref ⟨t.val, htr⟩ t.isLt
            · rw [dif_neg htr]
              have hteq : t = ⟨r, hrs_lt⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
              rw [hteq, hiFin_eq]
        have hcFull_eq : cFull = snocEmb cE jTarget hcj := by
          cases cFull with | mk fn1 sm1 =>
            dsimp only [snocEmb]; congr; funext t
            by_cases htr : t.val < r
            · rw [dif_pos htr]; exact hc_pref ⟨t.val, htr⟩ t.isLt
            · rw [dif_neg htr]
              have hteq : t = ⟨r, hrs_lt⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
              rw [hteq]
        rw [hrFull_eq, hcFull_eq]
        exact ⟨_, hNextInv⟩
      · have hr1_lt_s : r + 1 < s := by omega
        have hr1_lt_max : r + 1 < rMax := by omega
        have hi1_lt_k : minRow + dr + 1 < k := by
          rw [hi_eq]
          have hmono := rFull.strictMono ⟨r, hrs_lt⟩ ⟨r + 1, hr1_lt_s⟩ (Nat.lt_succ_self r)
          have := (rFull.fn ⟨r + 1, hr1_lt_s⟩).isLt
          dsimp only [iTarget]; omega
        have hj1_lt_k : jTarget.val + 1 < k := by
          have hmono := cFull.strictMono ⟨r, hrs_lt⟩ ⟨r + 1, hr1_lt_s⟩ (Nat.lt_succ_self r)
          have := (cFull.fn ⟨r + 1, hr1_lt_s⟩).isLt
          dsimp only [jTarget]; omega
        have hcanR : (decide (r + 1 < rMax) && decide (minRow + dr + 1 < k)) = true := by
          simp [hr1_lt_max, hi1_lt_k]
        have hcanAll : ((decide (r + 1 < rMax) && decide (minRow + dr + 1 < k)) && decide (jTarget.val + 1 < k)) = true := by
          simp [hr1_lt_max, hi1_lt_k, hj1_lt_k]
        change (if (sFast.val == 0) = true then false else _) = true at hitem_ok
        rw [if_neg (by rw [hsFast_nz_bool]; exact fun h => Bool.noConfusion h)] at hitem_ok
        rw [if_pos hcanAll] at hitem_ok
        have hyVec_eq_yReal : listToVec HF.zero r
            (if (decide (r + 1 < rMax) && decide (minRow + dr + 1 < k)) = true then
              tabulateVec r (fun l => fastFinSum c HF.zero r (fun t => R.mul (A iFin (cE.fn t)) (M t l)))
            else []) = yReal := by
          rw [if_pos hcanR, listToVec_tabulateVec]
          funext l; exact fastFinSum_eq hcert r _
        have hnextM_eq : (schurBorderInv HF.toFieldSpec M wVec
            (listToVec HF.zero r
              (if (decide (r + 1 < rMax) && decide (minRow + dr + 1 < k)) = true then
                tabulateVec r (fun l => fastFinSum c HF.zero r (fun t => R.mul (A iFin (cE.fn t)) (M t l)))
              else []))
            (HF.inv sFast)) =
            schurBorderInv HF.toFieldSpec M wVec yReal (HF.inv sVal) := by
          rw [hyVec_eq_yReal, hsVal_eq_fast]
        change expandSchurTyped c hm A rMax fuel' (r + 1) (minRow + dr + 1) (jTarget.val + 1)
          (snocEmb rE iFin hri) (snocEmb cE jTarget hcj) _ _
          (tabulateMat (r + 1) (schurBorderInv HF.toFieldSpec M wVec
            (listToVec HF.zero r
              (if (decide (r + 1 < rMax) && decide (minRow + dr + 1 < k)) = true then
                tabulateVec r (fun l => fastFinSum c HF.zero r (fun t => R.mul (A iFin (cE.fn t)) (M t l)))
              else []))
            (HF.inv sFast))) = true at hitem_ok
        rw [hnextM_eq] at hitem_ok
        have hTabInv : IsTwoSidedInv R
            (submatrix A (snocEmb rE iFin hri) (snocEmb cE jTarget hcj))
            (listsToMat HF.zero (r + 1) (tabulateMat (r + 1) (schurBorderInv HF.toFieldSpec M wVec yReal (HF.inv sVal)))) := by
          rw [listsToMat_tabulateMat]
          exact hNextInv
        exact ih (r + 1) (minRow + dr + 1) (jTarget.val + 1)
          (snocEmb rE iFin hri) (snocEmb cE jTarget hcj) _ _
          _ hTabInv hitem_ok s (by omega) hs_max (by omega) rFull cFull
          (by
            intro t ht; dsimp only [snocEmb]
            by_cases htr : t.val < r
            · rw [dif_pos htr]; exact hr_pref ⟨t.val, htr⟩ ht
            · rw [dif_neg htr]
              have hteq : (⟨t.val, ht⟩ : Fin s) = ⟨r, hrs_lt⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
              rw [hteq, hiFin_eq])
          (by
            intro t ht; dsimp only [snocEmb]
            by_cases htr : t.val < r
            · rw [dif_pos htr]; exact hc_pref ⟨t.val, htr⟩ ht
            · rw [dif_neg htr]
              have hteq : (⟨t.val, ht⟩ : Fin s) = ⟨r, hrs_lt⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
              rw [hteq])
          (by
            intro hr1
            have hmono := rFull.strictMono ⟨r, hrs_lt⟩ ⟨r + 1, hr1⟩ (Nat.lt_succ_self r)
            rw [hi_eq]; dsimp only [iTarget]; omega)
          (by
            intro hc1
            have hmono := cFull.strictMono ⟨r, hrs_lt⟩ ⟨r + 1, hc1⟩ (Nat.lt_succ_self r)
            dsimp only [jTarget]; omega)

theorem checkHalfMinorsTyped_sound (c : Fq2Cert) (hcert : checkFq2Cert c = true)
    {k : Nat} (A : Mat (Fq2Elem c) k k)
    (hhalf : checkHalfMinorsTyped c (cert_m_pos hcert) A = true) :
    ∀ (s : Nat), 1 ≤ s → s ≤ k / 2 →
      ∀ (rE cE : IncEmb s k),
        ∃ M : Mat (Fq2Elem c) s s,
          IsTwoSidedInv (buildHermitianField c hcert).toCommRingSpec (submatrix A rE cE) M := by
  let HF := buildHermitianField c hcert
  let R := HF.toCommRingSpec
  intro s hs1 hsMax rE cE
  let i0Fin : Fin k := rE.fn ⟨0, by omega⟩
  let j0Fin : Fin k := cE.fn ⟨0, by omega⟩
  have hslice := allFinBool_sound hhalf i0Fin.val i0Fin.isLt
  unfold checkHalfMinorsSlice at hslice
  have hrMax_nz : (k / 2 == 0) = false := by
    apply beq_false_of_ne; omega
  rw [if_neg (by rw [hrMax_nz]; exact fun h => Bool.noConfusion h), dif_pos i0Fin.isLt] at hslice
  have hj0_ok := allFinBool_sound hslice j0Fin.val j0Fin.isLt
  rw [dif_pos j0Fin.isLt] at hj0_ok
  let a00 : Fq2Elem c := A i0Fin j0Fin
  have ha00_nz_bool : (a00.val == 0) = false := by
    cases hb : (a00.val == 0)
    · rfl
    · dsimp only [a00] at hb
      rw [if_pos hb] at hj0_ok; contradiction
  have ha00_nz : a00 ≠ HF.zero := by
    intro h0
    have : (a00.val == 0) = true := beq_iff_eq.mpr (congrArg Fin.val h0)
    rw [this] at ha00_nz_bool; contradiction
  dsimp only [a00] at ha00_nz_bool
  rw [if_neg (by rw [ha00_nz_bool]; exact fun h => Bool.noConfusion h)] at hj0_ok
  let rE1 : IncEmb 1 k := { fn := fun _ => i0Fin, strictMono := fun x y h => by omega }
  let cE1 : IncEmb 1 k := { fn := fun _ => j0Fin, strictMono := fun x y h => by omega }
  let sinv : Fq2Elem c := HF.inv a00
  have hInv1 : IsTwoSidedInv R (submatrix A rE1 cE1) (listsToMat HF.zero 1 [[sinv]]) := by
    constructor
    · funext x y
      have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by omega)
      have hy0 : y = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hx0; subst hy0
      dsimp only [matMul, CommRingSpec.finSum, submatrix, rE1, cE1, listsToMat, List.getD, List.get?, Option.getD, matId]
      rw [if_pos rfl, R.zero_add]
      exact HF.mul_inv_cancel a00 ha00_nz
    · funext x y
      have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by omega)
      have hy0 : y = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hx0; subst hy0
      dsimp only [matMul, CommRingSpec.finSum, submatrix, rE1, cE1, listsToMat, List.getD, List.get?, Option.getD, matId]
      rw [if_pos rfl, R.zero_add]
      exact HF.inv_mul_cancel ha00_nz
  by_cases hs_eq1 : s = 1
  · subst hs_eq1
    have hrE_eq : rE = rE1 := by
      cases rE with | mk fn1 sm1 =>
        dsimp only [rE1, i0Fin]; congr; funext t
        have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [ht0]
    have hcE_eq : cE = cE1 := by
      cases cE with | mk fn1 sm1 =>
        dsimp only [cE1, j0Fin]; congr; funext t
        have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [ht0]
    rw [hrE_eq, hcE_eq]
    exact ⟨_, hInv1⟩
  · have hs_gt1 : 1 < s := by omega
    have h1_max : 1 < k / 2 := by omega
    have hi0_1 : i0Fin.val + 1 < k := by
      have hmono := rE.strictMono ⟨0, by omega⟩ ⟨1, hs_gt1⟩ Nat.zero_lt_one
      have := (rE.fn ⟨1, hs_gt1⟩).isLt
      dsimp only [i0Fin]; omega
    have hj0_1 : j0Fin.val + 1 < k := by
      have hmono := cE.strictMono ⟨0, by omega⟩ ⟨1, hs_gt1⟩ Nat.zero_lt_one
      have := (cE.fn ⟨1, hs_gt1⟩).isLt
      dsimp only [j0Fin]; omega
    have hcond : ((decide (1 < k / 2) && decide (i0Fin.val + 1 < k)) && decide (j0Fin.val + 1 < k)) = true := by
      simp [h1_max, hi0_1, hj0_1]
    rw [if_pos hcond] at hj0_ok
    exact expandSchurTyped_sound c hcert A (k / 2) (k / 2) 1 (i0Fin.val + 1) (j0Fin.val + 1)
      rE1 cE1 (fun _ => Nat.lt_succ_self _) (fun _ => Nat.lt_succ_self _) [[sinv]] hInv1 hj0_ok
      s hs1 hsMax (by omega) rE cE
      (fun t ht => by
        have ht0 : t.val = 0 := by have := t.isLt; omega
        have hts : (⟨t.val, ht⟩ : Fin s) = ⟨0, by omega⟩ := Fin.ext ht0
        rw [hts])
      (fun t ht => by
        have ht0 : t.val = 0 := by have := t.isLt; omega
        have hts : (⟨t.val, ht⟩ : Fin s) = ⟨0, by omega⟩ := Fin.ext ht0
        rw [hts])
      (fun h1s => by
        have hmono := rE.strictMono ⟨0, by omega⟩ ⟨1, h1s⟩ Nat.zero_lt_one
        dsimp only [i0Fin]; omega)
      (fun h1s => by
        have hmono := cE.strictMono ⟨0, by omega⟩ ⟨1, h1s⟩ Nat.zero_lt_one
        dsimp only [j0Fin]; omega)

/--
**Master End-to-End Type-A Certificate Theorem (`certify_hsd_mds_ame_pair`):**
Produces BOTH `StabilizerAME HF (2 * k)` (`AME(2k, q)`) AND `StabilizerAME HF (2 * k - 1)` (`AME(2k - 1, q)`).
-/
def certify_hsd_mds_ame_pair (c : Fq2Cert) (hcert : checkFq2Cert c = true)
    {k : Nat} (hk : k ≥ 1) (A : Mat (Fq2Elem c) k k)
    (hhsd : checkHsdBothBool c k A = true)
    (hminors : checkHalfMinorsTyped c (cert_m_pos hcert) A = true) :
    StabilizerAME (buildHermitianField c hcert) (2 * k) ×
    StabilizerAME (buildHermitianField c hcert) (2 * k - 1) :=
  let HF := buildHermitianField c hcert
  let hHSD := checkHsdBothBool_sound c hcert k A hhsd
  let hHalf := checkHalfMinorsTyped_sound c hcert A hminors
  let hAll := jacobi_unitary_all_minors_left_nonsingular HF A hHSD hHalf
  (hsd_mds_implies_ame_even HF A hHSD hAll, hsd_mds_implies_ame_odd HF hk A hHSD hAll)

/-! ## Bonus: Certified Additive Binary-Graph (`𝔽_2`) Cut-Invertibility Verifier (`additive_fq_graph`) -/

def checkBinaryGraphSym (Nq : Nat) (G : Mat Bool Nq Nq) : Bool :=
  allFinBool Nq (fun i =>
    if hi : i < Nq then
      !(G ⟨i, hi⟩ ⟨i, hi⟩) &&
      allFinBool Nq (fun j =>
        if hj : j < Nq then G ⟨i, hi⟩ ⟨j, hj⟩ == G ⟨j, hj⟩ ⟨i, hi⟩ else true)
    else true)

def f2VecDot (r : Nat) (u v : Fin r → Bool) : Bool :=
  let rec loop : Nat → Bool → Bool
    | 0, acc => acc
    | t + 1, acc =>
      if ht : t < r then loop t (xor acc (u ⟨t, ht⟩ && v ⟨t, ht⟩)) else acc
  loop r false

def f2RingSpec : CommRingSpec Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := Bool.and
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  one_mul := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

theorem f2VecDot_eq_finSum (r : Nat) (u v : Fin r → Bool) :
    f2VecDot r u v = f2RingSpec.finSum r (fun t => (u t && v t)) := by
  dsimp only [f2VecDot]
  suffices ∀ (cnt : Nat) (hcnt : cnt ≤ r) (acc : Bool),
      f2VecDot.loop r u v cnt acc =
      f2RingSpec.add acc (f2RingSpec.finSum cnt (fun t => (u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hcnt⟩ && v ⟨t.val, Nat.lt_of_lt_of_le t.isLt hcnt⟩))) by
    have h := this r (Nat.le_refl r) f2RingSpec.zero
    rw [f2RingSpec.zero_add] at h
    exact h
  intro cnt
  induction cnt with
  | zero =>
    intro _ acc; unfold f2VecDot.loop
    simp only [CommRingSpec.finSum, f2RingSpec.add_zero]
  | succ c' ih =>
    intro hcnt acc; unfold f2VecDot.loop
    have hlt : c' < r := Nat.lt_of_lt_of_le (Nat.lt_succ_self c') hcnt
    rw [dif_pos hlt]
    rw [ih (Nat.le_of_lt hlt) (xor acc (u ⟨c', hlt⟩ && v ⟨c', hlt⟩))]
    simp only [CommRingSpec.finSum]
    let S := f2RingSpec.finSum c' (fun t => (u ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt hlt)⟩ && v ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt hlt)⟩))
    let X := (u ⟨c', hlt⟩ && v ⟨c', hlt⟩)
    change f2RingSpec.add (f2RingSpec.add acc X) S = f2RingSpec.add acc (f2RingSpec.add S X)
    rw [f2RingSpec.add_assoc acc X S, f2RingSpec.add_comm X S]

def checkF2LeftInv {Nq r tLen : Nat} (G : Mat Bool Nq Nq)
    (tQubits : Fin tLen → Fin Nq) (aQubits : Fin r → Fin Nq)
    (M : Mat Bool r tLen) : Bool :=
  allFinBool r (fun i =>
    allFinBool r (fun j =>
      if hi : i < r then
        if hj : j < r then
          let dot := f2VecDot tLen (M ⟨i, hi⟩) (fun t => G (tQubits t) (aQubits ⟨j, hj⟩))
          dot == (i == j)
        else true
      else true))

/--
Formal soundness of `checkF2LeftInv`: certifies that `M` is an exact `𝔽_2` left-inverse of the
bipartition cut submatrix `G_{T, A}`, and therefore `G_{T, A} : 𝔽_2^r → 𝔽_2^{tLen}` is injective
(full column rank `r = |A|`). Across all balanced cuts `|A| = m * ⌊n/2⌋`, full column rank of
`G_{T, A}` is equivalent to the binary graph state `|G⟩` being `AME(n, 2^m)`.
-/
theorem checkF2LeftInv_sound {Nq r tLen : Nat} (G : Mat Bool Nq Nq)
    (tQubits : Fin tLen → Fin Nq) (aQubits : Fin r → Fin Nq)
    (M : Mat Bool r tLen)
    (hok : checkF2LeftInv G tQubits aQubits M = true) :
    matMul f2RingSpec M (fun t j => G (tQubits t) (aQubits j)) = matId f2RingSpec r ∧
    (∀ x : Vec Bool r,
      (∀ t : Fin tLen, f2RingSpec.finSum r (fun j => f2RingSpec.mul (G (tQubits t) (aQubits j)) (x j)) = false) →
      ∀ j : Fin r, x j = false) := by
  have hId : matMul f2RingSpec M (fun t j => G (tQubits t) (aQubits j)) = matId f2RingSpec r := by
    funext i j
    have hij := allFinBool_sound (allFinBool_sound hok i.val i.isLt) j.val j.isLt
    dsimp only at hij
    rw [dif_pos i.isLt, dif_pos j.isLt] at hij
    have hdot := LawfulBEq.eq_of_beq hij
    rw [f2VecDot_eq_finSum] at hdot
    dsimp only [matMul, matId]
    change f2RingSpec.finSum tLen (fun t => (M i t && G (tQubits t) (aQubits j))) = _
    rw [hdot]
    by_cases heq : i.val = j.val
    · rw [beq_iff_eq.mpr heq, if_pos heq]; rfl
    · rw [beq_false_of_ne heq, if_neg heq]; rfl
  refine ⟨hId, ?_⟩
  intro x hx i
  calc x i
    _ = f2RingSpec.finSum r (fun j => f2RingSpec.mul (matId f2RingSpec r i j) (x j)) := by
      symm
      apply f2RingSpec.finSum_single i (x i)
      · dsimp only [matId]; rw [if_pos rfl, f2RingSpec.one_mul]
      · intro j hne
        have hv : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
        dsimp only [matId]; rw [if_neg hv, f2RingSpec.zero_mul]
    _ = f2RingSpec.finSum r (fun j => f2RingSpec.mul (matMul f2RingSpec M (fun t l => G (tQubits t) (aQubits l)) i j) (x j)) := by
      rw [hId]
    _ = f2RingSpec.finSum r (fun j => f2RingSpec.finSum tLen (fun t =>
          f2RingSpec.mul (M i t) (f2RingSpec.mul (G (tQubits t) (aQubits j)) (x j)))) := by
      apply f2RingSpec.finSum_ext; intro j
      dsimp only [matMul]
      rw [f2RingSpec.finSum_mul_right]
      apply f2RingSpec.finSum_ext; intro t; exact f2RingSpec.mul_assoc _ _ _
    _ = f2RingSpec.finSum tLen (fun t => f2RingSpec.mul (M i t)
          (f2RingSpec.finSum r (fun j => f2RingSpec.mul (G (tQubits t) (aQubits j)) (x j)))) := by
      rw [f2RingSpec.finSum_swap]
      apply f2RingSpec.finSum_ext; intro t
      exact (f2RingSpec.finSum_mul_left r (M i t) _).symm
    _ = false := by
      rw [f2RingSpec.finSum_ext (g := fun _ => f2RingSpec.zero) (fun t => by rw [hx t]; exact f2RingSpec.mul_zero (M i t))]
      exact f2RingSpec.finSum_zero_fn tLen

end AmeRecord
