import AmeRecord.KernelRfl
import AmeRecord.FiniteField
import AmeRecord.HsdMds
import AmeRecord.RationalSdp
import AmeRecord.MixedPhase
import AmeRecord.ExactTensor

namespace AmeRecord.Calibration

/-!
# End-to-End Formal Calibration Benchmark Suite (`AmeRecord.Calibration`)

Exercises every Track 2 verification engine with `kernel_rfl` proofs (zero `sorry`, zero `native_decide`,
zero custom axioms):
1. `hsd_mds_fq2`: `[6, 3, 4]_4` Hermitian self-dual MDS code over `𝔽_4` ⟹ `AME(6, 2)` & `AME(5, 2)`.
2. `additive_fq_graph`: `AME(5, 2)` pentagon `C_5` graph state balanced-cut full column rank over `𝔽_2`.
3. `rational_sdp_dual`: exact `ℚ` `LDL^T` conic dual refutation deriving `False`.
4. `quad_sdp_dual`: exact `ℚ(√3)` `LDL^T` conic dual refutation deriving `False`.
5. `terwilliger_dual`: exact `ℚ` Terwilliger weak-duality refutation deriving `False`.
6. `rational_shadow`: exact Rains-shadow linear refutation of `AME(4, 2)` (`((4, 1, 3))_2`) deriving `False`.
7. `mixed_phase_kitamura`: exact `AME(3, 6)` mixed-phase stabilizer witness via Proposition 2 (`p = 3`).
8. `exact_algebraic_tensor` (Mode 2 `conjPoly`): `AME(3, 3)` over `ℚ(ω)` (`ω^2 + ω + 1 = 0`).
9. `exact_algebraic_tensor` (Mode 1 `real_imag`): `AME(3, 2)` over `ℚ(√2)[i]` (`dNorm = 2`).
-/

/-! ## 1. Type A1 (`hsd_mds_fq2`): `[6, 3, 4]_4` ⟹ `AME(6, 2)` & `AME(5, 2)` -/

def zt4 : ZechTab16 :=
  { w0 := 0 + 3 * 130 + 2 * 16900
    w1 := 0, w2 := 0, w3 := 0, w4 := 0, w5 := 0, w6 := 0, w7 := 0
    w8 := 0, w9 := 0, w10 := 0, w11 := 0, w12 := 0, w13 := 0, w14 := 0, w15 := 0 }

def fq4Cert : Fq2Cert :=
  { p := 2
    e := 1
    q := 2
    m := 3
    charTwo := true
    modLow := [1, 1]
    primGen := [0, 1]
    zt := zt4 }

theorem fq4Cert_ok : checkFq2Cert fq4Cert = true := by kernel_rfl

def matA634 : Mat (Fq2Elem fq4Cert) 3 3 := fun i j =>
  if i.val = j.val then ⟨1, by dsimp only [fq4Cert]; omega⟩ else ⟨2, by dsimp only [fq4Cert]; omega⟩

theorem matA634_hsd : checkHsdBothBool fq4Cert 3 matA634 = true := by kernel_rfl
theorem matA634_minors :
    checkHalfMinorsTyped fq4Cert (cert_m_pos fq4Cert_ok) matA634 = true := by kernel_rfl

def ame_6_2_and_5_2_pair :
    StabilizerAME (buildHermitianField fq4Cert fq4Cert_ok) 6 ×
    StabilizerAME (buildHermitianField fq4Cert fq4Cert_ok) 5 :=
  certify_hsd_mds_ame_pair fq4Cert fq4Cert_ok (k := 3) (by omega)
    matA634 matA634_hsd matA634_minors

/-! ## 2. Type A2 (`additive_fq_graph`): `AME(5, 2)` Pentagon `C_5` Cut Rank -/

def graphC5 : Mat Bool 5 5 := fun i j =>
  ((i.val + 1) % 5 == j.val) || ((j.val + 1) % 5 == i.val)

def c5_tQubits : Fin 3 → Fin 5
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨3, by omega⟩
  | ⟨2, _⟩ => ⟨4, by omega⟩

def c5_aQubits : Fin 2 → Fin 5
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩

def c5_M : Mat Bool 2 3 := fun i j =>
  match i.val, j.val with
  | 0, 2 => true
  | 1, 1 => true
  | _, _ => false

theorem c5_cut_ok : checkF2LeftInv graphC5 c5_tQubits c5_aQubits c5_M = true := by kernel_rfl

theorem c5_cut_inj :
    matMul f2RingSpec c5_M (fun t j => graphC5 (c5_tQubits t) (c5_aQubits j)) = matId f2RingSpec 2 ∧
    (∀ x : Vec Bool 2,
      (∀ t : Fin 3, f2RingSpec.finSum 2 (fun j => f2RingSpec.mul (graphC5 (c5_tQubits t) (c5_aQubits j)) (x j)) = false) →
      ∀ j : Fin 2, x j = false) :=
  checkF2LeftInv_sound graphC5 c5_tQubits c5_aQubits c5_M c5_cut_ok

/-! ## 3. Type B (`rational_sdp_dual`, `quad_sdp_dual`, `terwilliger_dual`, `rational_shadow`) -/

private def rOf (n : Int) (d : Nat := 1) : RawRat := ⟨n, d - 1⟩

def conicRat_bDim : Fin 1 → Nat := fun _ => 2
def conicRat_bVec : Vec RawRat 1 := fun _ => rOf 1
def conicRat_C : (b : Fin 1) → Mat RawRat 2 2 := fun _ i j =>
  if i.val = j.val then rOf 1 else RawRat.zero
def conicRat_A : (b : Fin 1) → Fin 1 → Mat RawRat 2 2 := fun _ _ i j =>
  if i.val = 0 ∧ j.val = 0 then rOf 1
  else if i.val = 1 ∧ j.val = 1 then rOf 2
  else RawRat.zero
def conicRat_y : Vec RawRat 1 := fun _ => rOf (-1)
def conicRat_Z : (b : Fin 1) → Mat RawRat 2 2 := fun _ i j =>
  if i.val = 0 ∧ j.val = 0 then rOf 2
  else if i.val = 1 ∧ j.val = 1 then rOf 3
  else RawRat.zero
def conicRat_L : (b : Fin 1) → Mat RawRat 2 2 := fun _ i j =>
  if i.val = j.val then rOf 1 else RawRat.zero
def conicRat_D : (b : Fin 1) → Vec RawRat 2 := fun _ i =>
  if i.val = 0 then rOf 2 else rOf 3

theorem conicRat_ok :
    checkConicDualRat 1 1 conicRat_bDim conicRat_bVec conicRat_C conicRat_A conicRat_y
      conicRat_Z conicRat_L conicRat_D = true := by kernel_rfl

theorem conicRat_calibration_infeasible {F : Type} (OF : OrderedFieldSpec F)
    (hPrimal : IsConicPrimal OF (evalVecQ OF conicRat_bVec)
      (fun b => evalMatQ OF (conicRat_C b))
      (fun b v => evalMatQ OF (conicRat_A b v))) : False :=
  checkConicDualRat_infeasible OF conicRat_ok hPrimal

-- `ℚ(√3)` off-diagonal irrational conic dual calibration
private def qRat (re im : RawRat) : RawQuad := ⟨re, im⟩

def conicQuad_bDim : Fin 1 → Nat := fun _ => 2
def conicQuad_bVec : Vec RawQuad 1 := fun _ => qRat (rOf 1) RawRat.zero
def conicQuad_C : (b : Fin 1) → Mat RawQuad 2 2 := fun _ i j =>
  if i.val = j.val then qRat (rOf 2) RawRat.zero else RawQuad.zero
def conicQuad_A : (b : Fin 1) → Fin 1 → Mat RawQuad 2 2 := fun _ _ i j =>
  if i.val = j.val then qRat (rOf 1) RawRat.zero else qRat RawRat.zero (rOf 1)
def conicQuad_y : Vec RawQuad 1 := fun _ => qRat (rOf (-1)) RawRat.zero
def conicQuad_Z : (b : Fin 1) → Mat RawQuad 2 2 := fun _ i j =>
  if i.val = j.val then qRat (rOf 3) RawRat.zero else qRat RawRat.zero (rOf 1)
def conicQuad_L : (b : Fin 1) → Mat RawQuad 2 2 := fun _ i j =>
  if i.val = j.val then qRat (rOf 1) RawRat.zero
  else if i.val = 1 ∧ j.val = 0 then qRat RawRat.zero (rOf 1 3)
  else RawQuad.zero
def conicQuad_D : (b : Fin 1) → Vec RawQuad 2 := fun _ i =>
  if i.val = 0 then qRat (rOf 3) RawRat.zero else qRat (rOf 2) RawRat.zero

theorem conicQuad_ok :
    checkConicDualQuad 3 1 1 conicQuad_bDim conicQuad_bVec conicQuad_C conicQuad_A conicQuad_y
      conicQuad_Z conicQuad_L conicQuad_D = true := by kernel_rfl

theorem conicQuad_calibration_infeasible {F : Type} (OF : OrderedFieldSpec F)
    {rho : F} (hrho_nn : OF.nonneg rho) (hrho_sq : OF.mul rho rho = OF.ofNat 3)
    (hPrimal : IsConicPrimal OF (evalVecQuad OF rho conicQuad_bVec)
      (fun b => evalMatQuad OF rho (conicQuad_C b))
      (fun b v => evalMatQuad OF rho (conicQuad_A b v))) : False :=
  checkConicDualQuad_infeasible OF (rad := 3) (by omega) hrho_nn hrho_sq conicQuad_ok hPrimal

-- Terwilliger weak-duality calibration
def terw_bDim : Fin 1 → Nat := fun _ => 1
def terw_E : Mat RawRat 1 1 := fun _ _ => rOf 1
def terw_bEq : Vec RawRat 1 := fun _ => rOf 1
def terw_C : (b : Fin 1) → Mat RawRat 1 1 := fun _ _ _ => rOf (-2)
def terw_F : (b : Fin 1) → Fin 1 → Mat RawRat 1 1 := fun _ _ _ _ => rOf 1
def terw_lam : Vec RawRat 1 := fun _ => rOf 1
def terw_Z : (b : Fin 1) → Mat RawRat 1 1 := fun _ _ _ => rOf 1
def terw_L : (b : Fin 1) → Mat RawRat 1 1 := fun _ _ _ => rOf 1
def terw_D : (b : Fin 1) → Vec RawRat 1 := fun _ _ => rOf 1

theorem terw_ok :
    checkTerwilligerDualRat 1 1 1 terw_bDim terw_E terw_bEq terw_C terw_F terw_lam
      terw_Z terw_L terw_D = true := by kernel_rfl

theorem terw_calibration_infeasible {F : Type} (OF : OrderedFieldSpec F)
    (hPrimal : IsTerwilligerPrimal OF (evalMatQ OF terw_E) (evalVecQ OF terw_bEq)
      (fun b => evalMatQ OF (terw_C b)) (fun b v => evalMatQ OF (terw_F b v))) : False :=
  checkTerwilligerDualRat_infeasible OF terw_ok hPrimal

-- Authentic Rains shadow nonexistence of `AME(4, 2)` (`((4, 1, 3))_2`)
def ame42_E : Mat RawRat 1 2 := fun _ _ => rOf 1
def ame42_bEq : Vec RawRat 1 := fun _ => rOf 3
def ame42_S : Mat RawRat 1 2 := fun _ v => if v.val = 0 then rOf 2 else rOf 1
def ame42_s0 : Vec RawRat 1 := fun _ => rOf (-27)
def ame42_lam : Vec RawRat 1 := fun _ => rOf 2
def ame42_u : Vec RawRat 1 := fun _ => rOf 1
def ame42_z : Vec RawRat 2 := fun v => if v.val = 0 then RawRat.zero else rOf 1

theorem ame42_shadow_ok :
    checkLinearShadowRat 2 1 1 ame42_E ame42_bEq ame42_S ame42_s0
      ame42_lam ame42_u ame42_z = true := by kernel_rfl

theorem ame42_rains_shadow_infeasible {F : Type} (OF : OrderedFieldSpec F)
    (hPrimal : IsLinearShadowPrimal OF (evalMatQ OF ame42_E) (evalVecQ OF ame42_bEq)
      (evalMatQ OF ame42_S) (evalVecQ OF ame42_s0)) : False :=
  checkLinearShadowRat_infeasible OF ame42_shadow_ok hPrimal

/-! ## 4. Type C (`mixed_phase_kitamura`): `AME(3, 6)` Mixed-Phase Witness (`p = 3`) -/

def f3MixedCert : MixedFqCert :=
  { p := 3
    e := 1
    q := 3
    modLow := [0]
    embedTab := fun x => x % 3
    trTab := fun x => x % 3
    addTab := fun x y => (x + y) % 3
    mulTab := fun x y => (x * y) % 3
    negTab := fun x => (3 - x % 3) % 3
    invTab := fun x => match x % 3 with | 1 => 1 | 2 => 2 | _ => 0
    toPolyTab := fun x => [x % 3]
    trWitness := 1 }

theorem f3MixedCert_ok : checkMixedFqCert f3MixedCert = true := by kernel_rfl

def f3MF : MixedFieldSpec 3 3 := fqExtMixedFieldSpec f3MixedCert f3MixedCert_ok

def ame36_G : Mat (Fin 2) 3 3 := fun i j => if i.val = j.val then ⟨0, by omega⟩ else ⟨1, by omega⟩
def ame36_H : Mat (Fin 3) 3 3 := fun _ _ => ⟨0, by omega⟩
def ame36_C : Mat (Fin 3) 3 3 := fun i j => if i.val = j.val then ⟨0, by omega⟩ else ⟨1, by omega⟩
def ame36_B : Mat (Fin 3) 3 3 := fun _ _ => ⟨0, by omega⟩

theorem ame36_mixed_ok :
    checkMixedPhaseCert f3MF ame36_G ame36_H ame36_C ame36_B none = true := by kernel_rfl

theorem ame36_mixed_sound :
    ∃ (hG : ∀ i j, ame36_G i j = ame36_G j i)
      (hH : ∀ i j, ame36_H i j = ame36_H j i)
      (hC : ∀ i j, ame36_C i j = ame36_C j i),
      IsMixedPhaseAme f3MF ⟨ame36_G, ame36_H, ame36_C, ame36_B, none, hG, hH, hC⟩ :=
  checkMixedPhaseCert_sound f3MF ame36_G ame36_H ame36_C ame36_B none ame36_mixed_ok

/-! ## 5. Type D (`exact_algebraic_tensor`): `AME(3, 3)` over `ℚ(ω)` & `AME(3, 2)` over `ℚ(√2)[i]` -/

-- Mode 2 (`conjPoly = some [-1, -1]`): `AME(3, 3)` over `ℚ(ω)` (`ω^2 + ω + 1 = 0`, `nnz = 9`, `dNorm = 3`)
def ame33_minPoly : List RawRat := [rOf 1, rOf 1, rOf 1]
def ame33_conjPoly : List RawRat := [rOf (-1), rOf (-1)]

def ame33_entries : List (List Nat × List RawRat) :=
  [ ([0, 0, 0], [rOf 1, RawRat.zero])
  , ([0, 1, 1], [rOf 1, RawRat.zero])
  , ([0, 2, 2], [rOf 1, RawRat.zero])
  , ([1, 0, 1], [rOf 1, RawRat.zero])
  , ([1, 1, 2], [RawRat.zero, rOf 1])
  , ([1, 2, 0], [rOf (-1), rOf (-1)])
  , ([2, 0, 2], [rOf 1, RawRat.zero])
  , ([2, 1, 0], [rOf (-1), rOf (-1)])
  , ([2, 2, 1], [RawRat.zero, rOf 1]) ]

theorem ame33_tensor_ok :
    checkExactTensorNf 3 3 ame33_minPoly (some ame33_conjPoly) (rOf 3) ame33_entries = true := by
  kernel_rfl

theorem ame33_tensor_sound :
    ∃ (hOk : checkNfField ame33_minPoly (some ame33_conjPoly) = true) (hd : 1 ≤ 3),
      let RS := nfRawStarSpec ame33_minPoly (some ame33_conjPoly) hOk
      IsExactTensorAme RS.ring 3 3 hd (evalTensorEntries RS 3 3 ame33_entries) (RS.toVal [rOf 3]) :=
  checkExactTensorNf_sound 3 3 ame33_minPoly (some ame33_conjPoly) (rOf 3) ame33_entries ame33_tensor_ok

-- Mode 1 (`real_imag = true`): `AME(3, 2)` over `ℚ(√2)[i]` (`α^2 - 2 = 0`, `|ψ⟩ = √2|000⟩ + √2 i|111⟩`, `dNorm = 2`)
def ame32_minPoly : List RawRat := [rOf (-2), RawRat.zero, rOf 1]

def ame32_entries : List (List Nat × (List RawRat × List RawRat)) :=
  [ ([0, 0, 0], ([RawRat.zero, rOf 1], []))
  , ([1, 1, 1], ([], [RawRat.zero, rOf 1])) ]

theorem ame32_tensor_ok :
    checkExactTensorComplexNf 3 2 ame32_minPoly none (rOf 2) ame32_entries = true := by
  kernel_rfl

theorem ame32_tensor_sound :
    ∃ (hOk : checkNfField ame32_minPoly none = true) (hd : 1 ≤ 2),
      let RS := complexExtRawStarSpec (nfRawStarSpec ame32_minPoly none hOk)
      IsExactTensorAme RS.ring 3 2 hd (evalTensorEntries RS 3 2 ame32_entries) (RS.toVal ([rOf 2], [])) :=
  checkExactTensorComplexNf_sound 3 2 ame32_minPoly none (rOf 2) ame32_entries ame32_tensor_ok

end AmeRecord.Calibration
