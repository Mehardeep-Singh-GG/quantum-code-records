/-
Copyright (c) 2026 AME States Record Authors.
Released under Apache 2.0 license.

Zero-dependency Lean 4.16.0 formalization (zero Mathlib, zero `sorry`, zero custom `axiom`,
zero `native_decide`) of arbitrary-characteristic finite-field graph states (`fq_graph_state`):

1. General prime-power extension field certificate checker (`p ≥ 2`, `q = p^e`, both char-2
   and odd-characteristic) + trace nondegeneracy & character orthogonality.
2. Universal graph-state quantum equivalence (`IsFqGraphAme`): for any symmetric `Γ ∈ 𝔽_q^{N×N}`,
   the state `|ψ_Γ⟩ ∝ ∑_x χ(Tr(∑_{i<j} Γ_{ij} x_i x_j)) |x⟩` is pure `AME(N, q)` iff every
   balanced cut `(A, T)` (`|A| = ⌊N/2⌋`) has a `k×k` submatrix `Γ[S, A]` (`S ⊆ T`) with a
   left inverse `V · Γ[S, A] = I_k` over `𝔽_q` (verified both on diagonal `q^{N-k} I` and
   off-diagonal `0`).
3. Pruned `BitTrie` cut-coverage + cyclic shift & dihedral reflection invariance for `ℤ_N`-circulant
   symmetric graphs, plus verified SIMD-in-`Nat` (`SWAR`) verifier for `𝔽_{2^e}` (`q ≤ 8`) and
   general scalar `FF.Fq` verifier for arbitrary `p, q` and non-circulant graphs.
-/

import AmeRecord.KernelRfl
import AmeRecord.FiniteField
import AmeRecord.HsdMds
import AmeRecord.MixedPhase

namespace AmeRecord

/-! ## 1. General Finite-Field Specification (`p ≥ 2`, Char-2 and Odd-Char) -/

private theorem boolAndL {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> simp at h ⊢

private theorem boolAndR {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> simp at h ⊢

def iterateN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterateN f n (f x)

private theorem list_all_mem {α : Type} {f : α → Bool} :
    ∀ {xs : List α}, xs.all f = true → ∀ x ∈ xs, f x = true
  | [], _, _, hx => nomatch hx
  | x :: xs, hall, y, hy => by
    dsimp only [List.all] at hall
    cases hy with
    | head => exact boolAndL hall
    | tail _ htail => exact list_all_mem (boolAndR hall) y htail

private theorem nat_mul_mod_left (a b n : Nat) : ((a % n) * b) % n = (a * b) % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem nat_mul_mod_right (a b n : Nat) : (a * (b % n)) % n = (a * b) % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def listExistsFinBool (n : Nat) (f : Nat → Bool) : Bool :=
  let rec loop : Nat → Nat → Bool
    | 0, _ => false
    | fuel + 1, i => if f i then true else loop fuel (i + 1)
  loop n 0

def checkPrimeFieldInvAny (p : Nat) : Bool :=
  decide (p ≥ 2) &&
  allFinBool p (fun a =>
    (a == 0) ||
    listExistsFinBool p (fun b => (a * b) % p == 1))

private def findFpInvAny (p a : Nat) : Nat :=
  let rec loop : Nat → Nat → Nat
    | 0, _ => 0
    | fuel + 1, b => if (a * b) % p == 1 then b else loop fuel (b + 1)
  loop p 0

private theorem findFpInvAny_spec (p a : Nat) :
    ∀ fuel b : Nat,
      (∀ x, x < b → (a * x) % p ≠ 1) →
      (∃ x, x < b + fuel ∧ (a * x) % p == 1) →
      findFpInvAny.loop p a fuel b < b + fuel ∧
      (a * findFpInvAny.loop p a fuel b) % p == 1
  | 0, b, hnone, ⟨x, hlt, hx⟩ => by
    exfalso
    have hlt2 : x < b := by omega
    exact hnone x hlt2 (beq_iff_eq.mp hx)
  | fuel + 1, b, hnone, hex => by
    dsimp only [findFpInvAny.loop]
    by_cases hb : (a * b) % p == 1
    · rw [if_pos hb]
      exact ⟨by omega, hb⟩
    · rw [if_neg hb]
      have hnone' : ∀ x, x < b + 1 → (a * x) % p ≠ 1 := fun x hx => by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx) with hlt | heq
        · exact hnone x hlt
        · subst heq; exact fun heq1 => hb (beq_iff_eq.mpr heq1)
      have hex' : ∃ x, x < (b + 1) + fuel ∧ (a * x) % p == 1 := by
        obtain ⟨x, hlt, hx⟩ := hex
        exact ⟨x, by omega, hx⟩
      have hrec := findFpInvAny_spec p a fuel (b + 1) hnone' hex'
      exact ⟨by omega, hrec.2⟩

private theorem listExistsFinBool_sound {p : Nat} {f : Nat → Bool}
    (h : listExistsFinBool p f = true) : ∃ x, x < p ∧ f x = true := by
  dsimp only [listExistsFinBool] at h
  suffices hs : ∀ fuel start : Nat,
      listExistsFinBool.loop f fuel start = true → ∃ x, start ≤ x ∧ x < start + fuel ∧ f x = true by
    obtain ⟨x, _, hxlt, hx⟩ := hs p 0 h
    exact ⟨x, by omega, hx⟩
  intro fuel
  induction fuel with
  | zero => intro start hs; exact Bool.noConfusion hs
  | succ k ih =>
    intro start hs
    dsimp only [listExistsFinBool.loop] at hs
    by_cases hst : f start = true
    · exact ⟨start, Nat.le_refl _, by omega, hst⟩
    · rw [if_neg hst] at hs
      obtain ⟨x, h1, h2, hx⟩ := ih (start + 1) hs
      exact ⟨x, by omega, by omega, hx⟩

def fpFieldSpecAny (p : Nat) (hcert : checkPrimeFieldInvAny p = true) : FieldSpec (Fin p) :=
  have hp2 : p ≥ 2 := by
    dsimp only [checkPrimeFieldInvAny] at hcert
    exact of_decide_eq_true (boolAndL hcert)
  have hAll : ∀ a, a < p → ((a == 0) || listExistsFinBool p (fun b => (a * b) % p == 1)) = true := by
    dsimp only [checkPrimeFieldInvAny] at hcert
    exact allFinBool_sound (boolAndR hcert)
  { zero := ⟨0, by omega⟩
    one := ⟨1, by omega⟩
    add := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩
    neg := fun a => ⟨(p - (a.val % p)) % p, Nat.mod_lt _ (by omega)⟩
    mul := fun a b => ⟨(a.val * b.val) % p, Nat.mod_lt _ (by omega)⟩
    inv := fun a =>
      if ha0 : a.val == 0 then ⟨0, by omega⟩
      else
        have hall := hAll a.val a.isLt
        have haF : (a.val == 0) = false := Bool.eq_false_iff.mpr ha0
        have hexBool : listExistsFinBool p (fun b => (a.val * b) % p == 1) = true := by
          rw [haF, Bool.false_or] at hall; exact hall
        have hex := listExistsFinBool_sound hexBool
        have hf := findFpInvAny_spec p a.val p 0 (fun _ h => by omega) (by
          obtain ⟨x, hxlt, hx⟩ := hex
          exact ⟨x, by omega, hx⟩)
        ⟨findFpInvAny p a.val, by dsimp only [findFpInvAny]; omega⟩
    add_assoc := fun a b c => by
      apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    add_comm := fun a b => by
      apply Fin.ext; dsimp only; rw [Nat.add_comm]
    zero_add := fun a => by
      apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
    add_left_neg := fun a => by
      apply Fin.ext; dsimp only
      have haLt : a.val < p := a.isLt
      rw [Nat.mod_eq_of_lt haLt, Nat.mod_add_mod]
      by_cases ha0 : a.val = 0
      · rw [ha0, Nat.sub_zero, Nat.add_zero, Nat.mod_self]
      · have hsum : p - a.val + a.val = p := Nat.sub_add_cancel (Nat.le_of_lt haLt)
        rw [hsum, Nat.mod_self]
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
      have hne0 : (a.val == 0) = false := beq_false_of_ne (fun h0 => ha (Fin.ext h0))
      rw [dif_neg (by rw [hne0]; exact Bool.noConfusion)]
      have hall := hAll a.val a.isLt
      have hexBool : listExistsFinBool p (fun b => (a.val * b) % p == 1) = true := by
        rw [hne0, Bool.false_or] at hall; exact hall
      have hex := listExistsFinBool_sound hexBool
      have hf := findFpInvAny_spec p a.val p 0 (fun _ h => by omega) (by
        obtain ⟨x, hxlt, hx⟩ := hex
        exact ⟨x, by omega, hx⟩)
      dsimp only [findFpInvAny]
      exact beq_iff_eq.mp hf.2 }

structure FqGraphFieldSpec (p q : Nat) where
  hp2 : p ≥ 2
  hq2 : q ≥ 2
  Fp : FieldSpec (Fin p)
  Fq : FieldSpec (Fin q)
  tr : Fin q → Fin p
  tr_zero : tr Fq.zero = Fp.zero
  tr_add : ∀ a b, tr (Fq.add a b) = Fp.add (tr a) (tr b)
  tr_neg : ∀ a, tr (Fq.neg a) = Fp.neg (tr a)
  tr_surj : ∃ w : Fin q, tr w = Fp.one

def fpGraphFieldSpec (p : Nat) (hcert : checkPrimeFieldInvAny p = true) :
    FqGraphFieldSpec p p :=
  have hp2 : p ≥ 2 := by
    dsimp only [checkPrimeFieldInvAny] at hcert
    exact of_decide_eq_true (boolAndL hcert)
  let Fp := fpFieldSpecAny p hcert
  { hp2 := hp2
    hq2 := hp2
    Fp := Fp
    Fq := Fp
    tr := id
    tr_zero := rfl
    tr_add := fun _ _ => rfl
    tr_neg := fun _ => rfl
    tr_surj := ⟨Fp.one, rfl⟩ }

structure FqFieldCert where
  p : Nat
  e : Nat
  q : Nat
  modLow : List Nat
  trTab : Nat → Nat
  addTab : Nat → Nat → Nat
  mulTab : Nat → Nat → Nat
  negTab : Nat → Nat
  invTab : Nat → Nat
  toPolyTab : Nat → List Nat
  trWitness : Nat

def checkFqFieldCert (c : FqFieldCert) : Bool :=
  checkPrimeFieldInvAny c.p &&
  decide (1 ≤ c.e) && decide (2 ≤ c.q) && (c.modLow.length == c.e) &&
  decide (c.trWitness < c.q) && (c.trTab c.trWitness == 1) &&
  (c.addTab 0 0 == 0) && (c.trTab 0 == 0) &&
  allFinBool c.q (fun x =>
    let px := c.toPolyTab x
    (px.length == c.e) &&
    ((x == 0) == (px == polyZero c.e)) &&
    ((x == 1) == (px == polyOne c.p c.e)) &&
    decide (c.trTab x < c.p) &&
    (c.trTab x == polyTrace c.p c.e c.modLow px) &&
    decide (c.negTab x < c.q) && decide (c.invTab x < c.q) &&
    (c.addTab 0 x == x) && (c.addTab (c.negTab x) x == 0) &&
    (c.mulTab 1 x == x) &&
    (if x == 0 then c.invTab 0 == 0 else c.mulTab x (c.invTab x) == 1) &&
    allFinBool c.q (fun y =>
      decide (c.addTab x y < c.q) && decide (c.mulTab x y < c.q) &&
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

def fqExtGraphFieldSpec (c : FqFieldCert) (hcert : checkFqFieldCert c = true) :
    FqGraphFieldSpec c.p c.q :=
  have hNegTrAll := allFinBool_sound (boolAndR hcert)
  let b8 := boolAndL hcert
  have hElemAll := allFinBool_sound (boolAndR b8)
  let b7 := boolAndL b8
  have hTr0 : c.trTab 0 = 0 := beq_iff_eq.mp (boolAndR b7)
  let b6 := boolAndL b7
  let b5 := boolAndL b6
  have hWit1 : c.trTab c.trWitness = 1 := beq_iff_eq.mp (boolAndR b5)
  let b4 := boolAndL b5
  have hWitLt : c.trWitness < c.q := of_decide_eq_true (boolAndR b4)
  let b3 := boolAndL b4
  let b2 := boolAndL b3
  have hq2 : c.q ≥ 2 := of_decide_eq_true (boolAndR b2)
  let b1 := boolAndL b2
  have hPrimeInv : checkPrimeFieldInvAny c.p = true := boolAndL b1
  have hp2 : c.p ≥ 2 := by
    dsimp only [checkPrimeFieldInvAny] at hPrimeInv
    exact of_decide_eq_true (boolAndL hPrimeInv)
  let Fp := fpFieldSpecAny c.p hPrimeInv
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
  { hp2 := hp2
    hq2 := hq2
    Fp := Fp
    Fq := Fq
    tr := fun x =>
      let hx := boolAndL (hElemAll x.val x.isLt)
      ⟨c.trTab x.val,
       of_decide_eq_true (boolAndR (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL (boolAndL hx))))))))⟩
    tr_zero := by apply Fin.ext; exact hTr0
    tr_add := fun a b => by
      apply Fin.ext; dsimp only [Fp, fpFieldSpecAny, Fq]
      have ha := hElemAll a.val a.isLt
      have hb := allFinBool_sound (boolAndR ha) b.val b.isLt
      exact beq_iff_eq.mp (boolAndR (boolAndL (boolAndL hb)))
    tr_neg := fun a => by
      apply Fin.ext; dsimp only [Fp, fpFieldSpecAny, Fq]
      exact beq_iff_eq.mp (hNegTrAll a.val a.isLt)
    tr_surj := ⟨⟨c.trWitness, hWitLt⟩, Fin.ext hWit1⟩ }

/-! ## 2. Quantum Graph State, Trace Character Cancellation & Left-Inverse AME Theorem -/

theorem fqGraph_orthogonal_trace_sum_zero {p q : Nat} (FF : FqGraphFieldSpec p q) {C : Type}
    (UC : UnitaryCharSpec FF.Fp C) (v : Fin q) (hv : v ≠ FF.Fq.zero) :
    UC.R.finSum q (fun y => UC.χ (FF.tr (FF.Fq.mul y v))) = UC.R.zero := by
  obtain ⟨w, hw⟩ := FF.tr_surj
  let u0 := FF.Fq.mul w (FF.Fq.inv v)
  let S := UC.R.finSum q (fun y => UC.χ (FF.tr (FF.Fq.mul y v)))
  have hu0 : FF.tr (FF.Fq.mul u0 v) = FF.Fp.one := by
    dsimp only [u0]
    rw [FF.Fq.mul_assoc, FF.Fq.mul_comm (FF.Fq.inv v) v, FF.Fq.mul_inv_cancel v hv,
        FF.Fq.mul_comm w FF.Fq.one, FF.Fq.one_mul, hw]
  have hshift : UC.R.mul (UC.χ FF.Fp.one) S = S := by
    rw [UC.R.finSum_mul_left]
    have hfun : (fun y : Fin q => UC.R.mul (UC.χ FF.Fp.one) (UC.χ (FF.tr (FF.Fq.mul y v)))) =
                (fun y : Fin q => UC.χ (FF.tr (FF.Fq.mul (FF.Fq.add y u0) v))) := by
      funext y
      rw [FF.Fq.right_distrib, FF.tr_add, hu0, FF.Fp.add_comm, UC.χ_add]
    rw [hfun]
    exact finSum_bij UC.R (fun y => FF.Fq.add y u0) (fun y => FF.Fq.add y (FF.Fq.neg u0))
      (fun y => by dsimp only; rw [FF.Fq.add_assoc, FF.Fq.add_comm u0 (FF.Fq.neg u0), FF.Fq.add_left_neg, FF.Fq.add_comm y FF.Fq.zero, FF.Fq.zero_add])
      (fun y => by dsimp only; rw [FF.Fq.add_assoc, FF.Fq.add_left_neg, FF.Fq.add_comm y FF.Fq.zero, FF.Fq.zero_add])
      (fun y => UC.χ (FF.tr (FF.Fq.mul y v)))
  have h0 : UC.R.mul (UC.R.sub UC.R.one (UC.χ FF.Fp.one)) S = UC.R.zero := by
    dsimp only [CommRingSpec.sub]
    rw [UC.R.right_distrib, UC.R.one_mul, UC.R.neg_mul, hshift, UC.R.add_right_neg]
  exact UC.χ_cancel_one S h0

structure FqGraphData {p q : Nat} (N : Nat) (FF : FqGraphFieldSpec p q) where
  Gamma : Mat (Fin q) N N
  hSym : ∀ i j, Gamma i j = Gamma j i

def fqGraphAmp {p q N : Nat} {FF : FqGraphFieldSpec p q} (D : FqGraphData N FF)
    {C : Type} (UC : UnitaryCharSpec FF.Fp C) (x : Vec (Fin q) N) : C :=
  UC.χ (FF.tr (upperTriQuad FF.Fq.toCommRingSpec N D.Gamma x))

def fqGraphGram {p q N : Nat} {FF : FqGraphFieldSpec p q} (D : FqGraphData N FF)
    {k m : Nat} (s : SplitEmb N k m) {C : Type} (UC : UnitaryCharSpec FF.Fp C)
    (xA x'A : Vec (Fin q) k) : C :=
  vecSum UC.R q m (fun yT =>
    UC.R.mul (fqGraphAmp D UC (s.joinVec xA yT))
             (UC.conj (fqGraphAmp D UC (s.joinVec x'A yT))))

def IsFqGraphAme {p q N : Nat} (FF : FqGraphFieldSpec p q) (D : FqGraphData N FF) : Prop :=
  ∀ (C : Type) (UC : UnitaryCharSpec FF.Fp C) (mask : Vec Bool N) (hm : countBool N mask = N / 2)
    (xA x'A : Vec (Fin q) (N / 2)),
    (xA = x'A → fqGraphGram D (SplitEmb.ofMask mask hm) UC xA x'A = vecSum UC.R q (N - N / 2) (fun _ => UC.R.one)) ∧
    (xA ≠ x'A → fqGraphGram D (SplitEmb.ofMask mask hm) UC xA x'A = UC.R.zero)

private theorem fin_inj_surj :
    ∀ (k : Nat) (f : Fin k → Fin k), (∀ i j, f i = f j → i = j) → ∀ y : Fin k, ∃ i : Fin k, f i = y
  | 0, _, _, y => Fin.elim0 y
  | k' + 1, f, hf, y => by
    let last : Fin (k' + 1) := ⟨k', Nat.lt_succ_self k'⟩
    by_cases hHit : ∃ i0 : Fin (k' + 1), f i0 = last
    · obtain ⟨i0, hi0⟩ := hHit
      by_cases hyLast : y = last
      · exact ⟨i0, hyLast ▸ hi0⟩
      · let swap (x : Fin (k' + 1)) : Fin (k' + 1) :=
          if x = i0 then last else if x = last then i0 else x
        have hswap_inv : ∀ x, swap (swap x) = x := fun x => by
          dsimp only [swap]
          by_cases hx1 : x = i0
          · rw [if_pos hx1, hx1]
            by_cases hil : i0 = last
            · rw [hil, if_pos rfl]
            · rw [if_neg (Ne.symm hil), if_pos rfl]
          · rw [if_neg hx1]
            by_cases hx2 : x = last
            · rw [if_pos hx2, if_pos rfl, hx2]
            · rw [if_neg hx2, if_neg hx1, if_neg hx2]
        have hf'_last : f (swap last) = last := by
          dsimp only [swap]
          by_cases hil : last = i0
          · rw [if_pos hil]; exact hil ▸ hi0
          · rw [if_neg hil, if_pos rfl]; exact hi0
        have hlt_k' : ∀ i : Fin k', (f (swap ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val < k' := fun i => by
          have hne : f (swap ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≠ last := by
            intro heq
            have h1 := hf _ _ (heq.trans hf'_last.symm)
            have h2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k' + 1)) = last := by
              rw [← hswap_inv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, h1, hswap_inv]
            have hval := congrArg Fin.val h2
            dsimp only [last] at hval
            exact Nat.ne_of_lt i.isLt hval
          have hle : (f (swap ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val < k' + 1 := (f _).isLt
          have hvalNe : (f (swap ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val ≠ k' := fun h => hne (Fin.ext h)
          omega
        let g : Fin k' → Fin k' := fun i =>
          ⟨(f (swap ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val, hlt_k' i⟩
        have hg_inj : ∀ a b, g a = g b → a = b := fun a b hab => by
          have hval : (g a).val = (g b).val := congrArg Fin.val hab
          have hfeq : f (swap ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩) =
              f (swap ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩) := Fin.ext hval
          have hs := hf _ _ hfeq
          have heq' : (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (k' + 1)) =
              ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := by
            rw [← hswap_inv ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩, hs, hswap_inv]
          have hv : a.val = b.val := congrArg (@Fin.val (k' + 1)) heq'
          exact Fin.ext hv
        have hyLt : y.val < k' := by
          have : y.val ≠ k' := fun h => hyLast (Fin.ext h)
          have := y.isLt; omega
        obtain ⟨i, hi⟩ := fin_inj_surj k' g hg_inj ⟨y.val, hyLt⟩
        have hv : (f (swap ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val = y.val :=
          congrArg (@Fin.val k') hi
        exact ⟨swap ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, Fin.ext hv⟩
    · exfalso
      have hlt_k' : ∀ x : Fin (k' + 1), (f x).val < k' := fun x => by
        have hne : f x ≠ last := fun heq => hHit ⟨x, heq⟩
        have := (f x).isLt
        have hv : (f x).val ≠ k' := fun h => hne (Fin.ext h)
        omega
      let g : Fin k' → Fin k' := fun i => ⟨(f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hlt_k' _⟩
      have hg_inj : ∀ a b, g a = g b → a = b := fun a b hab => by
        have hval : (f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val =
            (f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val := congrArg (@Fin.val k') hab
        have hfeq : f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ =
            f ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := Fin.ext hval
        have hs := hf _ _ hfeq
        have hv : a.val = b.val := congrArg (@Fin.val (k' + 1)) hs
        exact Fin.ext hv
      obtain ⟨i, hi⟩ := fin_inj_surj k' g hg_inj ⟨(f last).val, hlt_k' last⟩
      have hval2 : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = (f last).val :=
        congrArg (@Fin.val k') hi
      have hfeq : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last := Fin.ext hval2
      have hieq := hf _ _ hfeq
      have hval := congrArg Fin.val hieq
      dsimp only [last] at hval; omega

private theorem χ_tr_finSum {p q : Nat} (FF : FqGraphFieldSpec p q) {C : Type}
    (UC : UnitaryCharSpec FF.Fp C) :
    ∀ (m : Nat) (f : Fin m → Fin q),
      UC.χ (FF.tr (FF.Fq.finSum m f)) = finProd UC.R m (fun t => UC.χ (FF.tr (f t)))
  | 0, _ => by dsimp only [CommRingSpec.finSum, finProd]; rw [FF.tr_zero, UC.χ_zero]
  | m' + 1, f => by
    dsimp only [CommRingSpec.finSum, finProd]
    rw [FF.tr_add, UC.χ_add, χ_tr_finSum FF UC m' (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)]

theorem fqGraph_cut_ame_of_left_inv {p q N k : Nat} {FF : FqGraphFieldSpec p q}
    (D : FqGraphData N FF) (mask : Vec Bool N) (hm : countBool N mask = k)
    (fA : Fin k → Fin N)
    (hfA_mem : ∀ j : Fin k, mask (fA j) = true)
    (hfA_inj : ∀ i j : Fin k, fA i = fA j → i = j)
    (fS : Fin k → Fin N)
    (hfS_mem : ∀ i : Fin k, mask (fS i) = false)
    (V : Mat (Fin q) k k)
    (hVinv : ∀ i j : Fin k,
      FF.Fq.finSum k (fun l => FF.Fq.mul (V i l) (D.Gamma (fS l) (fA j))) =
        if i = j then FF.Fq.one else FF.Fq.zero) :
    ∀ {C : Type} (UC : UnitaryCharSpec FF.Fp C) (xA x'A : Vec (Fin q) k),
      (xA = x'A → fqGraphGram D (SplitEmb.ofMask mask hm) UC xA x'A = vecSum UC.R q (N - k) (fun _ => UC.R.one)) ∧
      (xA ≠ x'A → fqGraphGram D (SplitEmb.ofMask mask hm) UC xA x'A = UC.R.zero) := by
  intro C UC xA x'A
  let m := N - k
  let s := SplitEmb.ofMask mask hm
  constructor
  · intro hEq
    subst hEq
    dsimp only [fqGraphGram]
    apply vecSum_ext
    intro yT
    dsimp only [fqGraphAmp]
    rw [χ_sub]
    dsimp only [CommRingSpec.sub]
    rw [FF.Fp.toCommRingSpec.add_right_neg, UC.χ_zero]
  · intro hEq
    dsimp only [fqGraphGram]
    have hTerm : ∀ yT : Vec (Fin q) m,
        UC.R.mul (fqGraphAmp D UC (s.joinVec xA yT))
                 (UC.conj (fqGraphAmp D UC (s.joinVec x'A yT))) =
        UC.R.mul
          (UC.χ (FF.tr (FF.Fq.sub
            (FF.Fq.finSum k (fun a1 => FF.Fq.finSum k (fun a2 =>
              if (s.toA a1).val < (s.toA a2).val then FF.Fq.mul (D.Gamma (s.toA a1) (s.toA a2)) (FF.Fq.mul (xA a1) (xA a2)) else FF.Fq.zero)))
            (FF.Fq.finSum k (fun a1 => FF.Fq.finSum k (fun a2 =>
              if (s.toA a1).val < (s.toA a2).val then FF.Fq.mul (D.Gamma (s.toA a1) (s.toA a2)) (FF.Fq.mul (x'A a1) (x'A a2)) else FF.Fq.zero))))))
          (finProd UC.R m (fun t => UC.χ (FF.tr (FF.Fq.mul (yT t)
            (FF.Fq.finSum k (fun a => FF.Fq.mul (D.Gamma (s.toT t) (s.toA a)) (FF.Fq.sub (xA a) (x'A a)))))))) := fun yT => by
      dsimp only [fqGraphAmp]
      rw [χ_sub]
      dsimp only [CommRingSpec.sub]
      rw [← FF.tr_neg, ← FF.tr_add]
      have hSp := upperTriQuad_split_diff FF.Fq.toCommRingSpec s D.Gamma D.hSym xA x'A yT
      dsimp only [CommRingSpec.sub] at hSp
      rw [hSp, FF.tr_add, UC.χ_add, χ_tr_finSum FF UC m]
    let c0 := UC.χ (FF.tr (FF.Fq.sub
      (FF.Fq.finSum k (fun a1 => FF.Fq.finSum k (fun a2 =>
        if (s.toA a1).val < (s.toA a2).val then FF.Fq.mul (D.Gamma (s.toA a1) (s.toA a2)) (FF.Fq.mul (xA a1) (xA a2)) else FF.Fq.zero)))
      (FF.Fq.finSum k (fun a1 => FF.Fq.finSum k (fun a2 =>
        if (s.toA a1).val < (s.toA a2).val then FF.Fq.mul (D.Gamma (s.toA a1) (s.toA a2)) (FF.Fq.mul (x'A a1) (x'A a2)) else FF.Fq.zero)))))
    let gY : Fin m → Fin q → C := fun t u =>
      UC.χ (FF.tr (FF.Fq.mul u (FF.Fq.finSum k (fun a => FF.Fq.mul (D.Gamma (s.toT t) (s.toA a)) (FF.Fq.sub (xA a) (x'A a))))))
    have hV1 : vecSum UC.R q m (fun yT =>
          UC.R.mul (fqGraphAmp D UC (s.joinVec xA yT)) (UC.conj (fqGraphAmp D UC (s.joinVec x'A yT)))) =
        vecSum UC.R q m (fun yT => UC.R.mul c0 (finProd UC.R m (fun t => gY t (yT t)))) :=
      vecSum_ext UC.R q m hTerm
    rw [hV1, vecSum_mul_left, vecSum_finProd UC.R q m gY]
    -- Show ∃ t0 : Fin m such that ∑_a Γ(s.toT t0, s.toA a) * (xA a - x'A a) ≠ 0
    let δ : Vec (Fin q) k := fun a => FF.Fq.sub (xA a) (x'A a)
    have hδNe : ∃ a0 : Fin k, δ a0 ≠ FF.Fq.zero := by
      apply Classical.byContradiction
      intro hnot
      apply hEq; funext a
      have ha0 : δ a = FF.Fq.zero := Classical.byContradiction (fun h => hnot ⟨a, h⟩)
      have hsub : δ a = FF.Fq.add (xA a) (FF.Fq.neg (x'A a)) := rfl
      rw [hsub] at ha0
      have hadd := congrArg (fun z => FF.Fq.add z (x'A a)) ha0
      dsimp only at hadd
      rw [FF.Fq.add_assoc, FF.Fq.add_left_neg,
          FF.Fq.add_comm (xA a) FF.Fq.zero, FF.Fq.zero_add, FF.Fq.zero_add] at hadd
      exact hadd
    -- Map fA into Fin k via SplitEmb.ofMask
    have hMapA : ∀ j : Fin k, ∃ a : Fin k, s.toA a = fA j := fun j =>
      (SplitEmb.ofMask_mem_A_iff mask hm (fA j)).mp (hfA_mem j)
    let π : Fin k → Fin k := fun j => Classical.choose (hMapA j)
    have hπ_spec : ∀ j : Fin k, s.toA (π j) = fA j := fun j => Classical.choose_spec (hMapA j)
    have hπ_inj : ∀ i j : Fin k, π i = π j → i = j := fun i j hij => by
      have : fA i = fA j := by rw [← hπ_spec i, ← hπ_spec j, hij]
      exact hfA_inj i j this
    have hπ_surj : ∀ a : Fin k, ∃ j : Fin k, π j = a := fin_inj_surj k π hπ_inj
    let πInv : Fin k → Fin k := fun a => Classical.choose (hπ_surj a)
    have hπInv_R : ∀ a : Fin k, π (πInv a) = a := fun a => Classical.choose_spec (hπ_surj a)
    have hπInv_L : ∀ j : Fin k, πInv (π j) = j := fun j => hπ_inj _ _ (hπInv_R (π j))
    -- Map fS into Fin m
    have hMapS : ∀ l : Fin k, ∃ t : Fin m, s.toT t = fS l := fun l => by
      cases hcl : s.classify (fS l) with
      | inl a =>
        exfalso
        have htc := s.to_classify (fS l)
        rw [hcl] at htc
        have htrue := (SplitEmb.ofMask_mem_A_iff mask hm (s.toA a)).mpr ⟨a, rfl⟩
        rw [htc, hfS_mem l] at htrue
        exact Bool.noConfusion htrue
      | inr t =>
        have htc := s.to_classify (fS l)
        rw [hcl] at htc
        exact ⟨t, htc⟩
    -- Prove ∃ t0 : Fin m with cross sum ≠ 0
    have hNonZero : ∃ t0 : Fin m,
        FF.Fq.finSum k (fun a => FF.Fq.mul (D.Gamma (s.toT t0) (s.toA a)) (δ a)) ≠ FF.Fq.zero := by
      apply Classical.byContradiction
      intro hAllZero
      have hZ : ∀ t : Fin m, FF.Fq.finSum k (fun a => FF.Fq.mul (D.Gamma (s.toT t) (s.toA a)) (δ a)) = FF.Fq.zero :=
        fun t => Classical.byContradiction (fun h => hAllZero ⟨t, h⟩)
      obtain ⟨a0, ha0⟩ := hδNe
      let j0 := πInv a0
      have hj0 : δ (π j0) ≠ FF.Fq.zero := by rw [hπInv_R]; exact ha0
      have hProdZero : FF.Fq.finSum k (fun l =>
          FF.Fq.mul (V j0 l) (FF.Fq.finSum k (fun j => FF.Fq.mul (D.Gamma (fS l) (fA j)) (δ (π j))))) = FF.Fq.zero := by
        have hIn : ∀ l : Fin k,
            FF.Fq.finSum k (fun j => FF.Fq.mul (D.Gamma (fS l) (fA j)) (δ (π j))) = FF.Fq.zero := fun l => by
          obtain ⟨t, ht⟩ := hMapS l
          rw [← ht]
          have hZt := hZ t
          have hBij := finSum_bij FF.Fq.toCommRingSpec π πInv hπInv_L hπInv_R
            (fun a => FF.Fq.mul (D.Gamma (s.toT t) (s.toA a)) (δ a))
          rw [← hBij] at hZt
          have hExt : (fun j : Fin k => FF.Fq.mul (D.Gamma (s.toT t) (fA j)) (δ (π j))) =
              (fun j : Fin k => FF.Fq.mul (D.Gamma (s.toT t) (s.toA (π j))) (δ (π j))) := by
            funext j; rw [hπ_spec j]
          rw [hExt]
          exact hZt
        rw [FF.Fq.finSum_ext (fun l => by rw [hIn l, FF.Fq.mul_zero]), FF.Fq.finSum_zero_fn]
      have hSwap : FF.Fq.finSum k (fun l =>
          FF.Fq.mul (V j0 l) (FF.Fq.finSum k (fun j => FF.Fq.mul (D.Gamma (fS l) (fA j)) (δ (π j))))) =
          δ (π j0) := by
        have hLHS1 : FF.Fq.finSum k (fun l =>
            FF.Fq.mul (V j0 l) (FF.Fq.finSum k (fun j => FF.Fq.mul (D.Gamma (fS l) (fA j)) (δ (π j))))) =
            FF.Fq.finSum k (fun l => FF.Fq.finSum k (fun j =>
              FF.Fq.mul (FF.Fq.mul (V j0 l) (D.Gamma (fS l) (fA j))) (δ (π j)))) := by
          apply FF.Fq.finSum_ext; intro l
          rw [FF.Fq.finSum_mul_left]
          exact FF.Fq.finSum_ext (fun j => (FF.Fq.mul_assoc _ _ _).symm)
        have hLHS2 : FF.Fq.finSum k (fun j => FF.Fq.finSum k (fun l =>
            FF.Fq.mul (FF.Fq.mul (V j0 l) (D.Gamma (fS l) (fA j))) (δ (π j)))) =
            FF.Fq.finSum k (fun j => if j0 = j then δ (π j) else FF.Fq.zero) := by
          apply FF.Fq.finSum_ext; intro j
          rw [FF.Fq.finSum_ext (fun l => FF.Fq.mul_comm _ _), ← FF.Fq.finSum_mul_left,
              FF.Fq.mul_comm (δ (π j)) _, hVinv j0 j]
          by_cases hjj : j0 = j
          · rw [if_pos hjj, FF.Fq.one_mul, if_pos hjj]
          · rw [if_neg hjj, FF.Fq.zero_mul, if_neg hjj]
        rw [hLHS1, FF.Fq.finSum_swap, hLHS2]
        exact FF.Fq.finSum_single j0 (δ (π j0)) _ (if_pos rfl) (fun j hne => if_neg hne.symm)
      rw [hSwap] at hProdZero
      exact hj0 hProdZero
    obtain ⟨t0, ht0⟩ := hNonZero
    have hFactorZero : UC.R.finSum q (fun u => UC.χ (FF.tr (FF.Fq.mul u
        (FF.Fq.finSum k (fun a => FF.Fq.mul (D.Gamma (s.toT t0) (s.toA a)) (δ a)))))) = UC.R.zero :=
      fqGraph_orthogonal_trace_sum_zero FF UC _ ht0
    rw [finProd_zero_of_mem UC.R _ t0 hFactorZero, UC.R.mul_zero]

/-! ## 3. Pruned `BitTrie` Cut Coverage & Cyclic-Shift / Dihedral Circulant Invariance -/

inductive BitTrie where
  | empty : BitTrie
  | leaf : BitTrie
  | node : BitTrie → BitTrie → BitTrie

def BitTrie.mkNode : BitTrie → BitTrie → BitTrie
  | .empty, .empty => .empty
  | l, r => .node l r

def BitTrie.insert : Nat → Nat → BitTrie → BitTrie
  | 0, _, _ => .leaf
  | d + 1, m, t =>
    let bit := m % 2
    let m' := m / 2
    match t with
    | .empty =>
      if bit == 0 then .node (insert d m' .empty) .empty
      else .node .empty (insert d m' .empty)
    | .leaf => .leaf
    | .node l r =>
      if bit == 0 then .node (insert d m' l) r
      else .node l (insert d m' r)

def BitTrie.union : BitTrie → BitTrie → BitTrie
  | .empty, t => t
  | t, .empty => t
  | .leaf, _ => .leaf
  | _, .leaf => .leaf
  | .node l1 r1, .node l2 r2 => .node (union l1 l2) (union r1 r2)

def BitTrie.sub : BitTrie → BitTrie → Bool
  | .empty, _ => true
  | .leaf, .leaf => true
  | .leaf, _ => false
  | .node l1 r1, .empty => sub l1 .empty && sub r1 .empty
  | .node _ _, .leaf => false
  | .node l1 r1, .node l2 r2 => sub l1 l2 && sub r1 r2

def BitTrie.mem : Nat → Nat → BitTrie → Bool
  | 0, _, .leaf => true
  | 0, _, _ => false
  | d + 1, m, .node l r =>
    if m % 2 == 0 then l.mem d (m / 2) else r.mem d (m / 2)
  | _ + 1, _, _ => false

def combTrieZero : Nat → BitTrie
  | 0 => .leaf
  | d + 1 => .node (combTrieZero d) .empty

def combTrieAll : Nat → BitTrie
  | 0 => .leaf
  | d + 1 => .node .empty (combTrieAll d)

def combTrieBal : Nat → Nat → BitTrie
  | 0, s => combTrieZero s
  | k + 1, 0 => combTrieAll (k + 1)
  | k' + 1, s' + 1 => .node (combTrieBal (k' + 1) s') (combTrieBal k' (s' + 1))

def extractLast : Nat → BitTrie → BitTrie × BitTrie
  | 0, t => (t, t)
  | 1, .node l r => (l, r)
  | 1, .empty => (.empty, .empty)
  | 1, .leaf => (.empty, .empty)
  | d + 2, .node l r =>
    let (l0, l1) := extractLast (d + 1) l
    let (r0, r1) := extractLast (d + 1) r
    (BitTrie.mkNode l0 r0, BitTrie.mkNode l1 r1)
  | _ + 2, .empty => (.empty, .empty)
  | _ + 2, .leaf => (.empty, .empty)

def rot1Trie (d : Nat) (t : BitTrie) : BitTrie :=
  let (t0, t1) := extractLast d t
  BitTrie.mkNode t0 t1

def collectRots (d : Nat) : Nat → BitTrie → List BitTrie
  | 0, _ => []
  | r + 1, cur => cur :: collectRots d r (rot1Trie d cur)

private def mergeTriesPair : List BitTrie → List BitTrie
  | [] => []
  | [x] => [x]
  | x :: y :: xs => BitTrie.union x y :: mergeTriesPair xs

def mergeTries : Nat → List BitTrie → BitTrie
  | _, [] => .empty
  | _, [x] => x
  | 0, x :: _ => x
  | fuel + 1, xs => mergeTries fuel (mergeTriesPair xs)

def maskToNat : (n : Nat) → Vec Bool n → Nat
  | 0, _ => 0
  | n' + 1, v => (if v ⟨0, Nat.zero_lt_succ n'⟩ then 1 else 0) + 2 * maskToNat n' (fun i => v i.succ)

private theorem maskToNat_lt_two_pow :
    ∀ (n : Nat) (v : Vec Bool n), maskToNat n v < 2 ^ n
  | 0, _ => by dsimp only [maskToNat]; omega
  | n' + 1, v => by
    have ih := maskToNat_lt_two_pow n' (fun i => v i.succ)
    dsimp only [maskToNat]
    have h2 : 2 ^ (n' + 1) = 2 * 2 ^ n' := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2]
    cases v ⟨0, Nat.zero_lt_succ n'⟩
    · rw [if_neg Bool.false_ne_true]; omega
    · rw [if_pos rfl]; omega

private theorem countBool_succ_head :
    ∀ (n : Nat) (v : Vec Bool (n + 1)),
      countBool (n + 1) v = (if v ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + countBool n (fun i => v i.succ)
  | 0, v => by
    dsimp only [countBool]
    rw [Nat.add_comm]
  | n' + 1, v => by
    have ih := countBool_succ_head n' (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    dsimp only [countBool] at ih ⊢
    rw [ih, Nat.add_assoc]
    rfl

private theorem countBool_le : ∀ (n : Nat) (v : Vec Bool n), countBool n v ≤ n
  | 0, _ => by dsimp only [countBool]; omega
  | n' + 1, v => by
    have ih := countBool_le n' (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    dsimp only [countBool]
    cases v ⟨n', Nat.lt_succ_self n'⟩
    · rw [if_neg Bool.false_ne_true]; omega
    · rw [if_pos rfl]; omega

private theorem combTrieZero_mem :
    ∀ (n : Nat) (v : Vec Bool n), countBool n v = 0 →
      (combTrieZero n).mem n (maskToNat n v) = true
  | 0, _, _ => rfl
  | n' + 1, v, hc => by
    rw [countBool_succ_head] at hc
    have hb : v ⟨0, Nat.zero_lt_succ n'⟩ = false := by
      cases h : v ⟨0, Nat.zero_lt_succ n'⟩
      · rfl
      · rw [h, if_pos rfl] at hc; omega
    have hc' : countBool n' (fun i => v i.succ) = 0 := by
      rw [hb, if_neg Bool.false_ne_true] at hc; omega
    dsimp only [combTrieZero, BitTrie.mem, maskToNat]
    rw [hb, if_neg Bool.false_ne_true, Nat.zero_add]
    have hm0 : (2 * maskToNat n' (fun i => v i.succ)) % 2 = 0 := by omega
    have hdiv : (2 * maskToNat n' (fun i => v i.succ)) / 2 = maskToNat n' (fun i => v i.succ) := by omega
    rw [if_pos (beq_iff_eq.mpr hm0), hdiv]
    exact combTrieZero_mem n' (fun i => v i.succ) hc'

private theorem combTrieAll_mem :
    ∀ (n : Nat) (v : Vec Bool n), countBool n v = n →
      (combTrieAll n).mem n (maskToNat n v) = true
  | 0, _, _ => rfl
  | n' + 1, v, hc => by
    rw [countBool_succ_head] at hc
    have hle := countBool_le n' (fun i => v i.succ)
    have hb : v ⟨0, Nat.zero_lt_succ n'⟩ = true := by
      cases h : v ⟨0, Nat.zero_lt_succ n'⟩
      · rw [h, if_neg Bool.false_ne_true] at hc; omega
      · rfl
    have hc' : countBool n' (fun i => v i.succ) = n' := by rw [hb, if_pos rfl] at hc; omega
    dsimp only [combTrieAll, BitTrie.mem, maskToNat]
    rw [hb, if_pos rfl]
    have hmNe : (1 + 2 * maskToNat n' (fun i => v i.succ)) % 2 ≠ 0 := by omega
    have hdiv : (1 + 2 * maskToNat n' (fun i => v i.succ)) / 2 = maskToNat n' (fun i => v i.succ) := by omega
    rw [if_neg (fun he => hmNe (beq_iff_eq.mp he)), hdiv]
    exact combTrieAll_mem n' (fun i => v i.succ) hc'

private theorem combTrieBal_mem_aux :
    ∀ (n k s : Nat), k + s = n → ∀ (v : Vec Bool n), countBool n v = k →
      (combTrieBal k s).mem n (maskToNat n v) = true
  | 0, k, s, hks, v, hc => by
    have hk : k = 0 := by omega
    have hs : s = 0 := by omega
    subst hk; subst hs
    unfold combTrieBal combTrieZero BitTrie.mem
    rfl
  | n' + 1, 0, s, hks, v, hc => by
    have hs : s = n' + 1 := by omega
    subst hs; unfold combTrieBal
    exact combTrieZero_mem (n' + 1) v hc
  | n' + 1, k' + 1, 0, hks, v, hc => by
    have hk : k' + 1 = n' + 1 := by omega
    rw [hk] at hc ⊢; unfold combTrieBal
    exact combTrieAll_mem (n' + 1) v hc
  | n' + 1, k' + 1, s' + 1, hks, v, hc => by
    rw [countBool_succ_head] at hc
    cases hb : v ⟨0, Nat.zero_lt_succ n'⟩
    · rw [hb, if_neg Bool.false_ne_true] at hc
      dsimp only [maskToNat]
      rw [hb, if_neg Bool.false_ne_true, Nat.zero_add]
      have hC : combTrieBal (k' + 1) (s' + 1) =
          .node (combTrieBal (k' + 1) s') (combTrieBal k' (s' + 1)) := by simp only [combTrieBal]
      rw [hC]; simp only [BitTrie.mem]
      have hm0 : (2 * maskToNat n' (fun i => v i.succ)) % 2 = 0 := by omega
      have hdiv : (2 * maskToNat n' (fun i => v i.succ)) / 2 = maskToNat n' (fun i => v i.succ) := by omega
      rw [if_pos (beq_iff_eq.mpr hm0), hdiv]
      exact combTrieBal_mem_aux n' (k' + 1) s' (by omega) (fun i => v i.succ) (by omega)
    · rw [hb, if_pos rfl] at hc
      dsimp only [maskToNat]
      rw [hb, if_pos rfl]
      have hC : combTrieBal (k' + 1) (s' + 1) =
          .node (combTrieBal (k' + 1) s') (combTrieBal k' (s' + 1)) := by simp only [combTrieBal]
      rw [hC]; simp only [BitTrie.mem]
      have hmNe : (1 + 2 * maskToNat n' (fun i => v i.succ)) % 2 ≠ 0 := by omega
      have hdiv : (1 + 2 * maskToNat n' (fun i => v i.succ)) / 2 = maskToNat n' (fun i => v i.succ) := by omega
      rw [if_neg (fun he => hmNe (beq_iff_eq.mp he)), hdiv]
      exact combTrieBal_mem_aux n' k' (s' + 1) (by omega) (fun i => v i.succ) (by omega)

theorem combTrieBal_mem (N k : Nat) (hk : k ≤ N) (v : Vec Bool N) (hc : countBool N v = k) :
    (combTrieBal k (N - k)).mem N (maskToNat N v) = true :=
  combTrieBal_mem_aux N k (N - k) (by omega) v hc

private theorem mkNode_mem_left {d m : Nat} {l r : BitTrie}
    (hm : m % 2 = 0) (h : (BitTrie.mkNode l r).mem (d + 1) m = true) :
    l.mem d (m / 2) = true := by
  have hb : (m % 2 == 0) = true := beq_iff_eq.mpr hm
  cases l <;> cases r <;> dsimp only [BitTrie.mkNode, BitTrie.mem] at h ⊢
  · exact Bool.noConfusion h
  · rw [if_pos hb] at h; exact h
  · rw [if_pos hb] at h; exact h
  · rw [if_pos hb] at h; exact h
  · rw [if_pos hb] at h; exact h
  · rw [if_pos hb] at h; exact h
  · rw [if_pos hb] at h; exact h
  · rw [if_pos hb] at h; exact h
  · rw [if_pos hb] at h; exact h

private theorem mkNode_mem_right {d m : Nat} {l r : BitTrie}
    (hm : m % 2 ≠ 0) (h : (BitTrie.mkNode l r).mem (d + 1) m = true) :
    r.mem d (m / 2) = true := by
  cases l <;> cases r <;> dsimp only [BitTrie.mkNode, BitTrie.mem] at h ⊢
  · exact Bool.noConfusion h
  · rw [if_neg (fun he => hm (beq_iff_eq.mp he))] at h; exact h
  · rw [if_neg (fun he => hm (beq_iff_eq.mp he))] at h; exact h
  · rw [if_neg (fun he => hm (beq_iff_eq.mp he))] at h; exact h
  · rw [if_neg (fun he => hm (beq_iff_eq.mp he))] at h; exact h
  · rw [if_neg (fun he => hm (beq_iff_eq.mp he))] at h; exact h
  · rw [if_neg (fun he => hm (beq_iff_eq.mp he))] at h; exact h
  · rw [if_neg (fun he => hm (beq_iff_eq.mp he))] at h; exact h
  · rw [if_neg (fun he => hm (beq_iff_eq.mp he))] at h; exact h

private theorem empty_mem_false : ∀ (d m : Nat), (BitTrie.empty).mem d m = false
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem BitTrie.sub_mem :
    ∀ {t1 t2 : BitTrie} {d m : Nat},
      t1.sub t2 = true → t1.mem d m = true → t2.mem d m = true
  | .empty, _, d, m, _, hm => by rw [empty_mem_false d m] at hm; exact Bool.noConfusion hm
  | .leaf, .leaf, 0, _, _, _ => rfl
  | .leaf, .empty, 0, _, hs, _ => Bool.noConfusion hs
  | .leaf, .node _ _, 0, _, hs, _ => Bool.noConfusion hs
  | .leaf, _, _ + 1, _, _, hm => by dsimp only [BitTrie.mem] at hm; exact Bool.noConfusion hm
  | .node _ _, _, 0, _, _, hm => by dsimp only [BitTrie.mem] at hm; exact Bool.noConfusion hm
  | .node l1 r1, .empty, d' + 1, m, hs, hm => by
    dsimp only [BitTrie.sub] at hs
    dsimp only [BitTrie.mem] at hm
    by_cases hbit : m % 2 = 0
    · rw [if_pos (beq_iff_eq.mpr hbit)] at hm
      have hf := sub_mem (boolAndL hs) hm
      rw [empty_mem_false d' (m / 2)] at hf
      exact Bool.noConfusion hf
    · rw [if_neg (fun he => hbit (beq_iff_eq.mp he))] at hm
      have hf := sub_mem (boolAndR hs) hm
      rw [empty_mem_false d' (m / 2)] at hf
      exact Bool.noConfusion hf
  | .node _ _, .leaf, d' + 1, _, hs, _ => Bool.noConfusion hs
  | .node l1 r1, .node l2 r2, d' + 1, m, hs, hm => by
    dsimp only [BitTrie.sub] at hs
    dsimp only [BitTrie.mem] at hm ⊢
    by_cases hbit : m % 2 = 0
    · rw [if_pos (beq_iff_eq.mpr hbit)] at hm ⊢
      exact sub_mem (boolAndL hs) hm
    · rw [if_neg (fun he => hbit (beq_iff_eq.mp he))] at hm ⊢
      exact sub_mem (boolAndR hs) hm

theorem BitTrie.union_mem :
    ∀ {t1 t2 : BitTrie} {d m : Nat},
      (t1.union t2).mem d m = true → t1.mem d m = true ∨ t2.mem d m = true
  | .empty, .empty, _, _, h => Or.inr h
  | .empty, .leaf, _, _, h => Or.inr h
  | .empty, .node _ _, _, _, h => Or.inr h
  | .leaf, .empty, _, _, h => Or.inl h
  | .node _ _, .empty, _, _, h => Or.inl h
  | .leaf, .leaf, 0, _, _ => Or.inl rfl
  | .leaf, .node _ _, 0, _, _ => Or.inl rfl
  | .node _ _, .leaf, 0, _, _ => Or.inr rfl
  | .leaf, .leaf, _ + 1, _, h => nomatch h
  | .leaf, .node _ _, _ + 1, _, h => nomatch h
  | .node _ _, .leaf, _ + 1, _, h => nomatch h
  | .node _ _, .node _ _, 0, _, h => nomatch h
  | .node l1 r1, .node l2 r2, d' + 1, m, h => by
    dsimp only [BitTrie.union, BitTrie.mem] at h ⊢
    by_cases hbit : m % 2 = 0
    · have hb : (m % 2 == 0) = true := beq_iff_eq.mpr hbit
      rw [if_pos hb] at h; rw [if_pos hb]; rw [if_pos hb]
      exact union_mem h
    · have hfn := fun he : (m % 2 == 0) = true => hbit (beq_iff_eq.mp he)
      rw [if_neg hfn] at h; rw [if_neg hfn]; rw [if_neg hfn]
      exact union_mem h

private theorem mergeTriesPair_mem :
    ∀ (ts : List BitTrie) {d m : Nat},
      (∃ t ∈ mergeTriesPair ts, t.mem d m = true) → ∃ t ∈ ts, t.mem d m = true
  | [], _, _, ⟨_, hmem, _⟩ => nomatch hmem
  | [x], _, _, ⟨t, hmem, ht⟩ => by
    cases hmem with
    | head => exact ⟨x, List.Mem.head _, ht⟩
    | tail _ hm => nomatch hm
  | x :: y :: rest, d, m, ⟨t, hmem, ht⟩ => by
    dsimp only [mergeTriesPair] at hmem
    cases hmem with
    | head =>
      rcases BitTrie.union_mem ht with hx | hy
      · exact ⟨x, List.Mem.head _, hx⟩
      · exact ⟨y, List.Mem.tail _ (List.Mem.head _), hy⟩
    | tail _ htail =>
      obtain ⟨t', ht'Mem, ht'⟩ := mergeTriesPair_mem rest ⟨t, htail, ht⟩
      exact ⟨t', List.Mem.tail _ (List.Mem.tail _ ht'Mem), ht'⟩

theorem mergeTries_mem :
    ∀ (fuel : Nat) (ts : List BitTrie) {d m : Nat},
      (mergeTries fuel ts).mem d m = true → ∃ t ∈ ts, t.mem d m = true
  | 0, [], d, m, h => by
    unfold mergeTries at h
    rw [empty_mem_false d m] at h
    exact Bool.noConfusion h
  | _ + 1, [], d, m, h => by
    unfold mergeTries at h
    rw [empty_mem_false d m] at h
    exact Bool.noConfusion h
  | 0, [x], _, _, h => by unfold mergeTries at h; exact ⟨x, List.Mem.head _, h⟩
  | _ + 1, [x], _, _, h => by unfold mergeTries at h; exact ⟨x, List.Mem.head _, h⟩
  | 0, x :: _ :: _, _, _, h => by unfold mergeTries at h; exact ⟨x, List.Mem.head _, h⟩
  | fuel + 1, x :: y :: rest, d, m, h => by
    dsimp only [mergeTries] at h
    obtain ⟨t, htMem, ht⟩ := mergeTries_mem fuel (mergeTriesPair (x :: y :: rest)) h
    exact mergeTriesPair_mem (x :: y :: rest) ⟨t, htMem, ht⟩

private theorem extractLast_mem :
    ∀ (d : Nat) (t : BitTrie) (m : Nat),
      (m < 2 ^ d ∧ (extractLast (d + 1) t).1.mem d m = true → t.mem (d + 1) m = true) ∧
      (m < 2 ^ d ∧ (extractLast (d + 1) t).2.mem d m = true → t.mem (d + 1) (m + 2 ^ d) = true)
  | 0, t, m => by
    constructor
    · intro ⟨hlt, hmem⟩
      have hm0 : m = 0 := by simp at hlt; exact hlt
      subst hm0
      cases t with
      | empty => dsimp only [extractLast, BitTrie.mem] at hmem; exact Bool.noConfusion hmem
      | leaf => dsimp only [extractLast, BitTrie.mem] at hmem; exact Bool.noConfusion hmem
      | node l r =>
        dsimp only [extractLast] at hmem
        dsimp only [BitTrie.mem]; rw [if_pos (by decide : (0 % 2 == 0) = true)]; exact hmem
    · intro ⟨hlt, hmem⟩
      have hm0 : m = 0 := by simp at hlt; exact hlt
      subst hm0
      cases t with
      | empty => dsimp only [extractLast, BitTrie.mem] at hmem; exact Bool.noConfusion hmem
      | leaf => dsimp only [extractLast, BitTrie.mem] at hmem; exact Bool.noConfusion hmem
      | node l r =>
        dsimp only [extractLast] at hmem
        dsimp only [BitTrie.mem]; rw [if_neg (by decide : ¬ ((0 + 2 ^ 0) % 2 == 0) = true)]; exact hmem
  | d' + 1, t, m => by
    cases t with
    | empty =>
      constructor
      · intro ⟨_, hm⟩; dsimp only [extractLast, BitTrie.mem] at hm; exact Bool.noConfusion hm
      · intro ⟨_, hm⟩; dsimp only [extractLast, BitTrie.mem] at hm; exact Bool.noConfusion hm
    | leaf =>
      constructor
      · intro ⟨_, hm⟩; dsimp only [extractLast, BitTrie.mem] at hm; exact Bool.noConfusion hm
      · intro ⟨_, hm⟩; dsimp only [extractLast, BitTrie.mem] at hm; exact Bool.noConfusion hm
    | node l r =>
      have ihl := extractLast_mem d' l (m / 2)
      have ihr := extractLast_mem d' r (m / 2)
      have h2pow : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [Nat.pow_succ, Nat.mul_comm]
      constructor
      · intro ⟨hlt, hm⟩
        dsimp only [extractLast] at hm
        dsimp only [BitTrie.mem]
        by_cases hbit : m % 2 = 0
        · rw [if_pos (beq_iff_eq.mpr hbit)]
          exact ihl.1 ⟨by omega, mkNode_mem_left hbit hm⟩
        · have hb : (m % 2 == 0) = false := by
            cases h' : (m % 2 == 0)
            · rfl
            · exact absurd (beq_iff_eq.mp h') hbit
          rw [if_neg (by rw [hb]; exact Bool.noConfusion)]
          exact ihr.1 ⟨by omega, mkNode_mem_right hbit hm⟩
      · intro ⟨hlt, hm⟩
        dsimp only [extractLast] at hm
        dsimp only [BitTrie.mem]
        have hDiv : (m + 2 ^ (d' + 1)) / 2 = m / 2 + 2 ^ d' := by rw [h2pow]; omega
        rw [hDiv]
        by_cases hbit : m % 2 = 0
        · have hbit' : (m + 2 ^ (d' + 1)) % 2 = 0 := by rw [h2pow]; omega
          rw [if_pos (beq_iff_eq.mpr hbit')]
          exact ihl.2 ⟨by omega, mkNode_mem_left hbit hm⟩
        · have hbit' : (m + 2 ^ (d' + 1)) % 2 ≠ 0 := by rw [h2pow]; omega
          have hb' : ((m + 2 ^ (d' + 1)) % 2 == 0) = false := by
            cases h' : ((m + 2 ^ (d' + 1)) % 2 == 0)
            · rfl
            · exact absurd (beq_iff_eq.mp h') hbit'
          rw [if_neg (by rw [hb']; exact Bool.noConfusion)]
          exact ihr.2 ⟨by omega, mkNode_mem_right hbit hm⟩

def unrotNat (n m : Nat) : Nat :=
  m / 2 + (if m % 2 == 1 then 2 ^ (n - 1) else 0)

theorem rot1Trie_mem (n : Nat) (hn : n ≥ 1) (t : BitTrie) (m : Nat) (hm : m < 2 ^ n) :
    (rot1Trie n t).mem n m = true → t.mem n (unrotNat n m) = true := by
  intro hmem
  cases hn_eq : n with
  | zero => omega
  | succ d =>
    subst hn_eq
    dsimp only [rot1Trie] at hmem
    dsimp only [unrotNat]
    have hex := extractLast_mem d t (m / 2)
    have h2pow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hbit : m % 2 = 0
    · have hc : (m % 2 == 1) = false := by
        cases h' : (m % 2 == 1)
        · rfl
        · exact absurd (beq_iff_eq.mp h') (by omega)
      rw [if_neg (by rw [hc]; exact Bool.noConfusion), Nat.add_zero]
      exact hex.1 ⟨by omega, mkNode_mem_left hbit hmem⟩
    · have hm1 : m % 2 = 1 := by omega
      have hc : (m % 2 == 1) = true := beq_iff_eq.mpr hm1
      rw [if_pos hc]
      have hsub : (d + 1 - 1) = d := by omega
      rw [hsub]
      exact hex.2 ⟨by omega, mkNode_mem_right hbit hmem⟩

private theorem unrotNat_lt_two_pow :
    ∀ (n : Nat), n ≥ 1 → ∀ (m : Nat), m < 2 ^ n → unrotNat n m < 2 ^ n
  | 0, hn, _, _ => by omega
  | d + 1, _, m, hmLt => by
    dsimp only [unrotNat]
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hsub : d + 1 - 1 = d := by omega
    rw [h2, hsub]
    rw [h2] at hmLt
    by_cases hc : (m % 2 == 1) = true
    · rw [if_pos hc]; omega
    · rw [if_neg hc]; omega

private theorem iterateN_succ_outer {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), iterateN f (n + 1) x = f (iterateN f n x)
  | 0, _ => rfl
  | n' + 1, x => by dsimp only [iterateN]; exact iterateN_succ_outer f n' (f x)

private theorem collectRots_mem (n : Nat) (hn : n ≥ 1) :
    ∀ (r : Nat) (t0 t : BitTrie) (m : Nat),
      m < 2 ^ n → t ∈ collectRots n r t0 → t.mem n m = true →
      ∃ sh : Nat, sh < r ∧ t0.mem n (iterateN (unrotNat n) sh m) = true
  | 0, _, _, _, _, hmem, _ => nomatch hmem
  | r' + 1, t0, t, m, hmLt, hmem, ht => by
    dsimp only [collectRots] at hmem
    cases hmem with
    | head => exact ⟨0, Nat.zero_lt_succ _, ht⟩
    | tail _ htail =>
      obtain ⟨sh, hshLt, hmem0⟩ := collectRots_mem n hn r' (rot1Trie n t0) t m hmLt htail ht
      have hItLt : ∀ s : Nat, iterateN (unrotNat n) s m < 2 ^ n := fun s => by
        induction s with
        | zero => exact hmLt
        | succ s' ih =>
          rw [iterateN_succ_outer]
          exact unrotNat_lt_two_pow n hn _ ih
      exact ⟨sh + 1, Nat.succ_lt_succ hshLt, by
        rw [iterateN_succ_outer]
        exact rot1Trie_mem n hn t0 _ (hItLt sh) hmem0⟩

private theorem bitTrie_insert_mem :
    ∀ (d x m : Nat) (t : BitTrie),
      x < 2 ^ d → m < 2 ^ d →
      (BitTrie.insert d x t).mem d m = true →
      m = x ∨ t.mem d m = true
  | 0, x, m, _, hx, hmLt, _ => by
    have hx0 : x = 0 := by simp at hx; exact hx
    have hm0 : m = 0 := by simp at hmLt; exact hmLt
    exact Or.inl (hm0.trans hx0.symm)
  | d' + 1, x, m, t, hx, hmLt, hm => by
    have h2 : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [Nat.pow_succ, Nat.mul_comm]
    cases t with
    | leaf => exact Or.inr hm
    | empty =>
      dsimp only [BitTrie.insert] at hm
      by_cases hbx : x % 2 = 0
      · rw [if_pos (beq_iff_eq.mpr hbx)] at hm
        dsimp only [BitTrie.mem] at hm
        by_cases hbm : m % 2 = 0
        · rw [if_pos (beq_iff_eq.mpr hbm)] at hm
          rcases bitTrie_insert_mem d' (x / 2) (m / 2) .empty (by rw [h2] at hx; omega) (by rw [h2] at hmLt; omega) hm with hdiv | hemp
          · exact Or.inl (by omega)
          · rw [empty_mem_false] at hemp; exact Bool.noConfusion hemp
        · rw [if_neg (fun he => hbm (beq_iff_eq.mp he)), empty_mem_false] at hm
          exact Bool.noConfusion hm
      · rw [if_neg (fun he => hbx (beq_iff_eq.mp he))] at hm
        dsimp only [BitTrie.mem] at hm
        by_cases hbm : m % 2 = 0
        · rw [if_pos (beq_iff_eq.mpr hbm), empty_mem_false] at hm
          exact Bool.noConfusion hm
        · rw [if_neg (fun he => hbm (beq_iff_eq.mp he))] at hm
          rcases bitTrie_insert_mem d' (x / 2) (m / 2) .empty (by rw [h2] at hx; omega) (by rw [h2] at hmLt; omega) hm with hdiv | hemp
          · exact Or.inl (by omega)
          · rw [empty_mem_false] at hemp; exact Bool.noConfusion hemp
    | node l r =>
      dsimp only [BitTrie.insert] at hm
      by_cases hbx : x % 2 = 0
      · rw [if_pos (beq_iff_eq.mpr hbx)] at hm
        dsimp only [BitTrie.mem] at hm ⊢
        by_cases hbm : m % 2 = 0
        · have hb : (m % 2 == 0) = true := beq_iff_eq.mpr hbm
          rw [if_pos hb] at hm; rw [if_pos hb]
          rcases bitTrie_insert_mem d' (x / 2) (m / 2) l (by rw [h2] at hx; omega) (by rw [h2] at hmLt; omega) hm with hdiv | hl
          · exact Or.inl (by omega)
          · exact Or.inr hl
        · have hfn := fun he : (m % 2 == 0) = true => hbm (beq_iff_eq.mp he)
          rw [if_neg hfn] at hm; rw [if_neg hfn]
          exact Or.inr hm
      · rw [if_neg (fun he => hbx (beq_iff_eq.mp he))] at hm
        dsimp only [BitTrie.mem] at hm ⊢
        by_cases hbm : m % 2 = 0
        · have hb : (m % 2 == 0) = true := beq_iff_eq.mpr hbm
          rw [if_pos hb] at hm; rw [if_pos hb]
          exact Or.inr hm
        · have hfn := fun he : (m % 2 == 0) = true => hbm (beq_iff_eq.mp he)
          rw [if_neg hfn] at hm; rw [if_neg hfn]
          rcases bitTrie_insert_mem d' (x / 2) (m / 2) r (by rw [h2] at hx; omega) (by rw [h2] at hmLt; omega) hm with hdiv | hr
          · exact Or.inl (by omega)
          · exact Or.inr hr

def memNatList (x : Nat) : List Nat → Bool
  | [] => false
  | a :: rest => if x == a then true else memNatList x rest

private theorem memNatList_true_iff (x : Nat) :
    ∀ xs : List Nat, memNatList x xs = true ↔ x ∈ xs
  | [] => by
    constructor
    · intro h; dsimp only [memNatList] at h; exact Bool.noConfusion h
    · intro h; nomatch h
  | a :: rest => by
    dsimp only [memNatList]
    by_cases hxa : x = a
    · subst hxa
      rw [if_pos (beq_iff_eq.mpr rfl)]
      constructor
      · intro _; exact List.Mem.head _
      · intro _; rfl
    · rw [if_neg (fun he => hxa (beq_iff_eq.mp he))]
      constructor
      · intro h; exact List.Mem.tail _ ((memNatList_true_iff x rest).mp h)
      · intro h
        cases h with
        | head => exact absurd rfl hxa
        | tail _ ht => exact (memNatList_true_iff x rest).mpr ht

def allDistinctNat : List Nat → Bool
  | [] => true
  | x :: xs => !memNatList x xs && allDistinctNat xs

private theorem getD_mem_of_lt :
    ∀ (xs : List Nat) (i : Nat), i < xs.length → xs.getD i 0 ∈ xs
  | [], _, hi => by dsimp only [List.length] at hi; omega
  | x :: _, 0, _ => by dsimp only [List.getD, List.get?]; exact List.Mem.head _
  | _ :: xs, i' + 1, hi => by
    dsimp only [List.getD, List.get?]
    exact List.Mem.tail _ (getD_mem_of_lt xs i' (by dsimp only [List.length] at hi; omega))

private theorem getD_lt_of_all_lt :
    ∀ {xs : List Nat} {N : Nat}, (∀ a ∈ xs, a < N) → ∀ {i : Nat}, i < xs.length → xs.getD i 0 < N :=
  fun hAll _ hi => hAll _ (getD_mem_of_lt _ _ hi)

private theorem getD_inj_of_allDistinct :
    ∀ (xs : List Nat) (i j : Nat),
      i < xs.length → j < xs.length → allDistinctNat xs = true → xs.getD i 0 = xs.getD j 0 → i = j
  | [], _, _, hi, _, _, _ => by dsimp only [List.length] at hi; omega
  | x :: xs, 0, 0, _, _, _, _ => rfl
  | x :: xs, 0, j' + 1, _, hj, hdist, heq => by
    dsimp only [allDistinctNat] at hdist
    have hnot : memNatList x xs = false := by
      have hb := boolAndL hdist
      cases hm : memNatList x xs
      · rfl
      · rw [hm] at hb; exact Bool.noConfusion hb
    have hmem : xs.getD j' 0 ∈ xs := getD_mem_of_lt xs j' (by dsimp only [List.length] at hj; omega)
    have hGet0 : (x :: xs).getD 0 0 = x := rfl
    have hGetS : (x :: xs).getD (j' + 1) 0 = xs.getD j' 0 := rfl
    rw [hGet0, hGetS] at heq
    rw [← heq] at hmem
    have htrue := (memNatList_true_iff x xs).mpr hmem
    rw [htrue] at hnot
    exact Bool.noConfusion hnot
  | x :: xs, i' + 1, 0, hi, _, hdist, heq => by
    dsimp only [allDistinctNat] at hdist
    have hnot : memNatList x xs = false := by
      have hb := boolAndL hdist
      cases hm : memNatList x xs
      · rfl
      · rw [hm] at hb; exact Bool.noConfusion hb
    have hmem : xs.getD i' 0 ∈ xs := getD_mem_of_lt xs i' (by dsimp only [List.length] at hi; omega)
    have hGet0 : (x :: xs).getD 0 0 = x := rfl
    have hGetS : (x :: xs).getD (i' + 1) 0 = xs.getD i' 0 := rfl
    rw [hGetS, hGet0] at heq
    rw [heq] at hmem
    have htrue := (memNatList_true_iff x xs).mpr hmem
    rw [htrue] at hnot
    exact Bool.noConfusion hnot
  | x :: xs, i' + 1, j' + 1, hi, hj, hdist, heq => by
    dsimp only [allDistinctNat] at hdist
    have hGetI : (x :: xs).getD (i' + 1) 0 = xs.getD i' 0 := rfl
    have hGetJ : (x :: xs).getD (j' + 1) 0 = xs.getD j' 0 := rfl
    rw [hGetI, hGetJ] at heq
    have := getD_inj_of_allDistinct xs i' j'
      (by dsimp only [List.length] at hi; omega)
      (by dsimp only [List.length] at hj; omega)
      (boolAndR hdist) heq
    omega

def unpackBase : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, b, x => (x % b) :: unpackBase k b (x / b)

private theorem unpackBase_length : ∀ (k b x : Nat), (unpackBase k b x).length = k
  | 0, _, _ => rfl
  | k' + 1, b, x => by dsimp only [unpackBase, List.length]; rw [unpackBase_length k' b (x / b)]

private theorem unpackBase_lt :
    ∀ (k b x : Nat), b ≥ 1 → ∀ a ∈ unpackBase k b x, a < b
  | 0, _, _, _, _, hm => nomatch hm
  | k' + 1, b, x, hb, a, hm => by
    dsimp only [unpackBase] at hm
    cases hm with
    | head => exact Nat.mod_lt x hb
    | tail _ ht => exact unpackBase_lt k' b (x / b) hb a ht

def maskNegList (n : Nat) (xs : List Nat) : List Nat :=
  xs.map (fun a => (n - a) % n)

private theorem maskNegList_lt (n : Nat) (hn : n ≥ 1) (xs : List Nat) :
    ∀ a ∈ maskNegList n xs, a < n := by
  intro a ha
  dsimp only [maskNegList] at ha
  induction xs with
  | nil => nomatch ha
  | cons y ys ih =>
    dsimp only [List.map] at ha
    cases ha with
    | head => exact Nat.mod_lt _ hn
    | tail _ ht => exact ih ht

private theorem negIdx_invol (n i : Nat) (hi : i < n) : (n - (n - i) % n) % n = i := by
  by_cases hi0 : i = 0
  · subst hi0; rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · have hlt : n - i < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : n - (n - i) = i := by omega
    rw [h2]
    exact Nat.mod_eq_of_lt hi

private theorem memNatList_maskNegList (n : Nat) (hn : n ≥ 1) :
    ∀ (xs : List Nat), (∀ a ∈ xs, a < n) →
      ∀ (i : Nat), i < n → memNatList i (maskNegList n xs) = memNatList ((n - i) % n) xs
  | [], _, _, _ => rfl
  | a :: rest, haLt, i, hiLt => by
    have ha : a < n := haLt a (List.Mem.head _)
    have ih := memNatList_maskNegList n hn rest (fun z hz => haLt z (List.Mem.tail _ hz)) i hiLt
    dsimp only [maskNegList, List.map, memNatList]
    have hEqIff : i = (n - a) % n ↔ (n - i) % n = a := by
      constructor
      · intro h; rw [h]; exact negIdx_invol n a ha
      · intro h; rw [← h]; exact (negIdx_invol n i hiLt).symm
    by_cases he : i = (n - a) % n
    · have he' : (n - i) % n = a := hEqIff.mp he
      rw [if_pos (beq_iff_eq.mpr he), if_pos (beq_iff_eq.mpr he')]
    · have he' : (n - i) % n ≠ a := fun h => he (hEqIff.mpr h)
      rw [if_neg (fun h => he (beq_iff_eq.mp h)), if_neg (fun h => he' (beq_iff_eq.mp h))]
      exact ih

def maskOrBits : List Nat → Nat
  | [] => 0
  | a :: rest => (1 <<< a) ||| maskOrBits rest

private theorem one_testBit (d : Nat) : (1 : Nat).testBit d = decide (d = 0) := by
  cases d with
  | zero => decide
  | succ d' =>
    rw [Nat.testBit_succ]
    have hdiv : (1 : Nat) / 2 = 0 := by decide
    rw [hdiv, Nat.zero_testBit]
    exact (decide_eq_false (Nat.succ_ne_zero d')).symm

private theorem one_shiftLeft_testBit (a i : Nat) :
    ((1 : Nat) <<< a).testBit i = decide (i = a) := by
  rw [Nat.testBit_shiftLeft, one_testBit]
  by_cases hia : i = a
  · subst hia; simp
  · by_cases hge : i ≥ a
    · have hnz : i - a ≠ 0 := by omega
      rw [decide_eq_true hge, decide_eq_false hnz, decide_eq_false hia]; rfl
    · simp [hge, hia]

private theorem maskOrBits_testBit (i : Nat) :
    ∀ (xs : List Nat), (maskOrBits xs).testBit i = memNatList i xs
  | [] => Nat.zero_testBit i
  | a :: rest => by
    dsimp only [maskOrBits, memNatList]
    rw [Nat.testBit_or, one_shiftLeft_testBit, maskOrBits_testBit i rest]
    by_cases he : i = a
    · subst he; simp
    · simp [he]

private theorem maskToNat_testBit :
    ∀ (n : Nat) (v : Vec Bool n) (i : Nat),
      (maskToNat n v).testBit i = if h : i < n then v ⟨i, h⟩ else false
  | 0, _, i => by dsimp only [maskToNat]; rw [Nat.zero_testBit]; simp
  | n' + 1, v, i => by
    dsimp only [maskToNat]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, dif_pos (Nat.zero_lt_succ n')]
      cases v ⟨0, Nat.zero_lt_succ n'⟩
      · rw [if_neg Bool.false_ne_true, Nat.zero_add]; exact decide_eq_false (by omega)
      · rw [if_pos rfl]; exact decide_eq_true (by omega)
    | succ i' =>
      rw [Nat.testBit_succ]
      have hdiv : ((if v ⟨0, Nat.zero_lt_succ n'⟩ then 1 else 0) +
          2 * maskToNat n' (fun j => v j.succ)) / 2 = maskToNat n' (fun j => v j.succ) := by
        cases v ⟨0, Nat.zero_lt_succ n'⟩
        · rw [if_neg Bool.false_ne_true]; omega
        · rw [if_pos rfl]; omega
      rw [hdiv, maskToNat_testBit n' (fun j => v j.succ) i']
      by_cases hi : i' < n'
      · have hi' : i' + 1 < n' + 1 := by omega
        rw [dif_pos hi, dif_pos hi']; rfl
      · have hi' : ¬ (i' + 1 < n' + 1) := by omega
        rw [dif_neg hi, dif_neg hi']

private theorem maskToNat_inj (n : Nat) (v1 v2 : Vec Bool n)
    (h : maskToNat n v1 = maskToNat n v2) : v1 = v2 := by
  funext i
  have ht := congrArg (fun x => Nat.testBit x i.val) h
  dsimp only at ht
  rw [maskToNat_testBit, maskToNat_testBit, dif_pos i.isLt, dif_pos i.isLt] at ht
  exact ht

private theorem maskOrBits_eq_maskToNat (n : Nat) (xs : List Nat) (hlt : ∀ a ∈ xs, a < n) :
    maskOrBits xs = maskToNat n (fun i => memNatList i.val xs) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [maskOrBits_testBit, maskToNat_testBit]
  by_cases hi : i < n
  · rw [dif_pos hi]
  · rw [dif_neg hi]
    cases hmem : memNatList i xs
    · rfl
    · have hIn := (memNatList_true_iff i xs).mp hmem
      exact absurd (hlt i hIn) hi

private theorem maskOrBits_lt_two_pow (n : Nat) (xs : List Nat) (hlt : ∀ a ∈ xs, a < n) :
    maskOrBits xs < 2 ^ n := by
  rw [maskOrBits_eq_maskToNat n xs hlt]
  exact maskToNat_lt_two_pow n _

private theorem maskToNat_snoc :
    ∀ (d : Nat) (u : Vec Bool d) (b : Bool),
      maskToNat (d + 1) (fun i => if h : i.val < d then u ⟨i.val, h⟩ else b) =
        maskToNat d u + (if b then 2 ^ d else 0)
  | 0, _, b => by
    dsimp only [maskToNat]
    have hf : ¬ ((⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).val < 0) := by decide
    rw [dif_neg hf, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  | d' + 1, u, b => by
    have ih := maskToNat_snoc d' (fun j => u j.succ) b
    have hV0 : (if h : (⟨0, Nat.zero_lt_succ (d' + 1)⟩ : Fin (d' + 2)).val < d' + 1
        then u ⟨(⟨0, Nat.zero_lt_succ (d' + 1)⟩ : Fin (d' + 2)).val, h⟩ else b) =
        u ⟨0, Nat.zero_lt_succ d'⟩ := dif_pos (Nat.zero_lt_succ d')
    have hEqFn : (fun j : Fin (d' + 1) =>
        if h : (j.succ : Fin (d' + 2)).val < d' + 1 then u ⟨(j.succ : Fin (d' + 2)).val, h⟩ else b) =
        (fun j : Fin (d' + 1) =>
        if h : j.val < d' then (fun k : Fin d' => u k.succ) ⟨j.val, h⟩ else b) := by
      funext j
      by_cases hj : j.val < d'
      · have hj' : (j.succ : Fin (d' + 2)).val < d' + 1 := by simp [hj]
        rw [dif_pos hj', dif_pos hj]; rfl
      · have hj' : ¬ ((j.succ : Fin (d' + 2)).val < d' + 1) := by simp [hj]
        rw [dif_neg hj', dif_neg hj]
    have hLHS : maskToNat (d' + 2) (fun i => if h : i.val < d' + 1 then u ⟨i.val, h⟩ else b) =
        (if u ⟨0, Nat.zero_lt_succ d'⟩ then 1 else 0) + 2 *
          maskToNat (d' + 1) (fun j : Fin (d' + 1) =>
            if h : j.val < d' then (fun k : Fin d' => u k.succ) ⟨j.val, h⟩ else b) := by
      have hStep : maskToNat (d' + 2) (fun i => if h : i.val < d' + 1 then u ⟨i.val, h⟩ else b) =
          (if (if h : (⟨0, Nat.zero_lt_succ (d' + 1)⟩ : Fin (d' + 2)).val < d' + 1
              then u ⟨(⟨0, Nat.zero_lt_succ (d' + 1)⟩ : Fin (d' + 2)).val, h⟩ else b) then 1 else 0) +
            2 * maskToNat (d' + 1) (fun j : Fin (d' + 1) =>
              if h : (j.succ : Fin (d' + 2)).val < d' + 1 then u ⟨(j.succ : Fin (d' + 2)).val, h⟩ else b) := rfl
      rw [hStep, hV0, hEqFn]
    have hRHS : maskToNat (d' + 1) u =
        (if u ⟨0, Nat.zero_lt_succ d'⟩ then 1 else 0) + 2 * maskToNat d' (fun j => u j.succ) := rfl
    rw [hLHS, hRHS, ih, Nat.pow_succ, Nat.mul_comm (2 ^ d') 2]
    cases b <;> cases u ⟨0, Nat.zero_lt_succ d'⟩ <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> omega

def shift1Mask : (n : Nat) → Vec Bool n → Vec Bool n
  | 0, v => v
  | n' + 1, v => fun i => v ⟨(i.val + 1) % (n' + 1), Nat.mod_lt _ (Nat.zero_lt_succ n')⟩

private theorem unrotNat_maskToNat :
    ∀ (n : Nat), n ≥ 1 → ∀ (v : Vec Bool n),
      unrotNat n (maskToNat n v) = maskToNat n (shift1Mask n v)
  | 0, hn, _ => by omega
  | d + 1, _, v => by
    dsimp only [unrotNat, shift1Mask]
    have hsub : d + 1 - 1 = d := by omega
    rw [hsub]
    have hShiftEq : (fun i : Fin (d + 1) => v ⟨(i.val + 1) % (d + 1), Nat.mod_lt _ (Nat.zero_lt_succ d)⟩) =
        (fun i : Fin (d + 1) => if h : i.val < d then (fun j : Fin d => v j.succ) ⟨i.val, h⟩
          else v ⟨0, Nat.zero_lt_succ d⟩) := by
      funext i
      by_cases hi : i.val < d
      · rw [dif_pos hi]
        have hm : (i.val + 1) % (d + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        exact congrArg v (Fin.ext hm)
      · rw [dif_neg hi]
        have hieq : i.val = d := by omega
        have hm : (i.val + 1) % (d + 1) = 0 := by rw [hieq]; exact Nat.mod_self (d + 1)
        exact congrArg v (Fin.ext hm)
    rw [hShiftEq, maskToNat_snoc d (fun j => v j.succ) (v ⟨0, Nat.zero_lt_succ d⟩)]
    dsimp only [maskToNat]
    cases hb : v ⟨0, Nat.zero_lt_succ d⟩
    · have h0 : (if false = true then (1 : Nat) else 0) = 0 := if_neg Bool.false_ne_true
      have h0d : (if false = true then 2 ^ d else 0) = 0 := if_neg Bool.false_ne_true
      have hc : ((2 * maskToNat d (fun j => v j.succ)) % 2 == 1) = false := by
        cases h' : ((2 * maskToNat d (fun j => v j.succ)) % 2 == 1)
        · rfl
        · have heq := beq_iff_eq.mp h'; omega
      have hNot : ¬ (((2 * maskToNat d (fun j => v j.succ)) % 2 == 1) = true) := by
        rw [hc]; exact Bool.noConfusion
      have hdiv : (2 * maskToNat d (fun j => v j.succ)) / 2 =
          maskToNat d (fun j => v j.succ) := by omega
      rw [h0, Nat.zero_add, h0d, if_neg hNot, hdiv, Nat.add_zero]
    · have h1 : (if true = true then (1 : Nat) else 0) = 1 := if_pos rfl
      have h1d : (if true = true then 2 ^ d else 0) = 2 ^ d := if_pos rfl
      have hc : ((1 + 2 * maskToNat d (fun j => v j.succ)) % 2 == 1) = true := by
        apply beq_iff_eq.mpr; omega
      have hdiv : (1 + 2 * maskToNat d (fun j => v j.succ)) / 2 =
          maskToNat d (fun j => v j.succ) := by omega
      rw [h1, h1d, if_pos hc, hdiv]

private theorem iterate_unrotNat_maskToNat (n : Nat) (hn : n ≥ 1) :
    ∀ (sh : Nat) (v : Vec Bool n),
      iterateN (unrotNat n) sh (maskToNat n v) = maskToNat n (iterateN (shift1Mask n) sh v)
  | 0, _ => rfl
  | sh' + 1, v => by
    dsimp only [iterateN]
    rw [unrotNat_maskToNat n hn v]
    exact iterate_unrotNat_maskToNat n hn sh' (shift1Mask n v)

def insertOrbitTrie (n k : Nat) (useNeg : Bool) (t : BitTrie) (ap : Nat) : BitTrie :=
  let A := unpackBase k n ap
  let t1 := BitTrie.insert n (maskOrBits A) t
  if useNeg then BitTrie.insert n (maskOrBits (maskNegList n A)) t1 else t1

private theorem insertOrbitTrie_mem (n k : Nat) (hn : n ≥ 1) (useNeg : Bool) (t : BitTrie)
    (ap m : Nat) (hmLt : m < 2 ^ n)
    (hmem : (insertOrbitTrie n k useNeg t ap).mem n m = true) :
    t.mem n m = true ∨ m = maskOrBits (unpackBase k n ap) ∨
      (useNeg = true ∧ m = maskOrBits (maskNegList n (unpackBase k n ap))) := by
  dsimp only [insertOrbitTrie] at hmem
  have hAlt : ∀ a ∈ unpackBase k n ap, a < n := unpackBase_lt k n ap hn
  have hBmLt : maskOrBits (unpackBase k n ap) < 2 ^ n := maskOrBits_lt_two_pow n _ hAlt
  by_cases hNeg : useNeg = true
  · rw [if_pos hNeg] at hmem
    have hNegLt : maskOrBits (maskNegList n (unpackBase k n ap)) < 2 ^ n :=
      maskOrBits_lt_two_pow n _ (maskNegList_lt n hn _)
    rcases bitTrie_insert_mem n _ m _ hNegLt hmLt hmem with heqNeg | ht1
    · exact Or.inr (Or.inr ⟨hNeg, heqNeg⟩)
    · rcases bitTrie_insert_mem n _ m t hBmLt hmLt ht1 with heqA | ht
      · exact Or.inr (Or.inl heqA)
      · exact Or.inl ht
  · have hNegF : useNeg = false := by cases useNeg <;> (first | rfl | exact absurd rfl hNeg)
    rw [if_neg (by rw [hNegF]; exact Bool.noConfusion)] at hmem
    rcases bitTrie_insert_mem n _ m t hBmLt hmLt hmem with heqA | ht
    · exact Or.inr (Or.inl heqA)
    · exact Or.inl ht

def trieOfOrbitChunk (n k : Nat) (useNeg : Bool) : List (Nat × Nat × List Nat) → BitTrie → BitTrie
  | [], t => t
  | (ap, _, _) :: rest, t => trieOfOrbitChunk n k useNeg rest (insertOrbitTrie n k useNeg t ap)

private theorem trieOfOrbitChunk_mem (n k : Nat) (hn : n ≥ 1) (useNeg : Bool) :
    ∀ (ch : List (Nat × Nat × List Nat)) (t : BitTrie) (m : Nat),
      m < 2 ^ n → (trieOfOrbitChunk n k useNeg ch t).mem n m = true →
      t.mem n m = true ∨ ∃ o ∈ ch, m = maskOrBits (unpackBase k n o.1) ∨
        (useNeg = true ∧ m = maskOrBits (maskNegList n (unpackBase k n o.1)))
  | [], t, _, _, h => Or.inl h
  | (ap, sp, vr) :: rest, t, m, hmLt, h => by
    dsimp only [trieOfOrbitChunk] at h
    rcases trieOfOrbitChunk_mem n k hn useNeg rest _ m hmLt h with ht1 | ⟨o, hoMem, hoEq⟩
    · rcases insertOrbitTrie_mem n k hn useNeg t ap m hmLt ht1 with ht | horb
      · exact Or.inl ht
      · exact Or.inr ⟨(ap, sp, vr), List.Mem.head _, horb⟩
    · exact Or.inr ⟨o, List.Mem.tail _ hoMem, hoEq⟩

def LeftInvWitness {p q N : Nat} {FF : FqGraphFieldSpec p q}
    (D : FqGraphData N FF) (mask : Vec Bool N) (k : Nat) : Prop :=
  ∃ (fA : Fin k → Fin N) (fS : Fin k → Fin N) (V : Mat (Fin q) k k),
    (∀ j : Fin k, mask (fA j) = true) ∧
    (∀ i j : Fin k, fA i = fA j → i = j) ∧
    (∀ i : Fin k, mask (fS i) = false) ∧
    (∀ i j : Fin k, FF.Fq.finSum k (fun l => FF.Fq.mul (V i l) (D.Gamma (fS l) (fA j))) =
      if i = j then FF.Fq.one else FF.Fq.zero)

private theorem leftInvWitness_transport {p q N k : Nat} {FF : FqGraphFieldSpec p q}
    (D : FqGraphData N FF) (σ σInv : Fin N → Fin N)
    (_hL : ∀ i, σInv (σ i) = i) (hR : ∀ i, σ (σInv i) = i)
    (hG : ∀ x y, D.Gamma (σInv x) (σInv y) = D.Gamma x y)
    (mask w : Vec Bool N) (hw : ∀ i, w i = mask (σ i))
    (hWit : LeftInvWitness D mask k) : LeftInvWitness D w k := by
  obtain ⟨fA, fS, V, hfA, hfAinj, hfS, hVinv⟩ := hWit
  refine ⟨fun j => σInv (fA j), fun i => σInv (fS i), V, ?_, ?_, ?_, ?_⟩
  · intro j; rw [hw, hR]; exact hfA j
  · intro i j heq; apply hfAinj; have h := congrArg σ heq; rw [hR, hR] at h; exact h
  · intro i; rw [hw, hR]; exact hfS i
  · intro i j
    have hEq : (fun l => FF.Fq.mul (V i l) (D.Gamma (σInv (fS l)) (σInv (fA j)))) =
        (fun l => FF.Fq.mul (V i l) (D.Gamma (fS l) (fA j))) := by
      funext l; rw [hG]
    rw [hEq]; exact hVinv i j

def IsCirculant {p q N : Nat} {FF : FqGraphFieldSpec p q}
    (D : FqGraphData N FF) (g : Nat → Fin q) : Prop :=
  ∀ i j : Fin N, D.Gamma i j = g ((j.val + N - i.val) % N)

private theorem shift1_circ_diff (N x y : Nat) (hx : x < N) (hy : y < N) :
    ((y + 1) % N + N - (x + 1) % N) % N = (y + N - x) % N := by
  by_cases hxm : x + 1 < N <;> by_cases hym : y + 1 < N
  · rw [Nat.mod_eq_of_lt hym, Nat.mod_eq_of_lt hxm]
    have h1 : y + 1 + N - (x + 1) = y + N - x := by omega
    rw [h1]
  · have hyLast : y + 1 = N := by omega
    have hm1 : (y + 1) % N = 0 := by rw [hyLast, Nat.mod_self]
    rw [hm1, Nat.mod_eq_of_lt hxm, Nat.zero_add]
    have h1 : y + N - x = N + (N - 1 - x) := by omega
    have h2 : N - (x + 1) = N - 1 - x := by omega
    rw [h1, h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  · have hxLast : x + 1 = N := by omega
    have hm1 : (x + 1) % N = 0 := by rw [hxLast, Nat.mod_self]
    rw [hm1, Nat.mod_eq_of_lt hym, Nat.sub_zero]
    have h1 : y + N - x = y + 1 := by omega
    have h2 : y + 1 + N = N + (y + 1) := by omega
    rw [h1, h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  · have hxLast : x + 1 = N := by omega
    have hyLast : y + 1 = N := by omega
    have hxy : x = y := by omega
    subst hxy
    rw [hxLast, Nat.mod_self, Nat.sub_zero, Nat.zero_add, Nat.mod_self]
    have h1 : x + N - x = N := by omega
    rw [h1, Nat.mod_self]

private theorem negIdx_circ_diff (N x y : Nat) (hx : x < N) (hy : y < N) :
    ((N - y) % N + N - (N - x) % N) % N = (x + N - y) % N := by
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
  · subst hx0; subst hy0
    rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.zero_add, Nat.mod_self]
  · subst hx0
    rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : N - y < N), Nat.sub_zero,
        Nat.zero_add, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  · subst hy0
    rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : N - x < N), Nat.zero_add]
    have h1 : N - (N - x) = x := by omega
    have h2 : x + N - 0 = N + x := by omega
    rw [h1, h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  · rw [Nat.mod_eq_of_lt (by omega : N - y < N), Nat.mod_eq_of_lt (by omega : N - x < N)]
    have h1 : N - y + N - (N - x) = x + N - y := by omega
    rw [h1]

private theorem leftInvWitness_shift1_succ {p q d k : Nat} {FF : FqGraphFieldSpec p q}
    {D : FqGraphData (d + 1) FF} {g : Nat → Fin q} (hCirc : IsCirculant D g)
    (mask : Vec Bool (d + 1))
    (hWit : LeftInvWitness D (shift1Mask (d + 1) mask) k) : LeftInvWitness D mask k := by
  let σ : Fin (d + 1) → Fin (d + 1) := fun i => ⟨(i.val + d) % (d + 1), Nat.mod_lt _ (Nat.zero_lt_succ d)⟩
  let σInv : Fin (d + 1) → Fin (d + 1) := fun i => ⟨(i.val + 1) % (d + 1), Nat.mod_lt _ (Nat.zero_lt_succ d)⟩
  have hL : ∀ i, σInv (σ i) = i := fun i => by
    apply Fin.ext; dsimp only [σ, σInv]
    by_cases hi0 : i.val = 0
    · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self d)]
      exact Nat.mod_self (d + 1)
    · have h1 : (i.val + d) % (d + 1) = i.val - 1 := by
        have h2 : i.val + d = (d + 1) + (i.val - 1) := by omega
        rw [h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have hsum : i.val - 1 + 1 = i.val := by omega
      rw [hsum]; exact Nat.mod_eq_of_lt (by omega)
  have hR : ∀ i, σ (σInv i) = i := fun i => by
    apply Fin.ext; dsimp only [σ, σInv]
    by_cases hiLast : i.val + 1 < d + 1
    · rw [Nat.mod_eq_of_lt hiLast]
      have h2 : i.val + 1 + d = (d + 1) + i.val := by omega
      rw [h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt i.isLt
    · have hiEq : i.val = d := by omega
      rw [hiEq, Nat.mod_self, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
  have hG : ∀ x y, D.Gamma (σInv x) (σInv y) = D.Gamma x y := fun x y => by
    rw [hCirc, hCirc]
    exact congrArg g (shift1_circ_diff (d + 1) x.val y.val x.isLt y.isLt)
  have hw : ∀ i, mask i = (shift1Mask (d + 1) mask) (σ i) := fun i => by
    dsimp only [shift1Mask]
    have heq : σInv (σ i) = i := hL i
    exact (congrArg mask heq).symm
  exact leftInvWitness_transport D σ σInv hL hR hG (shift1Mask (d + 1) mask) mask hw hWit

private theorem leftInvWitness_shift1 {p q : Nat} :
    ∀ {N k : Nat} {FF : FqGraphFieldSpec p q}
      {D : FqGraphData N FF} {g : Nat → Fin q}, IsCirculant D g →
      N ≥ 1 → ∀ (mask : Vec Bool N),
      LeftInvWitness D (shift1Mask N mask) k → LeftInvWitness D mask k
  | 0, _, _, _, _, _, hn, _, _ => by omega
  | _ + 1, _, _, _, _, hCirc, _, mask, hWit =>
    leftInvWitness_shift1_succ hCirc mask hWit

private theorem leftInvWitness_iterate_shift1 {p q N k : Nat} {FF : FqGraphFieldSpec p q}
    {D : FqGraphData N FF} {g : Nat → Fin q} (hCirc : IsCirculant D g) (hn : N ≥ 1) :
    ∀ (sh : Nat) (mask : Vec Bool N),
      LeftInvWitness D (iterateN (shift1Mask N) sh mask) k → LeftInvWitness D mask k
  | 0, _, h => h
  | sh' + 1, mask, h => by
    dsimp only [iterateN] at h
    exact leftInvWitness_shift1 hCirc hn mask (leftInvWitness_iterate_shift1 hCirc hn sh' (shift1Mask N mask) h)

def negMask (n : Nat) (v : Vec Bool n) : Vec Bool n :=
  fun i => v ⟨(n - i.val) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

private theorem leftInvWitness_negMask {p q N k : Nat} {FF : FqGraphFieldSpec p q}
    {D : FqGraphData N FF} {g : Nat → Fin q} (hCirc : IsCirculant D g)
    (hn : N ≥ 1) (mask : Vec Bool N)
    (hWit : LeftInvWitness D mask k) : LeftInvWitness D (negMask N mask) k := by
  let σ : Fin N → Fin N := fun i =>
    ⟨(N - i.val) % N, Nat.mod_lt _ hn⟩
  have hInv : ∀ i, σ (σ i) = i := fun i => Fin.ext (negIdx_invol N i.val i.isLt)
  have hG : ∀ x y, D.Gamma (σ x) (σ y) = D.Gamma x y := fun x y => by
    rw [hCirc (σ x) (σ y), negIdx_circ_diff N x.val y.val x.isLt y.isLt, ← hCirc y x, D.hSym]
  exact leftInvWitness_transport D σ σ hInv hInv hG mask (negMask N mask) (fun _ => rfl) hWit

def checkCirculantSym (N q : Nat) (gList : List Nat) : Bool :=
  decide (1 ≤ N) && decide (1 ≤ q) && (gList.length == N) &&
  allListBool gList (fun r => decide (r < q)) &&
  allFinBool N (fun r => gList.getD r 0 == gList.getD ((N - r) % N) 0)

def circulantGamma (N q : Nat) (hq : q ≥ 1) (gList : List Nat) : Mat (Fin q) N N :=
  fun i j => ⟨gList.getD ((j.val + N - i.val) % N) 0 % q, Nat.mod_lt _ hq⟩

theorem circulantGamma_sym (N q : Nat) (hq : q ≥ 1) (gList : List Nat)
    (hSym : checkCirculantSym N q gList = true) :
    ∀ i j : Fin N, circulantGamma N q hq gList i j = circulantGamma N q hq gList j i := by
  intro i j
  apply Fin.ext
  dsimp only [circulantGamma]
  have hAllEq := allFinBool_sound (boolAndR hSym)
  have hb4 := boolAndL hSym
  have hb3 := boolAndL hb4
  have hb2 := boolAndL hb3
  have hN1 : 1 ≤ N := of_decide_eq_true (boolAndL hb2)
  have hidxLt : (j.val + N - i.val) % N < N := Nat.mod_lt _ hN1
  have hEq := beq_iff_eq.mp (hAllEq ((j.val + N - i.val) % N) hidxLt)
  have hDiff : (N - (j.val + N - i.val) % N) % N = (i.val + N - j.val) % N := by
    by_cases hij : j.val ≥ i.val
    · have hj : j.val + N - i.val = N + (j.val - i.val) := by omega
      rw [hj, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega : j.val - i.val < N)]
      by_cases heq : j.val = i.val
      · rw [heq, Nat.sub_self, Nat.sub_zero, Nat.mod_self]
        have hi2 : i.val + N - i.val = N := by omega
        rw [hi2, Nat.mod_self]
      · have hgt : j.val - i.val > 0 := by omega
        have hlt : N - (j.val - i.val) < N := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hi2 : i.val + N - j.val = N - (j.val - i.val) := by omega
        rw [hi2, Nat.mod_eq_of_lt hlt]
    · have hlt : j.val + N - i.val < N := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hi2 : N - (j.val + N - i.val) = i.val - j.val := by omega
      have hsub : i.val - j.val < N := by omega
      have hi3 : i.val + N - j.val = N + (i.val - j.val) := by omega
      rw [hi2, Nat.mod_eq_of_lt hsub, hi3, Nat.add_mod, Nat.mod_self, Nat.zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt hsub]
  rw [hEq, hDiff]

def circulantGraphData {p q : Nat} (N : Nat) (FF : FqGraphFieldSpec p q)
    (gList : List Nat) (hSym : checkCirculantSym N q gList = true) : FqGraphData N FF :=
  { Gamma := circulantGamma N q (by have := FF.hq2; omega) gList
    hSym := circulantGamma_sym N q (by have := FF.hq2; omega) gList hSym }

theorem circulantGraphData_isCirculant {p q : Nat} (N : Nat) (FF : FqGraphFieldSpec p q)
    (gList : List Nat) (hSym : checkCirculantSym N q gList = true) :
    IsCirculant (circulantGraphData N FF gList hSym)
      (fun r => ⟨gList.getD r 0 % q, Nat.mod_lt _ (by have := FF.hq2; omega)⟩) :=
  fun _ _ => rfl

def checkGeneralGammaSym (N q : Nat) (gammaRows : List (List Nat)) : Bool :=
  decide (1 ≤ N) && decide (1 ≤ q) && (gammaRows.length == N) &&
  allListBool gammaRows (fun row => (row.length == N) && allListBool row (fun v => decide (v < q))) &&
  allFinBool N (fun i => allFinBool N (fun j =>
    (gammaRows.getD i []).getD j 0 == (gammaRows.getD j []).getD i 0))

def generalGamma (N q : Nat) (hq : q ≥ 1) (gammaRows : List (List Nat)) : Mat (Fin q) N N :=
  fun i j => ⟨(gammaRows.getD i.val []).getD j.val 0 % q, Nat.mod_lt _ hq⟩

theorem generalGamma_sym (N q : Nat) (hq : q ≥ 1) (gammaRows : List (List Nat))
    (hSym : checkGeneralGammaSym N q gammaRows = true) :
    ∀ i j : Fin N, generalGamma N q hq gammaRows i j = generalGamma N q hq gammaRows j i := by
  intro i j
  apply Fin.ext
  dsimp only [generalGamma]
  have hi := allFinBool_sound (boolAndR hSym) i.val i.isLt
  have hj := allFinBool_sound hi j.val j.isLt
  rw [beq_iff_eq.mp hj]

def generalGraphData {p q : Nat} (N : Nat) (FF : FqGraphFieldSpec p q)
    (gammaRows : List (List Nat)) (hSym : checkGeneralGammaSym N q gammaRows = true) :
    FqGraphData N FF :=
  { Gamma := generalGamma N q (by have := FF.hq2; omega) gammaRows
    hSym := generalGamma_sym N q (by have := FF.hq2; omega) gammaRows hSym }

/-! ## 4. Verified SWAR (SIMD-within-a-Register `Nat`) Engine (`p = 2, q ≤ 8`) -/

private theorem finSum_succ_head {F : Type} (R : CommRingSpec F) :
    ∀ (n : Nat) (f : Fin (n + 1) → F),
      R.finSum (n + 1) f = R.add (f ⟨0, Nat.zero_lt_succ n⟩) (R.finSum n (fun i => f i.succ))
  | 0, f => by
    dsimp only [CommRingSpec.finSum]
    rw [R.zero_add, R.add_comm, R.zero_add]
  | n' + 1, f => by
    have ih := finSum_succ_head R n' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hL : R.finSum (n' + 2) f =
        R.add (R.finSum (n' + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
              (f ⟨n' + 1, Nat.lt_succ_self (n' + 1)⟩) := rfl
    have hSub : (fun i : Fin n' => f ⟨(i.succ : Fin (n' + 1)).val, Nat.lt_succ_of_lt i.succ.isLt⟩) =
        (fun i : Fin n' => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) := rfl
    have hR : R.finSum (n' + 1) (fun i => f i.succ) =
        R.add (R.finSum n' (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩))
              (f ⟨n' + 1, Nat.lt_succ_self (n' + 1)⟩) := rfl
    rw [hL, ih, hSub, R.add_assoc, ← hR]

def laneAt (x j : Nat) : Nat := (x >>> (4 * j)) &&& 15

private theorem laneAt_testBit (x j b : Nat) :
    (laneAt x j).testBit b = (decide (b < 4) && x.testBit (4 * j + b)) := by
  dsimp only [laneAt]
  rw [Nat.testBit_and, Nat.testBit_shiftRight, (by decide : (15 : Nat) = 2 ^ 4 - 1),
      Nat.testBit_two_pow_sub_one, Bool.and_comm]

private theorem laneAt_zero (j : Nat) : laneAt 0 j = 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [laneAt_testBit, Nat.zero_testBit, Bool.and_false, Nat.zero_testBit]

private theorem eq_of_laneAt_eq (x y : Nat) (h : ∀ j, laneAt x j = laneAt y j) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / 4
  let b := i % 4
  have hdiv : 4 * j + b = i := by omega
  have hb : b < 4 := by omega
  have ht := congrArg (fun z => Nat.testBit z b) (h j)
  dsimp only at ht
  rw [laneAt_testBit, laneAt_testBit, decide_eq_true hb, Bool.true_and, Bool.true_and, hdiv] at ht
  exact ht

private theorem testBit_lt_two_pow (x e b : Nat) (hx : x < 2 ^ e) (hb : b ≥ e) :
    x.testBit b = false := by
  have hmod := congrArg (fun z => z.testBit b) (Nat.mod_eq_of_lt hx)
  dsimp only at hmod
  rw [Nat.testBit_mod_two_pow, decide_eq_false (by omega), Bool.false_and] at hmod
  exact hmod.symm

private theorem laneAt_lt_16 (x j : Nat) : laneAt x j < 16 := by
  dsimp only [laneAt]
  have hEq : (x >>> (4 * j)) &&& 15 = (x >>> (4 * j)) % 2 ^ 4 := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_and, Nat.testBit_mod_two_pow, (by decide : (15 : Nat) = 2 ^ 4 - 1),
        Nat.testBit_two_pow_sub_one, Bool.and_comm]
  rw [hEq]
  exact Nat.mod_lt _ (by decide)

private theorem laneAt_xor (x y j : Nat) :
    laneAt (x ^^^ y) j = (laneAt x j) ^^^ (laneAt y j) := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [laneAt_testBit, Nat.testBit_xor, Nat.testBit_xor, laneAt_testBit, laneAt_testBit]
  by_cases hb : b < 4
  · simp [hb]
  · simp [hb]

private theorem laneAt_and (x y j : Nat) :
    laneAt (x &&& y) j = (laneAt x j) &&& (laneAt y j) := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [laneAt_testBit, Nat.testBit_and, Nat.testBit_and, laneAt_testBit, laneAt_testBit]
  by_cases hb : b < 4
  · simp [hb]
  · simp [hb]

private theorem laneAt_pack_step (a y : Nat) (ha : a < 16) :
    ∀ j, laneAt (a + 16 * y) j = if j = 0 then a else laneAt y (j - 1)
  | 0 => by
    dsimp only [laneAt]
    have h0 : 4 * 0 = 0 := rfl
    rw [h0, Nat.shiftRight_zero, if_pos rfl]
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_and, (by decide : (15 : Nat) = 2 ^ 4 - 1), Nat.testBit_two_pow_sub_one, Bool.and_comm]
    have hmod : (a + 16 * y) % 2 ^ 4 = a := by
      have : (2 : Nat) ^ 4 = 16 := by decide
      rw [this]; omega
    have hm := congrArg (fun z => Nat.testBit z b) hmod
    dsimp only at hm
    rw [Nat.testBit_mod_two_pow] at hm
    by_cases hb : b < 4
    · rw [decide_eq_true hb, Bool.true_and] at hm ⊢; exact hm
    · rw [decide_eq_false hb, Bool.false_and]
      exact (testBit_lt_two_pow a 4 b ha (by omega)).symm
  | j' + 1 => by
    dsimp only [laneAt]
    rw [Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero j')]
    have h1 : (a + 16 * y) >>> (4 * (j' + 1)) = y >>> (4 * j') := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hp : 2 ^ (4 * (j' + 1)) = 16 * 2 ^ (4 * j') := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hp, ← Nat.div_div_eq_div_mul]
      have hdiv16 : (a + 16 * y) / 16 = y := by omega
      rw [hdiv16]
    rw [h1]

private theorem laneAt_shiftLeft (x s : Nat) (hs : s < 4)
    (hx : ∀ j', laneAt x j' < 2 ^ (4 - s)) :
    ∀ j, laneAt (x <<< s) j = (laneAt x j) <<< s := by
  intro j
  apply Nat.eq_of_testBit_eq; intro b
  rw [laneAt_testBit, Nat.testBit_shiftLeft]
  by_cases hb : b < 4
  · rw [decide_eq_true hb, Bool.true_and, Nat.testBit_shiftLeft]
    by_cases hbs : b ≥ s
    · have h4j : 4 * j + b ≥ s := by omega
      have hsub : 4 * j + b - s = 4 * j + (b - s) := by omega
      rw [decide_eq_true h4j, decide_eq_true hbs, Bool.true_and, Bool.true_and, hsub,
          laneAt_testBit, decide_eq_true (by omega : b - s < 4), Bool.true_and]
    · rw [decide_eq_false hbs, Bool.false_and]
      cases j with
      | zero =>
        have hge : ¬ (4 * 0 + b ≥ s) := by omega
        rw [decide_eq_false hge, Bool.false_and]
      | succ j' =>
        have h4j : 4 * (j' + 1) + b ≥ s := by omega
        have hsub : 4 * (j' + 1) + b - s = 4 * j' + (4 + b - s) := by omega
        rw [decide_eq_true h4j, Bool.true_and, hsub]
        have hlt4 : 4 + b - s < 4 := by omega
        have hge : 4 + b - s ≥ 4 - s := by omega
        have hf := testBit_lt_two_pow (laneAt x j') (4 - s) (4 + b - s) (hx j') hge
        rw [laneAt_testBit, decide_eq_true hlt4, Bool.true_and] at hf
        exact hf
  · rw [decide_eq_false hb, Bool.false_and]
    have hxpow : (laneAt x j) <<< s < 2 ^ 4 := by
      rw [Nat.shiftLeft_eq]
      have hmul : laneAt x j * 2 ^ s < 2 ^ (4 - s) * 2 ^ s :=
        Nat.mul_lt_mul_of_pos_right (hx j) (Nat.pow_pos (by decide))
      rw [← Nat.pow_add, show (4 - s) + s = 4 by omega] at hmul
      exact hmul
    exact (testBit_lt_two_pow ((laneAt x j) <<< s) 4 b hxpow (by omega)).symm

def swarOnesMask : Nat → Nat
  | 0 => 0
  | k' + 1 => 1 + 16 * swarOnesMask k'

private theorem laneAt_swarOnesMask :
    ∀ (k j : Nat), laneAt (swarOnesMask k) j = if j < k then 1 else 0
  | 0, j => by dsimp only [swarOnesMask, laneAt]; simp
  | k' + 1, 0 => by
    dsimp only [swarOnesMask]
    rw [laneAt_pack_step 1 (swarOnesMask k') (by decide) 0]
    simp
  | k' + 1, j' + 1 => by
    dsimp only [swarOnesMask]
    rw [laneAt_pack_step 1 (swarOnesMask k') (by decide) (j' + 1), if_neg (Nat.succ_ne_zero j'),
        Nat.add_sub_cancel, laneAt_swarOnesMask k' j']
    by_cases hj : j' < k' <;> simp [hj]

def swarPayloadMask (q : Nat) : Nat → Nat
  | 0 => 0
  | k' + 1 => (q - 1) + 16 * swarPayloadMask q k'

private theorem laneAt_swarPayloadMask (q : Nat) (hq : q ≤ 16) :
    ∀ (k j : Nat), laneAt (swarPayloadMask q k) j = if j < k then q - 1 else 0
  | 0, j => by dsimp only [swarPayloadMask, laneAt]; simp
  | k' + 1, 0 => by
    dsimp only [swarPayloadMask]
    rw [laneAt_pack_step (q - 1) (swarPayloadMask q k') (by omega) 0]
    simp
  | k' + 1, j' + 1 => by
    dsimp only [swarPayloadMask]
    rw [laneAt_pack_step (q - 1) (swarPayloadMask q k') (by omega) (j' + 1),
        if_neg (Nat.succ_ne_zero j'), Nat.add_sub_cancel, laneAt_swarPayloadMask q hq k' j']
    by_cases hj : j' < k' <;> simp [hj]

def mul2Scalar (q modMask e z : Nat) : Nat :=
  let sh := z <<< 1
  let hi := (sh >>> e) &&& 1
  let lo := sh &&& (q - 1)
  lo ^^^ (if hi == 1 then modMask else 0)

def mulModAdd (hi modMask : Nat) : Nat :=
  (if modMask % 2 == 1 then hi else 0) ^^^
  (if (modMask / 2) % 2 == 1 then (hi <<< 1) else 0) ^^^
  (if (modMask / 4) % 2 == 1 then (hi <<< 2) else 0)

def mul2Swar (ones payloadMask modMask e x : Nat) : Nat :=
  let sh := x <<< 1
  let hi := (sh >>> e) &&& ones
  let lo := sh &&& payloadMask
  lo ^^^ mulModAdd hi modMask

private theorem laneAt_shr_and_ones (sh e k j : Nat) (he : e ≥ 1) (he3 : e ≤ 3) :
    laneAt ((sh >>> e) &&& swarOnesMask k) j =
      if j < k then ((laneAt sh j) >>> e) &&& 1 else 0 := by
  rw [laneAt_and, laneAt_swarOnesMask]
  by_cases hj : j < k
  · rw [if_pos hj, if_pos hj]
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_and, laneAt_testBit]
    cases b with
    | zero =>
      have h10 : (1 : Nat).testBit 0 = true := by decide
      rw [h10, Bool.and_true, decide_eq_true (by decide : 0 < 4), Bool.true_and,
          Nat.testBit_shiftRight, Nat.testBit_and, h10, Bool.and_true,
          Nat.testBit_shiftRight, Nat.add_zero, Nat.add_zero,
          laneAt_testBit, decide_eq_true (by omega : e < 4), Bool.true_and,
          Nat.add_comm e (4 * j)]
    | succ b' =>
      have h1s : (1 : Nat).testBit (b' + 1) = false := by
        rw [Nat.testBit_succ, (by decide : (1 : Nat) / 2 = 0), Nat.zero_testBit]
      rw [Nat.testBit_and, h1s, Bool.and_false, Bool.and_false]
  · rw [if_neg hj, if_neg hj, Nat.and_zero]

private theorem laneAt_mulModAdd (hi modMask : Nat) (hmod : modMask < 8)
    (hHi : ∀ j', laneAt hi j' ≤ 1) (j : Nat) :
    laneAt (mulModAdd hi modMask) j = if laneAt hi j = 1 then modMask else 0 := by
  dsimp only [mulModAdd]
  rw [laneAt_xor, laneAt_xor]
  have h1 : laneAt (if modMask % 2 == 1 then hi else 0) j =
      if laneAt hi j = 1 then (if modMask % 2 == 1 then 1 else 0) else 0 := by
    by_cases hm : (modMask % 2 == 1) = true
    · rw [if_pos hm, if_pos hm]
      have hj := hHi j
      cases hl : laneAt hi j with
      | zero => simp [laneAt]
      | succ n =>
        have hn0 : n = 0 := by omega
        subst hn0; rfl
    · rw [if_neg hm, if_neg hm]
      simp [laneAt]
  have h2 : laneAt (if (modMask / 2) % 2 == 1 then (hi <<< 1) else 0) j =
      if laneAt hi j = 1 then (if (modMask / 2) % 2 == 1 then 2 else 0) else 0 := by
    have hSh1 : laneAt (hi <<< 1) j = (laneAt hi j) <<< 1 :=
      laneAt_shiftLeft hi 1 (by decide) (fun j' => by have := hHi j'; omega) j
    by_cases hm : ((modMask / 2) % 2 == 1) = true
    · rw [if_pos hm, if_pos hm, hSh1]
      have hj := hHi j
      cases hl : laneAt hi j with
      | zero => rfl
      | succ n =>
        have hn0 : n = 0 := by omega
        subst hn0; rfl
    · rw [if_neg hm, if_neg hm]
      simp [laneAt]
  have h4 : laneAt (if (modMask / 4) % 2 == 1 then (hi <<< 2) else 0) j =
      if laneAt hi j = 1 then (if (modMask / 4) % 2 == 1 then 4 else 0) else 0 := by
    have hSh2 : laneAt (hi <<< 2) j = (laneAt hi j) <<< 2 :=
      laneAt_shiftLeft hi 2 (by decide) (fun j' => by have := hHi j'; omega) j
    by_cases hm : ((modMask / 4) % 2 == 1) = true
    · rw [if_pos hm, if_pos hm, hSh2]
      have hj := hHi j
      cases hl : laneAt hi j with
      | zero => rfl
      | succ n =>
        have hn0 : n = 0 := by omega
        subst hn0; rfl
    · rw [if_neg hm, if_neg hm]
      simp [laneAt]
  rw [h1, h2, h4]
  have hj := hHi j
  cases hl : laneAt hi j with
  | zero => simp
  | succ n =>
    have hn0 : n = 0 := by omega
    subst hn0; simp only [ite_true]
    have hRecon : ((if (modMask % 2 == 1) = true then 1 else 0) ^^^
        (if ((modMask / 2) % 2 == 1) = true then 2 else 0)) ^^^
        (if ((modMask / 4) % 2 == 1) = true then 4 else 0) = modMask := by
      have hm0 : modMask % 2 = 0 ∨ modMask % 2 = 1 := by omega
      have hm1 : (modMask / 2) % 2 = 0 ∨ (modMask / 2) % 2 = 1 := by omega
      have hm2 : (modMask / 4) % 2 = 0 ∨ (modMask / 4) % 2 = 1 := by omega
      rcases hm0 with h0 | h0 <;> rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2'
      · have : modMask = 0 := by omega
        subst this; decide
      · have : modMask = 4 := by omega
        subst this; decide
      · have : modMask = 2 := by omega
        subst this; decide
      · have : modMask = 6 := by omega
        subst this; decide
      · have : modMask = 1 := by omega
        subst this; decide
      · have : modMask = 5 := by omega
        subst this; decide
      · have : modMask = 3 := by omega
        subst this; decide
      · have : modMask = 7 := by omega
        subst this; decide
    exact hRecon

private theorem laneAt_mul2Swar (k q modMask e x : Nat)
    (hq : q = 4 ∨ q = 8) (he_q : 2 ^ e = q) (hmod : modMask < q)
    (hx : ∀ j', (j' < k → laneAt x j' < q) ∧ (j' ≥ k → laneAt x j' = 0)) (j : Nat) :
    laneAt (mul2Swar (swarOnesMask k) (swarPayloadMask q k) modMask e x) j =
      if j < k then mul2Scalar q modMask e (laneAt x j) else 0 := by
  have heRange : (e = 2 ∨ e = 3) := by
    rcases hq with h4 | h8
    · subst h4
      have he2 : e = 2 := by
        cases e with
        | zero => simp at he_q
        | succ e1 => cases e1 with
          | zero => simp at he_q
          | succ e2 => cases e2 with
            | zero => rfl
            | succ e3 =>
              have hgt : 2 ^ 3 ≤ 2 ^ (e3 + 3) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
      exact Or.inl he2
    · subst h8
      have he3 : e = 3 := by
        cases e with
        | zero => simp at he_q
        | succ e1 => cases e1 with
          | zero => simp at he_q
          | succ e2 => cases e2 with
            | zero => simp at he_q
            | succ e3 => cases e3 with
              | zero => rfl
              | succ e4 =>
                have hgt : 2 ^ 4 ≤ 2 ^ (e4 + 4) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
      exact Or.inr he3
  have hqLe8 : q ≤ 8 := by rcases hq with h | h <;> subst h <;> omega
  have hModLt8 : modMask < 8 := by omega
  have hxLt8 : ∀ j', laneAt x j' < 8 := fun j' => by
    by_cases hjk : j' < k
    · exact Nat.lt_of_lt_of_le ((hx j').1 hjk) hqLe8
    · rw [(hx j').2 (by omega)]; decide
  dsimp only [mul2Swar]
  rw [laneAt_xor, laneAt_and, laneAt_swarPayloadMask q (by omega)]
  have hSh : laneAt (x <<< 1) j = (laneAt x j) <<< 1 :=
    laneAt_shiftLeft x 1 (by decide) hxLt8 j
  have hHiMask : ∀ j', laneAt (((x <<< 1) >>> e) &&& swarOnesMask k) j' ≤ 1 := fun j' => by
    rw [laneAt_shr_and_ones (x <<< 1) e k j' (by rcases heRange with h | h <;> subst h <;> decide)
        (by rcases heRange with h | h <;> subst h <;> decide)]
    by_cases hjk : j' < k
    · rw [if_pos hjk]
      have heq : ((laneAt (x <<< 1) j') >>> e) &&& 1 = ((laneAt (x <<< 1) j') >>> e) % 2 ^ 1 := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_and, Nat.testBit_mod_two_pow, (by decide : (1 : Nat) = 2 ^ 1 - 1),
            Nat.testBit_two_pow_sub_one, Bool.and_comm]
      rw [heq]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    · rw [if_neg hjk]; decide
  rw [laneAt_mulModAdd _ modMask hModLt8 hHiMask j,
      laneAt_shr_and_ones (x <<< 1) e k j (by rcases heRange with h | h <;> subst h <;> decide)
        (by rcases heRange with h | h <;> subst h <;> decide)]
  by_cases hj : j < k
  · rw [if_pos hj, if_pos hj, if_pos hj, hSh]
    dsimp only [mul2Scalar]
    by_cases hhi : ((((laneAt x j <<< 1) >>> e) &&& 1) = 1)
    · have hb : (((((laneAt x j <<< 1) >>> e) &&& 1) == 1) = true) := beq_iff_eq.mpr hhi
      rw [if_pos hb, if_pos hhi]
    · have hb : (((((laneAt x j <<< 1) >>> e) &&& 1) == 1) = false) := by
        cases h' : ((((laneAt x j <<< 1) >>> e) &&& 1) == 1)
        · rfl
        · exact absurd (beq_iff_eq.mp h') hhi
      have hNot : ¬ (((((laneAt x j <<< 1) >>> e) &&& 1) == 1) = true) := by
        rw [hb]; exact Bool.noConfusion
      rw [if_neg hNot, if_neg hhi]
  · rw [if_neg hj, if_neg hj, if_neg hj, Nat.and_zero]
    have h01 : (0 : Nat) ≠ 1 := by decide
    rw [if_neg h01, Nat.xor_zero]

def swarScale (ones payloadMask modMask e a row : Nat) : Nat :=
  let r0 := if a % 2 == 1 then row else 0
  let r1 :=
    if a / 2 > 0 then
      let row2 := mul2Swar ones payloadMask modMask e row
      let t1 := if (a / 2) % 2 == 1 then row2 else 0
      let t2 := if a / 4 > 0 then mul2Swar ones payloadMask modMask e row2 else 0
      t1 ^^^ t2
    else 0
  r0 ^^^ r1

def checkSwarCompat (q modMask e : Nat) (FF : FqGraphFieldSpec 2 q) : Bool :=
  decide (q = 2 || q = 4 || q = 8) && decide (2 ^ e = q) && decide (modMask < q) &&
  (FF.Fq.zero.val == 0) && (FF.Fq.one.val == 1) &&
  allFinBool q (fun x => allFinBool q (fun y =>
    if hx : x < q then if hy : y < q then
      decide (x ^^^ y = (FF.Fq.add ⟨x, hx⟩ ⟨y, hy⟩).val)
    else true else true)) &&
  (if hq4 : 4 ≤ q then
    allFinBool q (fun x =>
      if hx : x < q then
        decide (mul2Scalar q modMask e x = (FF.Fq.mul ⟨2, by omega⟩ ⟨x, hx⟩).val)
      else true) &&
    (if q == 8 then
      decide ((FF.Fq.mul ⟨2, by omega⟩ ⟨2, by omega⟩).val = 4)
    else true)
  else true)

private theorem swarCompat_props {q modMask e : Nat} {FF : FqGraphFieldSpec 2 q}
    (hc : checkSwarCompat q modMask e FF = true) :
    (q = 2 ∨ q = 4 ∨ q = 8) ∧ (2 ^ e = q) ∧ (modMask < q) ∧
    (FF.Fq.zero.val = 0) ∧ (FF.Fq.one.val = 1) ∧
    (∀ x y : Fin q, (FF.Fq.add x y).val = x.val ^^^ y.val) ∧
    (∀ (hq4 : 4 ≤ q) (x : Fin q),
      mul2Scalar q modMask e x.val = (FF.Fq.mul ⟨2, by omega⟩ x).val) ∧
    (∀ (hq8 : q = 8), (FF.Fq.mul ⟨2, by omega⟩ ⟨2, by omega⟩).val = 4) := by
  dsimp only [checkSwarCompat] at hc
  have hMulAll := boolAndR hc
  have hb5 := boolAndL hc
  have hAddAll := allFinBool_sound (boolAndR hb5)
  have hb4 := boolAndL hb5
  have hOne : FF.Fq.one.val = 1 := beq_iff_eq.mp (boolAndR hb4)
  have hb3 := boolAndL hb4
  have hZero : FF.Fq.zero.val = 0 := beq_iff_eq.mp (boolAndR hb3)
  have hb2 := boolAndL hb3
  have hMod : modMask < q := of_decide_eq_true (boolAndR hb2)
  have hb1 := boolAndL hb2
  have heq : 2 ^ e = q := of_decide_eq_true (boolAndR hb1)
  have hq : q = 2 ∨ q = 4 ∨ q = 8 := by
    have hd := of_decide_eq_true (boolAndL hb1)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
    rcases hd with (h2 | h4) | h8
    · exact Or.inl h2
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr h8)
  have hAdd : ∀ x y : Fin q, (FF.Fq.add x y).val = x.val ^^^ y.val := fun x y => by
    have h1 := allFinBool_sound (hAddAll x.val x.isLt) y.val y.isLt
    rw [dif_pos x.isLt, dif_pos y.isLt] at h1
    exact (of_decide_eq_true h1).symm
  refine ⟨hq, heq, hMod, hZero, hOne, hAdd, ?_, ?_⟩
  · intro hq4 x
    rw [dif_pos hq4] at hMulAll
    have hx := allFinBool_sound (boolAndL hMulAll) x.val x.isLt
    rw [dif_pos x.isLt] at hx
    exact of_decide_eq_true hx
  · intro hq8
    have hq4 : 4 ≤ q := by omega
    rw [dif_pos hq4] at hMulAll
    have hm := boolAndR hMulAll
    have hb8 : (q == 8) = true := beq_iff_eq.mpr hq8
    rw [if_pos hb8] at hm
    exact of_decide_eq_true hm

private theorem nat_xor_decomp3 (a : Nat) (ha : a < 8) :
    (if a % 2 = 1 then 1 else 0) ^^^
      ((if (a / 2) % 2 = 1 then 2 else 0) ^^^ (if a / 4 > 0 then 4 else 0)) = a := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem swarScale_decomp_mul {q modMask e : Nat} {FF : FqGraphFieldSpec 2 q}
    (hc : checkSwarCompat q modMask e FF = true)
    (hq4 : 4 ≤ q) (hq8 : q ≤ 8) (a val : Fin q) :
    (FF.Fq.mul a val).val =
      ((if a.val % 2 = 1 then val.val else 0) ^^^
        (if (a.val / 2) % 2 = 1 then (FF.Fq.mul ⟨2, by omega⟩ val).val else 0)) ^^^
      (if h4 : a.val / 4 > 0 then (FF.Fq.mul ⟨4, by have := a.isLt; omega⟩ val).val else 0) := by
  obtain ⟨_, _, _, hZero, hOne, hAdd, _, _⟩ := swarCompat_props hc
  have h4Lt : a.val / 4 > 0 → 4 < q := fun h4 => by have := a.isLt; omega
  let twoFin : Fin q := ⟨2, by omega⟩
  let f0 : Fin q := if a.val % 2 = 1 then FF.Fq.one else FF.Fq.zero
  let f1 : Fin q := if (a.val / 2) % 2 = 1 then twoFin else FF.Fq.zero
  let f2 : Fin q := if h4 : a.val / 4 > 0 then ⟨4, h4Lt h4⟩ else FF.Fq.zero
  have hf0v : f0.val = if a.val % 2 = 1 then 1 else 0 := by
    dsimp only [f0]
    by_cases h : a.val % 2 = 1
    · rw [if_pos h, if_pos h, hOne]
    · rw [if_neg h, if_neg h, hZero]
  have hf1v : f1.val = if (a.val / 2) % 2 = 1 then 2 else 0 := by
    dsimp only [f1]
    by_cases h : (a.val / 2) % 2 = 1
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, hZero]
  have hf2v : f2.val = if a.val / 4 > 0 then 4 else 0 := by
    by_cases h : a.val / 4 > 0
    · have hf2 : f2 = ⟨4, h4Lt h⟩ := dif_pos h
      rw [hf2, if_pos h]
    · have hf2 : f2 = FF.Fq.zero := dif_neg h
      rw [hf2, hZero, if_neg h]
  have haDecomp : a = FF.Fq.add f0 (FF.Fq.add f1 f2) := by
    apply Fin.ext
    rw [hAdd, hAdd, hf0v, hf1v, hf2v]
    exact (nat_xor_decomp3 a.val (Nat.lt_of_lt_of_le a.isLt hq8)).symm
  have hL : (FF.Fq.mul a val).val =
      (FF.Fq.add (FF.Fq.mul f0 val) (FF.Fq.add (FF.Fq.mul f1 val) (FF.Fq.mul f2 val))).val := by
    rw [← FF.Fq.right_distrib, ← FF.Fq.right_distrib, ← haDecomp]
  have hT0 : (FF.Fq.mul f0 val).val = if a.val % 2 = 1 then val.val else 0 := by
    dsimp only [f0]
    by_cases h : a.val % 2 = 1
    · rw [if_pos h, if_pos h, FF.Fq.one_mul]
    · rw [if_neg h, if_neg h, FF.Fq.zero_mul, hZero]
  have hT1 : (FF.Fq.mul f1 val).val = if (a.val / 2) % 2 = 1 then (FF.Fq.mul twoFin val).val else 0 := by
    dsimp only [f1]
    by_cases h : (a.val / 2) % 2 = 1
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, FF.Fq.zero_mul, hZero]
  have hT2 : (FF.Fq.mul f2 val).val =
      if h4 : a.val / 4 > 0 then (FF.Fq.mul ⟨4, h4Lt h4⟩ val).val else 0 := by
    by_cases h : a.val / 4 > 0
    · have hf2 : f2 = ⟨4, h4Lt h⟩ := dif_pos h
      have hR : (if h4 : a.val / 4 > 0 then (FF.Fq.mul ⟨4, h4Lt h4⟩ val).val else 0) =
          (FF.Fq.mul ⟨4, h4Lt h⟩ val).val := dif_pos h
      rw [hf2, hR]
    · have hf2 : f2 = FF.Fq.zero := dif_neg h
      have hR : (if h4 : a.val / 4 > 0 then (FF.Fq.mul ⟨4, h4Lt h4⟩ val).val else 0) = 0 := dif_neg h
      rw [hf2, FF.Fq.zero_mul, hZero, hR]
  rw [hL, hAdd, hAdd, hT0, hT1, hT2]
  dsimp only [twoFin]
  exact (Nat.xor_assoc _ _ _).symm

private theorem swarScale_laneAt_ge2 {q modMask e k : Nat} {FF : FqGraphFieldSpec 2 q}
    (hc : checkSwarCompat q modMask e FF = true)
    (a : Fin q) (haDiv2 : a.val / 2 > 0) (row : Nat) (rowFn : Fin k → Fin q)
    (hrow : ∀ j', (∀ hj : j' < k, laneAt row j' = (rowFn ⟨j', hj⟩).val) ∧ (j' ≥ k → laneAt row j' = 0)) :
    ∀ j, laneAt (swarScale (swarOnesMask k) (swarPayloadMask q k) modMask e a.val row) j =
      if hj : j < k then (FF.Fq.mul a (rowFn ⟨j, hj⟩)).val else 0 := by
  obtain ⟨hqDisj, he_q, hmod, _, _, _, hMul2, hMul4⟩ := swarCompat_props hc
  have hq48 : q = 4 ∨ q = 8 := by
    rcases hqDisj with h2 | h4 | h8
    · have := a.isLt; omega
    · exact Or.inl h4
    · exact Or.inr h8
  have hqGe4 : 4 ≤ q := by rcases hq48 with h4 | h8 <;> omega
  have hqLe8 : q ≤ 8 := by rcases hq48 with h4 | h8 <;> omega
  have hRowBnd : ∀ j', (j' < k → laneAt row j' < q) ∧ (j' ≥ k → laneAt row j' = 0) := fun j' =>
    ⟨fun hj => by rw [(hrow j').1 hj]; exact (rowFn ⟨j', hj⟩).isLt, (hrow j').2⟩
  let ones := swarOnesMask k
  let pmask := swarPayloadMask q k
  let row2 := mul2Swar ones pmask modMask e row
  let twoFin : Fin q := ⟨2, by omega⟩
  have hRow2Lane : ∀ j', laneAt row2 j' =
      if hj' : j' < k then (FF.Fq.mul twoFin (rowFn ⟨j', hj'⟩)).val else 0 := fun j' => by
    dsimp only [row2, ones, pmask]
    rw [laneAt_mul2Swar k q modMask e row hq48 he_q hmod hRowBnd j']
    by_cases hj' : j' < k
    · rw [if_pos hj', dif_pos hj', (hrow j').1 hj', hMul2 hqGe4 (rowFn ⟨j', hj'⟩)]
    · rw [if_neg hj', dif_neg hj']
  have hRow2Bnd : ∀ j', (j' < k → laneAt row2 j' < q) ∧ (j' ≥ k → laneAt row2 j' = 0) := fun j' =>
    ⟨fun hj' => by rw [hRow2Lane j', dif_pos hj']; exact Fin.isLt _,
     fun hj' => by rw [hRow2Lane j', dif_neg (by omega)]⟩
  dsimp only [swarScale]
  intro j
  rw [laneAt_xor, if_pos haDiv2, laneAt_xor]
  by_cases hj : j < k
  · rw [dif_pos hj]
    have h0L : laneAt (if a.val % 2 == 1 then row else 0) j =
        if a.val % 2 = 1 then (rowFn ⟨j, hj⟩).val else 0 := by
      by_cases hb : a.val % 2 = 1
      · rw [if_pos (beq_iff_eq.mpr hb), if_pos hb, (hrow j).1 hj]
      · have hbF : (a.val % 2 == 1) = false := by
          cases h' : (a.val % 2 == 1)
          · rfl
          · exact absurd (beq_iff_eq.mp h') hb
        rw [if_neg (by rw [hbF]; exact Bool.noConfusion), if_neg hb]; exact laneAt_zero j
    have h1L : laneAt (if (a.val / 2) % 2 == 1 then row2 else 0) j =
        if (a.val / 2) % 2 = 1 then (FF.Fq.mul twoFin (rowFn ⟨j, hj⟩)).val else 0 := by
      by_cases hb : (a.val / 2) % 2 = 1
      · rw [if_pos (beq_iff_eq.mpr hb), if_pos hb, hRow2Lane j, dif_pos hj]
      · have hbF : ((a.val / 2) % 2 == 1) = false := by
          cases h' : ((a.val / 2) % 2 == 1)
          · rfl
          · exact absurd (beq_iff_eq.mp h') hb
        rw [if_neg (by rw [hbF]; exact Bool.noConfusion), if_neg hb]; exact laneAt_zero j
    have h2L : laneAt (if a.val / 4 > 0 then mul2Swar ones pmask modMask e row2 else 0) j =
        if h4 : a.val / 4 > 0 then (FF.Fq.mul ⟨4, by have := a.isLt; omega⟩ (rowFn ⟨j, hj⟩)).val else 0 := by
      by_cases hb : a.val / 4 > 0
      · have hq8 : q = 8 := by
          rcases hq48 with h4 | h8
          · have := a.isLt; omega
          · exact h8
        dsimp only [ones, pmask]
        rw [if_pos hb, dif_pos hb, laneAt_mul2Swar k q modMask e row2 hq48 he_q hmod hRow2Bnd j, if_pos hj,
            hRow2Lane j, dif_pos hj, hMul2 hqGe4 _]
        have h4Eq : (⟨4, by have := a.isLt; omega⟩ : Fin q) = FF.Fq.mul twoFin twoFin :=
          Fin.ext (hMul4 hq8).symm
        rw [h4Eq, FF.Fq.mul_assoc]
      · rw [if_neg hb, dif_neg hb]; exact laneAt_zero j
    rw [h0L, h1L, h2L]
    dsimp only [twoFin]
    rw [← Nat.xor_assoc]
    exact (swarScale_decomp_mul hc hqGe4 hqLe8 a (rowFn ⟨j, hj⟩)).symm
  · rw [dif_neg hj]
    have h0L : laneAt (if a.val % 2 == 1 then row else 0) j = 0 := by
      by_cases hb : a.val % 2 = 1
      · rw [if_pos (beq_iff_eq.mpr hb)]; exact (hrow j).2 (by omega)
      · have hbF : (a.val % 2 == 1) = false := by
          cases h' : (a.val % 2 == 1)
          · rfl
          · exact absurd (beq_iff_eq.mp h') hb
        rw [if_neg (by rw [hbF]; exact Bool.noConfusion)]; exact laneAt_zero j
    have h1L : laneAt (if (a.val / 2) % 2 == 1 then row2 else 0) j = 0 := by
      by_cases hb : (a.val / 2) % 2 = 1
      · rw [if_pos (beq_iff_eq.mpr hb)]; exact (hRow2Bnd j).2 (by omega)
      · have hbF : ((a.val / 2) % 2 == 1) = false := by
          cases h' : ((a.val / 2) % 2 == 1)
          · rfl
          · exact absurd (beq_iff_eq.mp h') hb
        rw [if_neg (by rw [hbF]; exact Bool.noConfusion)]; exact laneAt_zero j
    have h2L : laneAt (if a.val / 4 > 0 then mul2Swar ones pmask modMask e row2 else 0) j = 0 := by
      by_cases hb : a.val / 4 > 0
      · dsimp only [ones, pmask]
        rw [if_pos hb, laneAt_mul2Swar k q modMask e row2 hq48 he_q hmod hRow2Bnd j, if_neg hj]
      · rw [if_neg hb]; exact laneAt_zero j
    rw [h0L, h1L, h2L, Nat.xor_zero, Nat.xor_zero]

private theorem swarScale_laneAt_lt2 {q modMask e k : Nat} {FF : FqGraphFieldSpec 2 q}
    (hc : checkSwarCompat q modMask e FF = true)
    (a : Fin q) (haDiv2 : ¬ (a.val / 2 > 0)) (row : Nat) (rowFn : Fin k → Fin q)
    (hrow : ∀ j', (∀ hj : j' < k, laneAt row j' = (rowFn ⟨j', hj⟩).val) ∧ (j' ≥ k → laneAt row j' = 0)) :
    ∀ j, laneAt (swarScale (swarOnesMask k) (swarPayloadMask q k) modMask e a.val row) j =
      if hj : j < k then (FF.Fq.mul a (rowFn ⟨j, hj⟩)).val else 0 := by
  obtain ⟨_, _, _, hZero, hOne, _, _, _⟩ := swarCompat_props hc
  dsimp only [swarScale]
  intro j
  rw [laneAt_xor, if_neg haDiv2, laneAt_zero j, Nat.xor_zero]
  by_cases hj : j < k
  · rw [dif_pos hj]
    have haLt2 : a.val < 2 := by omega
    cases ha0 : a.val with
    | zero =>
      have haEq : a = FF.Fq.zero := Fin.ext (ha0.trans hZero.symm)
      rw [haEq, FF.Fq.zero_mul, hZero, if_neg (by decide)]; exact laneAt_zero j
    | succ a' =>
      have ha'0 : a' = 0 := by omega
      subst ha'0
      have haEq : a = FF.Fq.one := Fin.ext (ha0.trans hOne.symm)
      rw [haEq, FF.Fq.one_mul, if_pos (by decide : ((0 + 1 : Nat) % 2 == 1) = true), (hrow j).1 hj]
  · rw [dif_neg hj]
    by_cases hb : a.val % 2 = 1
    · rw [if_pos (beq_iff_eq.mpr hb), (hrow j).2 (by omega)]
    · have hbF : (a.val % 2 == 1) = false := by
        cases h' : (a.val % 2 == 1)
        · rfl
        · exact absurd (beq_iff_eq.mp h') hb
      rw [if_neg (by rw [hbF]; exact Bool.noConfusion)]; exact laneAt_zero j

private theorem swarScale_laneAt {q modMask e k : Nat} {FF : FqGraphFieldSpec 2 q}
    (hc : checkSwarCompat q modMask e FF = true)
    (a : Fin q) (row : Nat) (rowFn : Fin k → Fin q)
    (hrow : ∀ j', (∀ hj : j' < k, laneAt row j' = (rowFn ⟨j', hj⟩).val) ∧ (j' ≥ k → laneAt row j' = 0)) :
    ∀ j, laneAt (swarScale (swarOnesMask k) (swarPayloadMask q k) modMask e a.val row) j =
      if hj : j < k then (FF.Fq.mul a (rowFn ⟨j, hj⟩)).val else 0 := by
  by_cases haDiv2 : a.val / 2 > 0
  · exact swarScale_laneAt_ge2 hc a haDiv2 row rowFn hrow
  · exact swarScale_laneAt_lt2 hc a haDiv2 row rowFn hrow

def packSwarRow (N gPack s : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => laneAt gPack ((a + N - s) % N) + 16 * packSwarRow N gPack s rest

private theorem laneAt_packSwarRow {N gPack s : Nat} (A : List Nat) (j : Nat) :
    laneAt (packSwarRow N gPack s A) j =
      if j < A.length then laneAt gPack ((A.getD j 0 + N - s) % N) else 0 := by
  induction A generalizing j with
  | nil => dsimp only [packSwarRow, List.length]; simp [laneAt]
  | cons a rest ih =>
    dsimp only [packSwarRow, List.length]
    rw [laneAt_pack_step _ _ (laneAt_lt_16 _ _) j]
    cases j with
    | zero =>
      rw [if_pos rfl, if_pos (Nat.zero_lt_succ _)]; rfl
    | succ j' =>
      rw [if_neg (Nat.succ_ne_zero j'), Nat.add_sub_cancel, ih j']
      by_cases hj : j' < rest.length
      · rw [if_pos hj, if_pos (Nat.succ_lt_succ hj)]; rfl
      · rw [if_neg hj, if_neg (by omega)]

def dotSwarRowAux (ones payloadMask modMask e q : Nat) : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | vRow, gRow :: gRest, acc =>
    let a := vRow % q
    let acc' := if a == 0 then acc else acc ^^^ swarScale ones payloadMask modMask e a gRow
    dotSwarRowAux ones payloadMask modMask e q (vRow / q) gRest acc'

private theorem dotSwarRowAux_laneAt {q modMask e k : Nat} {FF : FqGraphFieldSpec 2 q}
    (hc : checkSwarCompat q modMask e FF = true) :
    ∀ (gRows : List Nat) (off : Nat) (G : Nat → Fin k → Fin q),
      (∀ (m : Nat) (_ : m < gRows.length) (j : Nat),
        (∀ hj : j < k, laneAt (gRows.getD m 0) j = (G (off + m) ⟨j, hj⟩).val) ∧
        (j ≥ k → laneAt (gRows.getD m 0) j = 0)) →
      ∀ (vRow : Nat) (acc : Nat) (accFn : Fin k → Fin q),
      (∀ j, (∀ hj : j < k, laneAt acc j = (accFn ⟨j, hj⟩).val) ∧ (j ≥ k → laneAt acc j = 0)) →
      ∀ (j : Nat),
      laneAt (dotSwarRowAux (swarOnesMask k) (swarPayloadMask q k) modMask e q vRow gRows acc) j =
        if hj : j < k then
          (FF.Fq.add (accFn ⟨j, hj⟩)
            (FF.Fq.finSum gRows.length (fun m =>
              FF.Fq.mul ⟨(vRow / q ^ m.val) % q, Nat.mod_lt _ (by have := FF.hq2; omega)⟩
                        (G (off + m.val) ⟨j, hj⟩)))).val
        else 0
  | [], off, G, _, vRow, acc, accFn, hacc, j => by
    dsimp only [dotSwarRowAux, List.length, CommRingSpec.finSum]
    by_cases hj : j < k
    · rw [dif_pos hj, FF.Fq.add_zero]; exact (hacc j).1 hj
    · rw [dif_neg hj]; exact (hacc j).2 (by omega)
  | gRow :: gRest, off, G, hgRows, vRow, acc, accFn, hacc, j => by
    dsimp only [dotSwarRowAux, List.length]
    obtain ⟨_, _, _, hZero, _, hAdd, _, _⟩ := swarCompat_props hc
    have hqPos : q > 0 := by have := FF.hq2; omega
    let a : Fin q := ⟨vRow % q, Nat.mod_lt _ hqPos⟩
    let acc'Fn : Fin k → Fin q := fun jj => FF.Fq.add (accFn jj) (FF.Fq.mul a (G off jj))
    have hRow0 : ∀ j', (∀ hj' : j' < k, laneAt gRow j' = (G off ⟨j', hj'⟩).val) ∧
        (j' ≥ k → laneAt gRow j' = 0) := fun j' => by
      have h0 := hgRows 0 (Nat.zero_lt_succ _) j'
      have hG0 : (gRow :: gRest).getD 0 0 = gRow := rfl
      rw [hG0, Nat.add_zero] at h0
      exact h0
    have hacc' : ∀ j', (∀ hj' : j' < k,
        laneAt (if a.val == 0 then acc else acc ^^^ swarScale (swarOnesMask k) (swarPayloadMask q k) modMask e a.val gRow) j' =
          (acc'Fn ⟨j', hj'⟩).val) ∧
        (j' ≥ k →
        laneAt (if a.val == 0 then acc else acc ^^^ swarScale (swarOnesMask k) (swarPayloadMask q k) modMask e a.val gRow) j' = 0) := by
      intro j'
      by_cases ha0 : a.val = 0
      · have hb : (a.val == 0) = true := beq_iff_eq.mpr ha0
        rw [if_pos hb]
        have haZ : a = FF.Fq.zero := Fin.ext (ha0.trans hZero.symm)
        constructor
        · intro hj'
          dsimp only [acc'Fn]
          rw [haZ, FF.Fq.zero_mul, FF.Fq.add_zero]
          exact (hacc j').1 hj'
        · intro hj'; exact (hacc j').2 hj'
      · have hb : (a.val == 0) = false := by
          cases h : (a.val == 0)
          · rfl
          · exact absurd (beq_iff_eq.mp h) ha0
        rw [if_neg (by rw [hb]; exact Bool.noConfusion)]
        have hSc := swarScale_laneAt hc a gRow (G off) hRow0 j'
        rw [laneAt_xor]
        constructor
        · intro hj'
          dsimp only [acc'Fn]
          rw [(hacc j').1 hj', hSc, dif_pos hj', hAdd]
        · intro hj'
          rw [(hacc j').2 hj', hSc, dif_neg (by omega)]; rfl
    have hgRest : ∀ (m : Nat) (_ : m < gRest.length) (jj : Nat),
        (∀ hjj : jj < k, laneAt (gRest.getD m 0) jj = (G ((off + 1) + m) ⟨jj, hjj⟩).val) ∧
        (jj ≥ k → laneAt (gRest.getD m 0) jj = 0) := fun m hm jj => by
      have hm' : m + 1 < (gRow :: gRest).length := Nat.succ_lt_succ hm
      have h1 := hgRows (m + 1) hm' jj
      have hGS : (gRow :: gRest).getD (m + 1) 0 = gRest.getD m 0 := rfl
      have hOff : off + (m + 1) = (off + 1) + m := by omega
      rw [hGS, hOff] at h1
      exact h1
    have ih := dotSwarRowAux_laneAt hc gRest (off + 1) G hgRest (vRow / q)
      (if a.val == 0 then acc else acc ^^^ swarScale (swarOnesMask k) (swarPayloadMask q k) modMask e a.val gRow)
      acc'Fn hacc' j
    rw [ih]
    by_cases hj : j < k
    · rw [dif_pos hj, dif_pos hj]
      apply congrArg Fin.val
      dsimp only [acc'Fn]
      rw [FF.Fq.add_assoc, finSum_succ_head FF.Fq.toCommRingSpec]
      apply congrArg (FF.Fq.add (accFn ⟨j, hj⟩))
      have hTerm0 : FF.Fq.mul a (G off ⟨j, hj⟩) =
          FF.Fq.mul ⟨(vRow / q ^ 0) % q, Nat.mod_lt _ hqPos⟩ (G (off + 0) ⟨j, hj⟩) := by
        have hPow0 : q ^ 0 = 1 := rfl
        rw [hPow0, Nat.div_one, Nat.add_zero]
      have hTermS : FF.Fq.finSum gRest.length (fun m =>
            FF.Fq.mul ⟨((vRow / q) / q ^ m.val) % q, Nat.mod_lt _ hqPos⟩ (G ((off + 1) + m.val) ⟨j, hj⟩)) =
          FF.Fq.finSum gRest.length (fun m =>
            FF.Fq.mul ⟨(vRow / q ^ (Fin.succ m).val) % q, Nat.mod_lt _ hqPos⟩ (G (off + (Fin.succ m).val) ⟨j, hj⟩)) := by
        apply FF.Fq.finSum_ext; intro m
        have hOrd : (off + 1) + m.val = off + (m.val + 1) := by omega
        rw [hOrd, Nat.div_div_eq_div_mul, ← Nat.pow_succ']; rfl
      rw [hTerm0, hTermS]
    · rw [dif_neg hj, dif_neg hj]

private theorem laneAt_one_shiftLeft (i j : Nat) :
    laneAt ((1 : Nat) <<< (4 * i)) j = if j = i then 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [laneAt_testBit, one_shiftLeft_testBit]
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl, one_testBit]
    cases b with
    | zero => rw [Nat.add_zero]; exact decide_eq_true rfl
    | succ b' =>
      have : ¬ (4 * j + (b' + 1) = 4 * j) := by omega
      rw [decide_eq_false this, Bool.and_false, decide_eq_false (Nat.succ_ne_zero b')]
  · rw [if_neg hji, Nat.zero_testBit]
    by_cases hb : b < 4
    · have : ¬ (4 * j + b = 4 * i) := by omega
      simp [hb, this]
    · simp [hb]

def checkSwarRowsAux (ones payloadMask modMask e q i : Nat) (vRows gRows : List Nat) : Bool :=
  match vRows with
  | [] => true
  | vRow :: rest =>
    (dotSwarRowAux ones payloadMask modMask e q vRow gRows 0 == ((1 : Nat) <<< (4 * i))) &&
    checkSwarRowsAux ones payloadMask modMask e q (i + 1) rest gRows

private theorem checkSwarRowsAux_sound {q modMask e k : Nat} {FF : FqGraphFieldSpec 2 q}
    (hc : checkSwarCompat q modMask e FF = true)
    (gRows : List Nat) (hLen : gRows.length = k) (G : Nat → Fin k → Fin q)
    (hgRows : ∀ (m : Nat) (_ : m < gRows.length) (j : Nat),
      (∀ hj : j < k, laneAt (gRows.getD m 0) j = (G m ⟨j, hj⟩).val) ∧
      (j ≥ k → laneAt (gRows.getD m 0) j = 0)) :
    ∀ (off : Nat) (vRows : List Nat),
      checkSwarRowsAux (swarOnesMask k) (swarPayloadMask q k) modMask e q off vRows gRows = true →
      ∀ (m : Nat) (_ : m < vRows.length) (j : Fin k),
        FF.Fq.finSum k (fun l =>
          FF.Fq.mul ⟨(vRows.getD m 0 / q ^ l.val) % q, Nat.mod_lt _ (by have := FF.hq2; omega)⟩
                    (G l.val j)) =
          if off + m = j.val then FF.Fq.one else FF.Fq.zero
  | _, [], _, m, hm, _ => by dsimp only [List.length] at hm; omega
  | off, vRow :: rest, hchk, 0, _, j => by
    unfold checkSwarRowsAux at hchk
    have heq := beq_iff_eq.mp (boolAndL hchk)
    have hV0 : (vRow :: rest).getD 0 0 = vRow := rfl
    rw [hV0]
    have hg0 : ∀ (m : Nat) (hm : m < gRows.length) (jj : Nat),
        (∀ hjj : jj < k, laneAt (gRows.getD m 0) jj = (G (0 + m) ⟨jj, hjj⟩).val) ∧
        (jj ≥ k → laneAt (gRows.getD m 0) jj = 0) := fun m hm jj => by
      rw [Nat.zero_add]; exact hgRows m hm jj
    have hAcc0 : ∀ jj, (∀ _ : jj < k, laneAt 0 jj = (FF.Fq.zero).val) ∧ (jj ≥ k → laneAt 0 jj = 0) := by
      obtain ⟨_, _, _, hZ, _, _, _, _⟩ := swarCompat_props hc
      intro jj
      constructor
      · intro _; rw [hZ]; dsimp only [laneAt]; simp
      · intro _; dsimp only [laneAt]; simp
    have hDot := dotSwarRowAux_laneAt hc gRows 0 G hg0 vRow 0 (fun _ => FF.Fq.zero) hAcc0 j.val
    rw [heq, laneAt_one_shiftLeft, dif_pos j.isLt, FF.Fq.zero_add] at hDot
    obtain ⟨_, _, _, hZero, hOne, _, _, _⟩ := swarCompat_props hc
    apply Fin.ext
    have hCast : FF.Fq.finSum gRows.length (fun m =>
          FF.Fq.mul ⟨(vRow / q ^ m.val) % q, Nat.mod_lt _ (by have := FF.hq2; omega)⟩
                    (G (0 + m.val) ⟨j.val, j.isLt⟩)) =
        FF.Fq.finSum k (fun l =>
          FF.Fq.mul ⟨(vRow / q ^ l.val) % q, Nat.mod_lt _ (by have := FF.hq2; omega)⟩
                    (G l.val j)) := by
      subst hLen; apply FF.Fq.finSum_ext; intro l; rw [Nat.zero_add]
    rw [← hCast, ← hDot, Nat.add_zero]
    by_cases hji : off = j.val
    · rw [if_pos hji.symm, if_pos hji, hOne]
    · have hne : j.val ≠ off := fun h => hji h.symm
      rw [if_neg hne, if_neg hji, hZero]
  | off, vRow :: rest, hchk, m' + 1, hm, j => by
    unfold checkSwarRowsAux at hchk
    have hVS : (vRow :: rest).getD (m' + 1) 0 = rest.getD m' 0 := rfl
    rw [hVS]
    have ih := checkSwarRowsAux_sound hc gRows hLen G hgRows (off + 1) rest (boolAndR hchk) m'
      (by dsimp only [List.length] at hm; omega) j
    rw [Nat.add_assoc off 1 m', Nat.add_comm 1 m'] at ih
    exact ih

def checkCircOrbitSwar (N k q modMask e gPack : Nat) (orb : Nat × Nat × List Nat) : Bool :=
  let (ap, sp, vRows) := orb
  let A := unpackBase k N ap
  let S := unpackBase k N sp
  if allDistinctNat A && allListBool S (fun s => !memNatList s A) && (vRows.length == k) then
    let ones := swarOnesMask k
    let payload := swarPayloadMask q k
    let gRows := S.map (fun s => packSwarRow N gPack s A)
    checkSwarRowsAux ones payload modMask e q 0 vRows gRows
  else false

def checkCircHeaderSwar (N k q modMask e : Nat) (FF : FqGraphFieldSpec 2 q)
    (gList : List Nat) (gPack : Nat) : Bool :=
  checkCirculantSym N q gList && decide (k = N / 2) &&
  checkSwarCompat q modMask e FF &&
  allFinBool N (fun r => laneAt gPack r == gList.getD r 0)

def checkCircOrbitsChunkSwar (N k q modMask e gPack : Nat)
    (chunk : List (Nat × Nat × List Nat)) : Bool :=
  allListBool chunk (checkCircOrbitSwar N k q modMask e gPack)

private theorem getD_map_nat :
    ∀ (xs : List Nat) (f : Nat → Nat) (m : Nat), m < xs.length → (xs.map f).getD m 0 = f (xs.getD m 0)
  | [], _, _, hm => by dsimp only [List.length] at hm; omega
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, f, m' + 1, hm => getD_map_nat xs f m' (by dsimp only [List.length] at hm; omega)

private theorem getD_list_mem :
    ∀ (xs : List (List Nat)) (m : Nat), m < xs.length → xs.getD m [] ∈ xs
  | [], _, hm => by dsimp only [List.length] at hm; omega
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: xs, m' + 1, hm => List.Mem.tail _ (getD_list_mem xs m' (by dsimp only [List.length] at hm; omega))

private theorem checkCircOrbitSwar_sound {N k q modMask e gPack : Nat}
    {FF : FqGraphFieldSpec 2 q} {gList : List Nat}
    {hSym : checkCirculantSym N q gList = true}
    (hHdr : checkCircHeaderSwar N k q modMask e FF gList gPack = true)
    (orb : Nat × Nat × List Nat)
    (hOrb : checkCircOrbitSwar N k q modMask e gPack orb = true) :
    LeftInvWitness (circulantGraphData N FF gList hSym)
      (fun i => memNatList i.val (unpackBase k N orb.1)) k := by
  rcases orb with ⟨ap, sp, vRows⟩
  have hPackEq := allFinBool_sound (boolAndR hHdr)
  have hb2 := boolAndL hHdr
  have hcSwar : checkSwarCompat q modMask e FF = true := boolAndR hb2
  have hb1 := boolAndL hb2
  have hCircSym : checkCirculantSym N q gList = true := boolAndL hb1
  have hN1 : N ≥ 1 := by
    have t1 := boolAndL (boolAndL (boolAndL (boolAndL hCircSym)))
    exact of_decide_eq_true t1
  have hqPos : q > 0 := by have := FF.hq2; omega
  dsimp only [checkCircOrbitSwar] at hOrb
  let A := unpackBase k N ap
  let S := unpackBase k N sp
  have hCond : (allDistinctNat A && allListBool S (fun s => !memNatList s A) && (vRows.length == k)) = true := by
    by_cases h : (allDistinctNat A && allListBool S (fun s => !memNatList s A) && (vRows.length == k)) = true
    · exact h
    · rw [if_neg h] at hOrb; exact Bool.noConfusion hOrb
  rw [if_pos hCond] at hOrb
  have hVLen : vRows.length = k := beq_iff_eq.mp (boolAndR hCond)
  have hSA : allListBool S (fun s => !memNatList s A) = true := boolAndR (boolAndL hCond)
  have hADist : allDistinctNat A = true := boolAndL (boolAndL hCond)
  have hALen : A.length = k := unpackBase_length k N ap
  have hSLen : S.length = k := unpackBase_length k N sp
  have hALt : ∀ a ∈ A, a < N := unpackBase_lt k N ap hN1
  have hSLt : ∀ s ∈ S, s < N := unpackBase_lt k N sp hN1
  let fA : Fin k → Fin N := fun j => ⟨A.getD j.val 0, getD_lt_of_all_lt hALt (by rw [hALen]; exact j.isLt)⟩
  let fS : Fin k → Fin N := fun l => ⟨S.getD l.val 0, getD_lt_of_all_lt hSLt (by rw [hSLen]; exact l.isLt)⟩
  let V : Mat (Fin q) k k := fun i l =>
    ⟨(vRows.getD i.val 0 / q ^ l.val) % q, Nat.mod_lt _ hqPos⟩
  refine ⟨fA, fS, V, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [fA]
    exact (memNatList_true_iff _ A).mpr (getD_mem_of_lt A j.val (by rw [hALen]; exact j.isLt))
  · intro i j hij
    have hVal := congrArg Fin.val hij
    exact Fin.ext (getD_inj_of_allDistinct A i.val j.val (by rw [hALen]; exact i.isLt)
      (by rw [hALen]; exact j.isLt) hADist hVal)
  · intro i
    dsimp only [fS]
    have hMemS : S.getD i.val 0 ∈ S := getD_mem_of_lt S i.val (by rw [hSLen]; exact i.isLt)
    have hNot := allListBool_sound hSA _ hMemS
    cases hm : memNatList (S.getD i.val 0) A
    · rfl
    · rw [hm] at hNot; exact Bool.noConfusion hNot
  · let D := circulantGraphData N FF gList hSym
    let G : Nat → Fin k → Fin q := fun l j =>
      if hl : l < k then D.Gamma (fS ⟨l, hl⟩) (fA j) else FF.Fq.zero
    let gRows := S.map (fun s => packSwarRow N gPack s A)
    have hgRowsLen : gRows.length = k := by
      dsimp only [gRows]; rw [List.length_map, hSLen]
    have hgAllLt : ∀ a ∈ gList, a < q := fun a ha =>
      of_decide_eq_true (allListBool_sound (boolAndR (boolAndL hCircSym)) a ha)
    have hgListLen : gList.length = N := beq_iff_eq.mp (boolAndR (boolAndL (boolAndL hCircSym)))
    have hgRows : ∀ (m : Nat) (_ : m < gRows.length) (j : Nat),
        (∀ hj : j < k, laneAt (gRows.getD m 0) j = (G m ⟨j, hj⟩).val) ∧
        (j ≥ k → laneAt (gRows.getD m 0) j = 0) := fun m hm j => by
      have hmS : m < S.length := by rw [hSLen]; rw [hgRowsLen] at hm; exact hm
      have hGet := getD_map_nat S (fun s => packSwarRow N gPack s A) m hmS
      dsimp only at hGet
      change gRows.getD m 0 = packSwarRow N gPack (S.getD m 0) A at hGet
      rw [hGet, laneAt_packSwarRow, hALen]
      constructor
      · intro hj
        rw [if_pos hj]
        have hmK : m < k := by rw [← hSLen]; exact hmS
        have hDiffLt : (A.getD j 0 + N - S.getD m 0) % N < N := Nat.mod_lt _ hN1
        have hPack := beq_iff_eq.mp (hPackEq ((A.getD j 0 + N - S.getD m 0) % N) hDiffLt)
        rw [hPack]
        dsimp only [G, D, circulantGraphData, circulantGamma]
        rw [dif_pos hmK]
        have hgMem : gList.getD ((A.getD j 0 + N - S.getD m 0) % N) 0 ∈ gList :=
          getD_mem_of_lt gList _ (by rw [hgListLen]; exact hDiffLt)
        have hgLt : gList.getD ((A.getD j 0 + N - S.getD m 0) % N) 0 < q := hgAllLt _ hgMem
        exact (Nat.mod_eq_of_lt hgLt).symm
      · intro hj
        rw [if_neg (by omega)]
    have hRowsOk := checkSwarRowsAux_sound hcSwar gRows hgRowsLen G hgRows 0 vRows hOrb
    intro i j
    have hiV : i.val < vRows.length := by rw [hVLen]; exact i.isLt
    have hRow := hRowsOk i.val hiV j
    rw [Nat.zero_add] at hRow
    have hExt : FF.Fq.finSum k (fun l => FF.Fq.mul (V i l) (D.Gamma (fS l) (fA j))) =
        FF.Fq.finSum k (fun l =>
          FF.Fq.mul ⟨(vRows.getD i.val 0 / q ^ l.val) % q, Nat.mod_lt _ hqPos⟩ (G l.val j)) := by
      apply FF.Fq.finSum_ext; intro l
      dsimp only [V, G]
      rw [dif_pos l.isLt]
    rw [hExt, hRow]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [if_neg hne, if_neg hij]

theorem circulant_orbits_cover_ame {p q N k : Nat} {FF : FqGraphFieldSpec p q}
    {gList : List Nat} {hSym : checkCirculantSym N q gList = true}
    (hk : k = N / 2) (useNeg : Bool)
    (chunks : List (List (Nat × Nat × List Nat)))
    (hOrbits : ∀ ch ∈ chunks, ∀ orb ∈ ch,
      LeftInvWitness (circulantGraphData N FF gList hSym)
        (fun i => memNatList i.val (unpackBase k N orb.1)) k)
    (hTrie : BitTrie.sub (combTrieBal k (N - k))
      (mergeTries (N + 1) (collectRots N N
        (mergeTries (chunks.length + 1)
          (chunks.map (fun ch => trieOfOrbitChunk N k useNeg ch .empty))))) = true) :
    IsFqGraphAme FF (circulantGraphData N FF gList hSym) := by
  have hN1 : N ≥ 1 := by
    have t1 := boolAndL (boolAndL (boolAndL (boolAndL hSym)))
    exact of_decide_eq_true t1
  have hkLe : k ≤ N := by rw [hk]; exact Nat.div_le_self N 2
  let D := circulantGraphData N FF gList hSym
  have hCirc := circulantGraphData_isCirculant N FF gList hSym
  intro C UC mask hm xA x'A
  subst hk
  have hmCov : (combTrieBal (N / 2) (N - N / 2)).mem N (maskToNat N mask) = true :=
    combTrieBal_mem N (N / 2) hkLe mask hm
  have hmSub := BitTrie.sub_mem hTrie hmCov
  obtain ⟨tRot, htRotMem, hmRot⟩ := mergeTries_mem (N + 1) _ hmSub
  have hmLtPow : maskToNat N mask < 2 ^ N := maskToNat_lt_two_pow N mask
  obtain ⟨sh, _, hmT0⟩ := collectRots_mem N hN1 N _ tRot (maskToNat N mask) hmLtPow htRotMem hmRot
  rw [iterate_unrotNat_maskToNat N hN1 sh mask] at hmT0
  let rotMask := iterateN (shift1Mask N) sh mask
  have hmRotPow : maskToNat N rotMask < 2 ^ N := maskToNat_lt_two_pow N rotMask
  obtain ⟨tCh, htChMem, hmCh⟩ := mergeTries_mem (chunks.length + 1) _ hmT0
  obtain ⟨ch, hchIn, htChEq⟩ := List.mem_map.mp htChMem
  rw [← htChEq] at hmCh
  have hOrbDisj := trieOfOrbitChunk_mem N (N / 2) hN1 useNeg ch .empty (maskToNat N rotMask) hmRotPow hmCh
  · rcases hOrbDisj with hEmp | ⟨orb, hOrbIn, hMaskEq⟩
    · rw [empty_mem_false] at hEmp
      exact Bool.noConfusion hEmp
    · have hWitBase := hOrbits ch hchIn orb hOrbIn
      let A := unpackBase (N / 2) N orb.1
      have hALt : ∀ a ∈ A, a < N := unpackBase_lt (N / 2) N orb.1 hN1
      have hWitRot : LeftInvWitness D rotMask (N / 2) := by
        rcases hMaskEq with heqA | ⟨_, heqNeg⟩
        · rw [maskOrBits_eq_maskToNat N A hALt] at heqA
          have hRotEq : rotMask = fun i => memNatList i.val A := maskToNat_inj N _ _ heqA
          rw [hRotEq]; exact hWitBase
        · have hNegLt : ∀ a ∈ maskNegList N A, a < N := maskNegList_lt N hN1 A
          rw [maskOrBits_eq_maskToNat N (maskNegList N A) hNegLt] at heqNeg
          have hRotEq : rotMask = fun i => memNatList i.val (maskNegList N A) := maskToNat_inj N _ _ heqNeg
          have hNegFn : (fun i : Fin N => memNatList i.val (maskNegList N A)) =
              negMask N (fun i => memNatList i.val A) := by
            funext i
            rw [memNatList_maskNegList N hN1 A hALt i.val i.isLt]
            rfl
          rw [hRotEq, hNegFn]
          exact leftInvWitness_negMask hCirc hN1 _ hWitBase
      have hWitMask : LeftInvWitness D mask (N / 2) :=
        leftInvWitness_iterate_shift1 hCirc hN1 sh mask hWitRot
      obtain ⟨fA, fS, V, hfA, hfAinj, hfS, hVinv⟩ := hWitMask
      exact fqGraph_cut_ame_of_left_inv D mask hm fA hfA hfAinj fS hfS V hVinv UC xA x'A

theorem checkCircFqGraphSwar_of_chunks {N k q modMask e : Nat}
    {FF : FqGraphFieldSpec 2 q} {gList : List Nat} {gPack : Nat}
    {hSym : checkCirculantSym N q gList = true}
    (hHdr : checkCircHeaderSwar N k q modMask e FF gList gPack = true)
    (useNeg : Bool) (chunks : List (List (Nat × Nat × List Nat)))
    (hChunks : ∀ ch ∈ chunks, checkCircOrbitsChunkSwar N k q modMask e gPack ch = true)
    (hTrie : BitTrie.sub (combTrieBal k (N - k))
      (mergeTries (N + 1) (collectRots N N
        (mergeTries (chunks.length + 1)
          (chunks.map (fun ch => trieOfOrbitChunk N k useNeg ch .empty))))) = true) :
    IsFqGraphAme FF (circulantGraphData N FF gList hSym) :=
  have hk : k = N / 2 := of_decide_eq_true (boolAndR (boolAndL (boolAndL hHdr)))
  circulant_orbits_cover_ame hk useNeg chunks
    (fun ch hch orb horb =>
      checkCircOrbitSwar_sound hHdr orb (allListBool_sound (hChunks ch hch) orb horb))
    hTrie

/-! ## 5. General Scalar `𝔽_q` Verifiers (Arbitrary Characteristic `p ≥ 2`, `q = p^e`, Circulant & Non-Circulant) -/

def checkGenFieldCompat {p : Nat} (q : Nat) (addTab mulTab : Nat → Nat → Nat)
    (FF : FqGraphFieldSpec p q) : Bool :=
  (FF.Fq.zero.val == 0) && (FF.Fq.one.val == 1) &&
  allFinBool q (fun x => allFinBool q (fun y =>
    if hx : x < q then if hy : y < q then
      decide (addTab x y = (FF.Fq.add ⟨x, hx⟩ ⟨y, hy⟩).val) &&
      decide (mulTab x y = (FF.Fq.mul ⟨x, hx⟩ ⟨y, hy⟩).val)
    else true else true))

private theorem genFieldCompat_props {p q : Nat} {addTab mulTab : Nat → Nat → Nat}
    {FF : FqGraphFieldSpec p q} (hc : checkGenFieldCompat q addTab mulTab FF = true) :
    (FF.Fq.zero.val = 0) ∧ (FF.Fq.one.val = 1) ∧
    (∀ x y : Fin q, addTab x.val y.val = (FF.Fq.add x y).val) ∧
    (∀ x y : Fin q, mulTab x.val y.val = (FF.Fq.mul x y).val) := by
  dsimp only [checkGenFieldCompat] at hc
  have hAll := allFinBool_sound (boolAndR hc)
  have hOne := beq_iff_eq.mp (boolAndR (boolAndL hc))
  have hZero := beq_iff_eq.mp (boolAndL (boolAndL hc))
  refine ⟨hZero, hOne, ?_, ?_⟩
  · intro x y
    have hxy := allFinBool_sound (hAll x.val x.isLt) y.val y.isLt
    rw [dif_pos x.isLt, dif_pos y.isLt] at hxy
    exact of_decide_eq_true (boolAndL hxy)
  · intro x y
    have hxy := allFinBool_sound (hAll x.val x.isLt) y.val y.isLt
    rw [dif_pos x.isLt, dif_pos y.isLt] at hxy
    exact of_decide_eq_true (boolAndR hxy)

def evalGenEntry (addTab mulTab : Nat → Nat → Nat) (q : Nat) (getEntry : Nat → Nat → Nat)
    (a : Nat) : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | vRow, s :: sRest, acc =>
    let c := vRow % q
    let acc' := if c == 0 then acc else addTab acc (mulTab c (getEntry s a))
    evalGenEntry addTab mulTab q getEntry a (vRow / q) sRest acc'

private theorem evalGenEntry_spec {p q : Nat} {addTab mulTab : Nat → Nat → Nat}
    {FF : FqGraphFieldSpec p q} (hc : checkGenFieldCompat q addTab mulTab FF = true)
    (getEntry : Nat → Nat → Nat) (a : Nat) (gFn : Nat → Fin q) :
    ∀ (S : List Nat) (_ : ∀ s ∈ S, getEntry s a = (gFn s).val)
      (vRow : Nat) (acc : Fin q),
      evalGenEntry addTab mulTab q getEntry a vRow S acc.val =
        (FF.Fq.add acc (FF.Fq.finSum S.length (fun m =>
          FF.Fq.mul ⟨(vRow / q ^ m.val) % q, Nat.mod_lt _ (by have := FF.hq2; omega)⟩
                    (gFn (S.getD m.val 0))))).val
  | [], _, _, acc => by
    dsimp only [evalGenEntry, List.length, CommRingSpec.finSum]
    rw [FF.Fq.add_zero]
  | s :: sRest, hg, vRow, acc => by
    obtain ⟨hZero, _, hAdd, hMul⟩ := genFieldCompat_props hc
    have hqPos : q > 0 := by have := FF.hq2; omega
    dsimp only [evalGenEntry, List.length]
    let c : Fin q := ⟨vRow % q, Nat.mod_lt _ hqPos⟩
    let acc' : Fin q := FF.Fq.add acc (FF.Fq.mul c (gFn s))
    have hAccVal : (if c.val == 0 then acc.val else addTab acc.val (mulTab c.val (getEntry s a))) = acc'.val := by
      by_cases hc0 : c.val = 0
      · have hb : (c.val == 0) = true := beq_iff_eq.mpr hc0
        rw [if_pos hb]
        have hcZ : c = FF.Fq.zero := Fin.ext (hc0.trans hZero.symm)
        dsimp only [acc']
        rw [hcZ, FF.Fq.zero_mul, FF.Fq.add_zero]
      · have hb : (c.val == 0) = false := by
          cases h : (c.val == 0)
          · rfl
          · exact absurd (beq_iff_eq.mp h) hc0
        rw [if_neg (by rw [hb]; exact Bool.noConfusion)]
        rw [hg s (List.Mem.head _), hMul c (gFn s), hAdd acc (FF.Fq.mul c (gFn s))]
    rw [hAccVal]
    have hgRest : ∀ s' ∈ sRest, getEntry s' a = (gFn s').val := fun s' hs => hg s' (List.Mem.tail _ hs)
    rw [evalGenEntry_spec hc getEntry a gFn sRest hgRest (vRow / q) acc']
    apply congrArg Fin.val
    dsimp only [acc']
    rw [FF.Fq.add_assoc, finSum_succ_head FF.Fq.toCommRingSpec]
    apply congrArg (FF.Fq.add acc)
    have hTerm0 : FF.Fq.mul c (gFn s) =
        FF.Fq.mul ⟨(vRow / q ^ 0) % q, Nat.mod_lt _ hqPos⟩ (gFn ((s :: sRest).getD 0 0)) := by
      have hPow0 : q ^ 0 = 1 := rfl
      rw [hPow0, Nat.div_one]; rfl
    have hTermS : FF.Fq.finSum sRest.length (fun m =>
          FF.Fq.mul ⟨((vRow / q) / q ^ m.val) % q, Nat.mod_lt _ hqPos⟩ (gFn (sRest.getD m.val 0))) =
        FF.Fq.finSum sRest.length (fun m =>
          FF.Fq.mul ⟨(vRow / q ^ (Fin.succ m).val) % q, Nat.mod_lt _ hqPos⟩ (gFn ((s :: sRest).getD (Fin.succ m).val 0))) := by
      apply FF.Fq.finSum_ext; intro m
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']; rfl
    rw [hTerm0, hTermS]

def checkGenRowAux (addTab mulTab : Nat → Nat → Nat) (q i : Nat) (getEntry : Nat → Nat → Nat)
    (vRow : Nat) (S : List Nat) (j : Nat) : List Nat → Bool
  | [] => true
  | a :: aRest =>
    (evalGenEntry addTab mulTab q getEntry a vRow S 0 == if i == j then 1 else 0) &&
    checkGenRowAux addTab mulTab q i getEntry vRow S (j + 1) aRest

private theorem checkGenRowAux_ok {p q : Nat} {addTab mulTab : Nat → Nat → Nat}
    {FF : FqGraphFieldSpec p q} (hc : checkGenFieldCompat q addTab mulTab FF = true)
    (getEntry : Nat → Nat → Nat) (G : Nat → Nat → Fin q) (S : List Nat)
    (i : Nat) (vRow : Nat) :
    ∀ (off : Nat) (As : List Nat),
      (∀ s ∈ S, ∀ a ∈ As, getEntry s a = (G s a).val) →
      checkGenRowAux addTab mulTab q i getEntry vRow S off As = true →
      ∀ (j : Nat) (_ : j < As.length),
        FF.Fq.finSum S.length (fun m =>
          FF.Fq.mul ⟨(vRow / q ^ m.val) % q, Nat.mod_lt _ (by have := FF.hq2; omega)⟩
                    (G (S.getD m.val 0) (As.getD j 0))) =
          if i = off + j then FF.Fq.one else FF.Fq.zero
  | _, [], _, _, _, hj => by dsimp only [List.length] at hj; omega
  | off, a :: aRest, hg, hchk, 0, _ => by
    obtain ⟨hZero, hOne, _, _⟩ := genFieldCompat_props hc
    dsimp only [checkGenRowAux] at hchk
    have heq := beq_iff_eq.mp (boolAndL hchk)
    have hA0 : (a :: aRest).getD 0 0 = a := rfl
    rw [hA0]
    have hga : ∀ s ∈ S, getEntry s a = (G s a).val := fun s hs => hg s hs a (List.Mem.head _)
    have hSpec := evalGenEntry_spec hc getEntry a (fun s => G s a) S hga vRow FF.Fq.zero
    rw [hZero, FF.Fq.zero_add] at hSpec
    rw [hSpec] at heq
    apply Fin.ext
    rw [Nat.add_zero]
    by_cases hio : i = off
    · have hb : (i == off) = true := beq_iff_eq.mpr hio
      rw [if_pos hio]
      rw [if_pos hb] at heq
      exact heq.trans hOne.symm
    · have hb : (i == off) = false := by
        cases h : (i == off)
        · rfl
        · exact absurd (beq_iff_eq.mp h) hio
      rw [if_neg hio]
      rw [if_neg (by rw [hb]; exact Bool.noConfusion)] at heq
      exact heq.trans hZero.symm
  | off, a :: aRest, hg, hchk, j' + 1, hj => by
    dsimp only [checkGenRowAux] at hchk
    have hAS : (a :: aRest).getD (j' + 1) 0 = aRest.getD j' 0 := rfl
    rw [hAS]
    have hgRest : ∀ s ∈ S, ∀ a' ∈ aRest, getEntry s a' = (G s a').val :=
      fun s hs a' ha => hg s hs a' (List.Mem.tail _ ha)
    have ih := checkGenRowAux_ok hc getEntry G S i vRow (off + 1) aRest hgRest (boolAndR hchk)
      j' (by dsimp only [List.length] at hj; omega)
    rw [Nat.add_assoc off 1 j', Nat.add_comm 1 j'] at ih
    exact ih

def checkGenRowsAux (addTab mulTab : Nat → Nat → Nat) (q i : Nat) (getEntry : Nat → Nat → Nat)
    (S A : List Nat) : List Nat → Bool
  | [] => true
  | vRow :: rest =>
    checkGenRowAux addTab mulTab q i getEntry vRow S 0 A &&
    checkGenRowsAux addTab mulTab q (i + 1) getEntry S A rest

private theorem checkGenRowsAux_ok {p q : Nat} {addTab mulTab : Nat → Nat → Nat}
    {FF : FqGraphFieldSpec p q} (hc : checkGenFieldCompat q addTab mulTab FF = true)
    (getEntry : Nat → Nat → Nat) (G : Nat → Nat → Fin q) (S A : List Nat)
    (hSA : ∀ s ∈ S, ∀ a ∈ A, getEntry s a = (G s a).val) :
    ∀ (off : Nat) (vRows : List Nat),
      checkGenRowsAux addTab mulTab q off getEntry S A vRows = true →
      ∀ (i : Nat) (_ : i < vRows.length) (j : Nat) (_ : j < A.length),
        FF.Fq.finSum S.length (fun m =>
          FF.Fq.mul ⟨(vRows.getD i 0 / q ^ m.val) % q, Nat.mod_lt _ (by have := FF.hq2; omega)⟩
                    (G (S.getD m.val 0) (A.getD j 0))) =
          if off + i = j then FF.Fq.one else FF.Fq.zero
  | _, [], _, _, hi, _, _ => by dsimp only [List.length] at hi; omega
  | off, vRow :: rest, hchk, 0, _, j, hj => by
    dsimp only [checkGenRowsAux] at hchk
    have hV0 : (vRow :: rest).getD 0 0 = vRow := rfl
    rw [hV0]
    have hr := checkGenRowAux_ok hc getEntry G S off vRow 0 A hSA (boolAndL hchk) j hj
    rw [Nat.zero_add] at hr
    rw [Nat.add_zero]
    exact hr
  | off, vRow :: rest, hchk, i' + 1, hi, j, hj => by
    dsimp only [checkGenRowsAux] at hchk
    have hVS : (vRow :: rest).getD (i' + 1) 0 = rest.getD i' 0 := rfl
    rw [hVS]
    have ih := checkGenRowsAux_ok hc getEntry G S A hSA (off + 1) rest (boolAndR hchk) i'
      (by dsimp only [List.length] at hi; omega) j hj
    rw [Nat.add_assoc off 1 i', Nat.add_comm 1 i'] at ih
    exact ih

def checkGenericOrbitGen (N k q : Nat) (addTab mulTab : Nat → Nat → Nat)
    (getEntry : Nat → Nat → Nat) (orb : Nat × Nat × List Nat) : Bool :=
  let (ap, sp, vRows) := orb
  let A := unpackBase k N ap
  let S := unpackBase k N sp
  if allDistinctNat A && allListBool S (fun s => !memNatList s A) && (vRows.length == k) then
    checkGenRowsAux addTab mulTab q 0 getEntry S A vRows
  else false

private theorem finSumCast {F : Type} (R : CommRingSpec F) :
    ∀ {m n : Nat} (h : m = n) (f : Fin n → F),
      R.finSum m (fun i => f ⟨i.val, h ▸ i.isLt⟩) = R.finSum n f
  | _, _, rfl, _ => rfl

private theorem checkGenericOrbitGen_sound {p q N k : Nat}
    {addTab mulTab : Nat → Nat → Nat} {FF : FqGraphFieldSpec p q}
    (hN1 : N ≥ 1) (hc : checkGenFieldCompat q addTab mulTab FF = true)
    (D : FqGraphData N FF) (getEntry : Nat → Nat → Nat)
    (hGet : ∀ (s : Nat) (hs : s < N) (a : Nat) (ha : a < N), getEntry s a = (D.Gamma ⟨s, hs⟩ ⟨a, ha⟩).val)
    (orb : Nat × Nat × List Nat)
    (hOrb : checkGenericOrbitGen N k q addTab mulTab getEntry orb = true) :
    LeftInvWitness D (fun i => memNatList i.val (unpackBase k N orb.1)) k := by
  rcases orb with ⟨ap, sp, vRows⟩
  have hqPos : q > 0 := by have := FF.hq2; omega
  dsimp only [checkGenericOrbitGen] at hOrb
  let A := unpackBase k N ap
  let S := unpackBase k N sp
  have hCond : (allDistinctNat A && allListBool S (fun s => !memNatList s A) && (vRows.length == k)) = true := by
    by_cases h : (allDistinctNat A && allListBool S (fun s => !memNatList s A) && (vRows.length == k)) = true
    · exact h
    · rw [if_neg h] at hOrb; exact Bool.noConfusion hOrb
  rw [if_pos hCond] at hOrb
  have hVLen : vRows.length = k := beq_iff_eq.mp (boolAndR hCond)
  have hSA : allListBool S (fun s => !memNatList s A) = true := boolAndR (boolAndL hCond)
  have hADist : allDistinctNat A = true := boolAndL (boolAndL hCond)
  have hALen : A.length = k := unpackBase_length k N ap
  have hSLen : S.length = k := unpackBase_length k N sp
  have hALt : ∀ a ∈ A, a < N := unpackBase_lt k N ap hN1
  have hSLt : ∀ s ∈ S, s < N := unpackBase_lt k N sp hN1
  let fA : Fin k → Fin N := fun j => ⟨A.getD j.val 0, getD_lt_of_all_lt hALt (by rw [hALen]; exact j.isLt)⟩
  let fS : Fin k → Fin N := fun l => ⟨S.getD l.val 0, getD_lt_of_all_lt hSLt (by rw [hSLen]; exact l.isLt)⟩
  let V : Mat (Fin q) k k := fun i l =>
    ⟨(vRows.getD i.val 0 / q ^ l.val) % q, Nat.mod_lt _ hqPos⟩
  refine ⟨fA, fS, V, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [fA]
    exact (memNatList_true_iff _ A).mpr (getD_mem_of_lt A j.val (by rw [hALen]; exact j.isLt))
  · intro i j hij
    have hVal := congrArg Fin.val hij
    exact Fin.ext (getD_inj_of_allDistinct A i.val j.val (by rw [hALen]; exact i.isLt)
      (by rw [hALen]; exact j.isLt) hADist hVal)
  · intro i
    dsimp only [fS]
    have hMemS : S.getD i.val 0 ∈ S := getD_mem_of_lt S i.val (by rw [hSLen]; exact i.isLt)
    have hNot := allListBool_sound hSA _ hMemS
    cases hm : memNatList (S.getD i.val 0) A
    · rfl
    · rw [hm] at hNot; exact Bool.noConfusion hNot
  · let G : Nat → Nat → Fin q := fun s a =>
      if hs : s < N then if ha : a < N then D.Gamma ⟨s, hs⟩ ⟨a, ha⟩ else FF.Fq.zero else FF.Fq.zero
    have hSA_ok : ∀ s ∈ S, ∀ a ∈ A, getEntry s a = (G s a).val := fun s hs a ha => by
      have hsN := hSLt s hs
      have haN := hALt a ha
      dsimp only [G]
      rw [dif_pos hsN, dif_pos haN]
      exact hGet s hsN a haN
    have hRowsOk := checkGenRowsAux_ok hc getEntry G S A hSA_ok 0 vRows hOrb
    intro i j
    have hiV : i.val < vRows.length := by rw [hVLen]; exact i.isLt
    have hjA : j.val < A.length := by rw [hALen]; exact j.isLt
    have hRow := hRowsOk i.val hiV j.val hjA
    rw [Nat.zero_add] at hRow
    have hCast : FF.Fq.finSum k (fun l => FF.Fq.mul (V i l) (D.Gamma (fS l) (fA j))) =
        FF.Fq.finSum k (fun m =>
          FF.Fq.mul ⟨(vRows.getD i.val 0 / q ^ m.val) % q, Nat.mod_lt _ hqPos⟩
                    (G (S.getD m.val 0) (A.getD j.val 0))) := by
      apply FF.Fq.finSum_ext; intro l
      have hsN := hSLt _ (getD_mem_of_lt S l.val (by rw [hSLen]; exact l.isLt))
      have haN := hALt _ (getD_mem_of_lt A j.val hjA)
      dsimp only [G, V, fS, fA]
      rw [dif_pos hsN, dif_pos haN]
    have hFinS : FF.Fq.finSum S.length (fun m =>
          FF.Fq.mul ⟨(vRows.getD i.val 0 / q ^ m.val) % q, Nat.mod_lt _ hqPos⟩
                    (G (S.getD m.val 0) (A.getD j.val 0))) =
        FF.Fq.finSum k (fun m =>
          FF.Fq.mul ⟨(vRows.getD i.val 0 / q ^ m.val) % q, Nat.mod_lt _ hqPos⟩
                    (G (S.getD m.val 0) (A.getD j.val 0))) :=
      finSumCast FF.Fq.toCommRingSpec hSLen
        (fun m => FF.Fq.mul ⟨(vRows.getD i.val 0 / q ^ m.val) % q, Nat.mod_lt _ hqPos⟩
          (G (S.getD m.val 0) (A.getD j.val 0)))
    rw [hCast, ← hFinS, hRow]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [if_neg hne, if_neg hij]

def checkCircHeaderGen {p : Nat} (N k q : Nat) (addTab mulTab : Nat → Nat → Nat)
    (FF : FqGraphFieldSpec p q) (gList : List Nat) : Bool :=
  checkCirculantSym N q gList && decide (k = N / 2) && checkGenFieldCompat q addTab mulTab FF

def checkCircOrbitsChunkGen (N k q : Nat) (addTab mulTab : Nat → Nat → Nat)
    (gList : List Nat) (chunk : List (Nat × Nat × List Nat)) : Bool :=
  allListBool chunk (checkGenericOrbitGen N k q addTab mulTab (fun s a => gList.getD ((a + N - s) % N) 0))

theorem checkCircFqGraphGen_of_chunks {p q N k : Nat} {addTab mulTab : Nat → Nat → Nat}
    {FF : FqGraphFieldSpec p q} {gList : List Nat}
    {hSym : checkCirculantSym N q gList = true}
    (hHdr : checkCircHeaderGen N k q addTab mulTab FF gList = true)
    (useNeg : Bool) (chunks : List (List (Nat × Nat × List Nat)))
    (hChunks : ∀ ch ∈ chunks, checkCircOrbitsChunkGen N k q addTab mulTab gList ch = true)
    (hTrie : BitTrie.sub (combTrieBal k (N - k))
      (mergeTries (N + 1) (collectRots N N
        (mergeTries (chunks.length + 1)
          (chunks.map (fun ch => trieOfOrbitChunk N k useNeg ch .empty))))) = true) :
    IsFqGraphAme FF (circulantGraphData N FF gList hSym) := by
  have hN1 : N ≥ 1 := of_decide_eq_true (boolAndL (boolAndL (boolAndL (boolAndL hSym))))
  have hc : checkGenFieldCompat q addTab mulTab FF = true := boolAndR hHdr
  have hk : k = N / 2 := of_decide_eq_true (boolAndR (boolAndL hHdr))
  have hgAllLt : ∀ a ∈ gList, a < q := fun a ha =>
    of_decide_eq_true (allListBool_sound (boolAndR (boolAndL hSym)) a ha)
  have hgListLen : gList.length = N := beq_iff_eq.mp (boolAndR (boolAndL (boolAndL hSym)))
  have hGet : ∀ s (hs : s < N) a (ha : a < N),
      gList.getD ((a + N - s) % N) 0 = ((circulantGraphData N FF gList hSym).Gamma ⟨s, hs⟩ ⟨a, ha⟩).val := by
    intro s hs a ha
    dsimp only [circulantGraphData, circulantGamma]
    have hDiffLt : (a + N - s) % N < N := Nat.mod_lt _ hN1
    have hgLt := hgAllLt _ (getD_mem_of_lt gList _ (by rw [hgListLen]; exact hDiffLt))
    exact (Nat.mod_eq_of_lt hgLt).symm
  exact circulant_orbits_cover_ame hk useNeg chunks
    (fun ch hch orb horb =>
      checkGenericOrbitGen_sound hN1 hc (circulantGraphData N FF gList hSym)
        (fun s a => gList.getD ((a + N - s) % N) 0) hGet orb
        (allListBool_sound (hChunks ch hch) orb horb))
    hTrie

def checkGeneralHeader {p : Nat} (N k q : Nat) (addTab mulTab : Nat → Nat → Nat)
    (FF : FqGraphFieldSpec p q) (gammaRows : List (List Nat)) : Bool :=
  checkGeneralGammaSym N q gammaRows && decide (k = N / 2) && checkGenFieldCompat q addTab mulTab FF

def checkGeneralOrbitsChunk (N k q : Nat) (addTab mulTab : Nat → Nat → Nat)
    (gammaRows : List (List Nat)) (chunk : List (Nat × Nat × List Nat)) : Bool :=
  allListBool chunk (checkGenericOrbitGen N k q addTab mulTab
    (fun s a => (gammaRows.getD s []).getD a 0))

theorem checkGeneralFqGraph_of_chunks {p q N k : Nat} {addTab mulTab : Nat → Nat → Nat}
    {FF : FqGraphFieldSpec p q} {gammaRows : List (List Nat)}
    {hSym : checkGeneralGammaSym N q gammaRows = true}
    (hHdr : checkGeneralHeader N k q addTab mulTab FF gammaRows = true)
    (chunks : List (List (Nat × Nat × List Nat)))
    (hChunks : ∀ ch ∈ chunks, checkGeneralOrbitsChunk N k q addTab mulTab gammaRows ch = true)
    (hTrie : BitTrie.sub (combTrieBal k (N - k))
      (mergeTries (chunks.length + 1)
        (chunks.map (fun ch => trieOfOrbitChunk N k false ch .empty))) = true) :
    IsFqGraphAme FF (generalGraphData N FF gammaRows hSym) := by
  have hb3 := boolAndL hSym
  have hRowsOk := allListBool_sound (boolAndR hb3)
  have hGammaLen : gammaRows.length = N := beq_iff_eq.mp (boolAndR (boolAndL hb3))
  have hN1 : N ≥ 1 := of_decide_eq_true (boolAndL (boolAndL (boolAndL hb3)))
  have hc : checkGenFieldCompat q addTab mulTab FF = true := boolAndR hHdr
  have hk : k = N / 2 := of_decide_eq_true (boolAndR (boolAndL hHdr))
  have hkLe : k ≤ N := by rw [hk]; exact Nat.div_le_self N 2
  have hGet : ∀ s (hs : s < N) a (ha : a < N),
      (gammaRows.getD s []).getD a 0 = ((generalGraphData N FF gammaRows hSym).Gamma ⟨s, hs⟩ ⟨a, ha⟩).val := by
    intro s hs a ha
    dsimp only [generalGraphData, generalGamma]
    have hRowMem : gammaRows.getD s [] ∈ gammaRows :=
      getD_list_mem gammaRows s (by rw [hGammaLen]; exact hs)
    have hRowCond := hRowsOk _ hRowMem
    have hRowLen : (gammaRows.getD s []).length = N := beq_iff_eq.mp (boolAndL hRowCond)
    have hElemLt : (gammaRows.getD s []).getD a 0 < q :=
      of_decide_eq_true (allListBool_sound (boolAndR hRowCond) _
        (getD_mem_of_lt _ a (by rw [hRowLen]; exact ha)))
    exact (Nat.mod_eq_of_lt hElemLt).symm
  let D := generalGraphData N FF gammaRows hSym
  intro C UC mask hm xA x'A
  subst hk
  have hmCov : (combTrieBal (N / 2) (N - N / 2)).mem N (maskToNat N mask) = true :=
    combTrieBal_mem N (N / 2) hkLe mask hm
  have hmSub := BitTrie.sub_mem hTrie hmCov
  have hmPow : maskToNat N mask < 2 ^ N := maskToNat_lt_two_pow N mask
  obtain ⟨tCh, htChMem, hmCh⟩ := mergeTries_mem (chunks.length + 1) _ hmSub
  obtain ⟨ch, hchIn, htChEq⟩ := List.mem_map.mp htChMem
  rw [← htChEq] at hmCh
  have hOrbDisj := trieOfOrbitChunk_mem N (N / 2) hN1 false ch .empty (maskToNat N mask) hmPow hmCh
  rcases hOrbDisj with hEmp | ⟨orb, hOrbIn, hMaskEq⟩
  · rw [empty_mem_false] at hEmp
    exact Bool.noConfusion hEmp
  · have hChunkOk := hChunks ch hchIn
    dsimp only [checkGeneralOrbitsChunk] at hChunkOk
    have hWit := checkGenericOrbitGen_sound hN1 hc D
      (fun s a => (gammaRows.getD s []).getD a 0) hGet orb (allListBool_sound hChunkOk orb hOrbIn)
    let A := unpackBase (N / 2) N orb.1
    have hALt : ∀ a ∈ A, a < N := unpackBase_lt (N / 2) N orb.1 hN1
    rcases hMaskEq with heqA | ⟨hFalse, _⟩
    · rw [maskOrBits_eq_maskToNat N A hALt] at heqA
      have hEqMask : mask = fun i => memNatList i.val A := maskToNat_inj N _ _ heqA
      rw [← hEqMask] at hWit
      obtain ⟨fA, fS, V, hfA, hfAinj, hfS, hVinv⟩ := hWit
      exact fqGraph_cut_ame_of_left_inv D mask hm fA hfA hfAinj fS hfS V hVinv UC xA x'A
    · exact Bool.noConfusion hFalse

end AmeRecord
