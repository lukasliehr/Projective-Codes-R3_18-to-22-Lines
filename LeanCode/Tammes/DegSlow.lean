import Tammes.DegCase

/-! # Rows with weights of any sign

The packed check of `Tammes/MainRow.lean` needs weights that are not positive. `slowOK` compares a row with the table node by node, for any sign (about 1 s for a row on the grid
32 x 32); rows without any coefficient are trivial. -/

noncomputable section
namespace Tammes.DegSlow
open CertK
open FaceK (force and2)

/-- the values of a side at the nodes `0, …, n - 1` of the row `w`, increased by `2⁴⁰`, in fields of 48 bits -/
def pk (n w : ℕ) (f : Side) : ℕ := Nat.rec 0 (fun i s => Nat.add s (Nat.mul (Int.toNat (Int.add 1099511627776 (ndv w i f))) (Nat.pow 281474976710656 i))) n
def fld (P i : ℕ) : ℕ := Nat.mod (Nat.div P (Nat.pow 281474976710656 i)) 281474976710656
def slow1 (n w : ℕ) (r : Row) : Bool :=
  force (pk n w r.1) fun a => force (pk n w r.2.1) fun b => force (pk n w r.2.2.1) fun c => force (Int.toNat (Int.add 3298534883328 r.2.2.2)) fun m =>
  and2 (decide ((m : ℤ) = 3298534883328 + r.2.2.2)) (and2 (FaceK.all n fun i => and2 (decide (1099511627776 + ndv w i r.1 ≤ (fld a i : ℕ))) (and2 (decide (1099511627776 + ndv w i r.2.1 ≤ (fld b i : ℕ)))
    (decide (1099511627776 + ndv w i r.2.2.1 ≤ (fld c i : ℕ)))))
  (FaceK.all n fun i => force (fld a i) fun x => FaceK.all (Nat.sub n i) fun j => Nat.ble (Nat.add x (Nat.add (fld b j) (fld c (Nat.sub (Nat.sub (Nat.sub n 1) i) j)))) m))
def slowOK (n : ℕ) (l : List ℕ) (r : Row) : Bool :=
  and2 (decide (0 ≤ r.1.2.1 ∧ 0 ≤ r.2.1.2.1 ∧ 0 ≤ r.2.2.1.2.1 ∧ 0 ≤ r.1.2.2.1 ∧ 0 ≤ r.2.1.2.2.1 ∧ 0 ≤ r.2.2.1.2.2.1)) (l.all fun w => slow1 n w r)
def zeroOK (r : Row) : Bool := decide (r.1 = (0, 0, 0, 0) ∧ r.2.1 = (0, 0, 0, 0) ∧ r.2.2.1 = (0, 0, 0, 0) ∧ 0 ≤ r.2.2.2)
def anyOK (n : ℕ) (l : List ℕ) (L : List Row) : Bool := L.all fun r => zeroOK r || slowOK n l r

theorem slow_sound {c0 : ℝ} {n : ℕ} {l : List ℕ} (g : Grid c0 n l) {r : Row} (h : slowOK n l r = true) : TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  unfold slowOK at h
  rw [and2_iff, decide_eq_true_iff, List.all_eq_true] at h
  obtain ⟨⟨a, b, c, d, e, f⟩, h⟩ := h
  refine g _ _ _ _ a b c d e f fun w hw i0 i1 i2 hi => ?_
  have q := h w hw
  unfold slow1 at q
  simp only [force_nat] at q
  rw [and2_iff, and2_iff, decide_eq_true_iff, all_iff, all_iff] at q
  obtain ⟨m, v, s⟩ := q
  have v0 := v i0 (by omega)
  have v1 := v i1 (by omega)
  have v2 := v i2 (by omega)
  simp only [and2_iff, decide_eq_true_iff] at v0 v1 v2
  have t := all_iff.mp (s i0 (by omega)) i1 (by show i1 < n - i0; omega)
  have t' := Nat.le_of_ble_eq_true t
  have e2 : Nat.sub (Nat.sub (Nat.sub n 1) i0) i1 = i2 := by show n - 1 - i0 - i1 = i2; omega
  rw [e2] at t'
  have t2 : ((fld (pk n w r.1) i0 : ℕ) : ℤ) + ((fld (pk n w r.2.1) i1 : ℕ) + (fld (pk n w r.2.2.1) i2 : ℕ)) ≤ (Int.toNat (Int.add 3298534883328 r.2.2.2) : ℕ) := by exact_mod_cast t'
  rw [m] at t2
  linarith [v0.1, v1.2.1, v2.2.2]

theorem any_sound {c0 : ℝ} {n : ℕ} {l : List ℕ} (g : Grid c0 n l) {L : List Row} (h : anyOK n l L = true) : ∀ r ∈ L, TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  intro r hr
  have q := List.all_eq_true.mp h r hr
  rcases Bool.or_eq_true_iff.mp q with z | z
  · unfold zeroOK at z
    rw [decide_eq_true_iff] at z
    obtain ⟨a, b, c, d⟩ := z
    rw [a, b, c]
    intro R g0 g1 g2 _
    have : (0 : ℝ) ≤ r.2.2.2 / 2 ^ 16 := by have : (0 : ℝ) ≤ r.2.2.2 := by exact_mod_cast d
                                            positivity
    simpa [side] using this
  · exact slow_sound g z

end Tammes.DegSlow
