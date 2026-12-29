import Tammes.DegSlow
import Tammes.CertSign

/-! # Rows with coefficients of any sign

`DegSlow.slowOK` needs `n ≥ 0` and `q ≥ 0`. Here the sign of every coefficient decides the table (`Grid.ndv4`), so a price with a negative curvature is a row too. -/

noncomputable section
namespace Lines.Slow4
open Tammes
open Tammes.CertK hiding fld
open Tammes.DegSlow (fld)
open Tammes.FaceK (force and2)
open Tammes.Grid (ndv4)

def pk (n w : ℕ) (f : Side) : ℕ := Nat.rec 0 (fun i s => Nat.add s (Nat.mul (Int.toNat (Int.add 1099511627776 (ndv4 w i f))) (Nat.pow 281474976710656 i))) n
def slow1 (n w : ℕ) (r : Row) : Bool :=
  force (pk n w r.1) fun a => force (pk n w r.2.1) fun b => force (pk n w r.2.2.1) fun c => force (Int.toNat (Int.add 3298534883328 r.2.2.2)) fun m =>
  and2 (decide ((m : ℤ) = 3298534883328 + r.2.2.2)) (and2 (FaceK.all n fun i => and2 (decide (1099511627776 + ndv4 w i r.1 ≤ (fld a i : ℕ))) (and2 (decide (1099511627776 + ndv4 w i r.2.1 ≤ (fld b i : ℕ)))
    (decide (1099511627776 + ndv4 w i r.2.2.1 ≤ (fld c i : ℕ)))))
  (FaceK.all n fun i => force (fld a i) fun x => FaceK.all (Nat.sub n i) fun j => Nat.ble (Nat.add x (Nat.add (fld b j) (fld c (Nat.sub (Nat.sub (Nat.sub n 1) i) j)))) m))
def slowOK (n : ℕ) (l : List ℕ) (r : Row) : Bool := l.all fun w => slow1 n w r

theorem sound {c0 : ℝ} {m : ℕ} {l : List ℕ} (C : Grid.Cov c0 m l) (hm : 0 < m) {r : Row} (h : slowOK (m + 1) l r = true) : TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  unfold slowOK at h
  rw [List.all_eq_true] at h
  intro R g0 g1 g2 t
  refine Grid.box4 C hm (fun k hk i0 i1 i2 hi _ _ _ => ?_) t ⟨Int.floor_le _, Int.le_ceil _⟩ ⟨Int.floor_le _, Int.le_ceil _⟩ ⟨Int.floor_le _, Int.le_ceil _⟩
  have q := h (l.getD k 0) (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
  generalize l.getD k 0 = w at q ⊢
  unfold slow1 at q
  simp only [force_nat] at q
  rw [and2_iff, and2_iff, decide_eq_true_iff, all_iff, all_iff] at q
  obtain ⟨m', v, s⟩ := q
  have v0 := v i0 (by omega)
  have v1 := v i1 (by omega)
  have v2 := v i2 (by omega)
  simp only [and2_iff, decide_eq_true_iff] at v0 v1 v2
  have t := all_iff.mp (s i0 (by omega)) i1 (by show i1 < m + 1 - i0; omega)
  have t' := Nat.le_of_ble_eq_true t
  have e2 : Nat.sub (Nat.sub (Nat.sub (m + 1) 1) i0) i1 = i2 := by show m + 1 - 1 - i0 - i1 = i2; omega
  rw [e2] at t'
  have t2 : ((fld (pk (m + 1) w r.1) i0 : ℕ) : ℤ) + ((fld (pk (m + 1) w r.2.1) i1 : ℕ) + (fld (pk (m + 1) w r.2.2.1) i2 : ℕ)) ≤ (Int.toNat (Int.add 3298534883328 r.2.2.2) : ℕ) := by exact_mod_cast t'
  rw [m'] at t2
  linarith [v0.1, v1.2.1, v2.2.2]

end Lines.Slow4
#print axioms Lines.Slow4.sound
