import Lines.ForbidVert
import Tammes.DegRows

/-! # The triangles outside a small map: all triples of degrees -/

noncomputable section
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Star Lines.Gen
open Tammes.CertK.Blk (Bk)
variable {c : ℝ} {r : Row} {p0 : Poly} {z0 : ℤ} {L : List Bk} {nT : ℕ} {sT dT : List ℕ}

/-- the bound of a triangle outside the pattern whose vertices have the degrees of `a`, `b`, `e` -/
def TB (c : ℝ) (p0 : Poly) (z0 : ℤ) (a b e : Cl) : Prop := TileBound c (side0 p0 z0 a b) (side0 p0 z0 b e) (side0 p0 z0 e a) (a.P + b.P + e.P)
theorem side0_comm (a b : Cl) : side0 p0 z0 a b = side0 p0 z0 b a := by unfold side0; rw [Int.add_comm]
theorem TB.rot {a b e : Cl} (h : TB c p0 z0 a b e) : TB c p0 z0 b e a := by
  have k := TileBound.rot' h
  unfold TB; rwa [show b.P + e.P + a.P = a.P + b.P + e.P by ring]
theorem TB.swap {a b e : Cl} (h : TB c p0 z0 a b e) : TB c p0 z0 a e b := by
  have k := TileBound.swap' h
  unfold TB; rwa [show a.P + e.P + b.P = a.P + b.P + e.P by ring, side0_comm a e, side0_comm e b, side0_comm b a]

/-- `fits` in the form of inequalities -/
theorem fits_iff {a b e : Cl} : fits a b e = true ↔ (1 + (if a.d = b.d then 1 else 0) + (if a.d = e.d then 1 else 0) ≤ a.q ∧ 1 + (if b.d = a.d then 1 else 0) + (if b.d = e.d then 1 else 0) ≤ b.q) ∧
    1 + (if e.d = a.d then 1 else 0) + (if e.d = b.d then 1 else 0) ≤ e.q := by
  have q (i j : Cl) : (bif Nat.beq i.d j.d then 1 else 0) = if i.d = j.d then 1 else 0 := by
    by_cases h : i.d = j.d
    · rw [if_pos h, Nat.beq_eq.mpr h]; rfl
    · rw [if_neg h, show Nat.beq i.d j.d = false by rw [Bool.eq_false_iff]; exact fun k => h (Nat.beq_eq.mp k)]; rfl
  unfold fits
  simp only [q, Bool.and_eq_true, Nat.ble_eq, and_assoc]
theorem fits_rot {a b e : Cl} (h : fits a b e = true) : fits b e a = true := by
  rw [fits_iff] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨⟨by omega, by omega⟩, by omega⟩
theorem fits_swap {a b e : Cl} (h : fits a b e = true) : fits a e b = true := by
  rw [fits_iff] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨⟨by omega, by omega⟩, by omega⟩

variable (hc : c < 1) (good : CertK.Blk.Good c nT sT dT L)
include hc good
theorem miss3_spec {x y : Cl} {l : List Cl} (h : miss3 L p0 z0 x y l = true) : ∀ z ∈ l, fits x y z = true → TB c p0 z0 x y z := fun z hz f => by
  have k := List.all_eq_true.mp h z hz
  rw [f] at k
  exact tileOK_sound hc good (by simpa using k)
theorem miss2_spec {x : Cl} : ∀ {l : List Cl}, miss2 L p0 z0 x l = true → ∀ y ∈ l, ∀ z ∈ l, fits x y z = true → TB c p0 z0 x y z
  | [], _ => by simp
  | a :: l, h => by
    simp only [miss2, Bool.and_eq_true] at h
    have h1 := miss3_spec hc good h.1
    have h2 := miss2_spec h.2
    intro y hy z hz f
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h1 z hz f
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact (h1 y hy (fits_swap f)).swap
      · exact h2 y hy' z hz' f
theorem miss_spec : ∀ {l : List Cl}, miss L p0 z0 l = true → ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, fits x y z = true → TB c p0 z0 x y z
  | [], _ => by simp
  | a :: l, h => by
    simp only [miss, Bool.and_eq_true] at h
    have h1 := miss2_spec hc good h.1
    have h2 := miss_spec h.2
    intro x hx y hy z hz f
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h1 y hy z hz f
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact (h1 z hz x hx (fits_rot f)).rot.rot
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact (h1 x hx y hy (fits_rot (fits_rot f))).rot
        · exact h2 x hx' y hy' z hz' f

omit hc good in
theorem wt_anti (a : ℕ) : wt r (anti a) = wt r a := by unfold wt; rw [show Nat.div (anti a) 2 = Nat.div a 2 from anti_div a]
omit hc good in
theorem sd_anti {a b : ℕ} (h : a / 2 ≠ b / 2) : sd r (anti b) (anti a) = sd r a b := by
  unfold sd; rw [wt_anti, wt_anti, code_anti h, Int.add_comm]
end Lines.Forbid
end
