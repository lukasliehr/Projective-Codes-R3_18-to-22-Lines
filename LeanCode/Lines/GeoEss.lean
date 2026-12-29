import Lines.GeoRing

/-! # Antipodal paths of three edges

`hex_ring`: the closed path `a b c (τ a) (τ b) (τ c)` of an antipodal path of three edges is a ring. `no_path3`: numbers that exclude such paths. -/

noncomputable section
namespace Lines
open Finset Tammes Hull27 Hull27.Atlas
open scoped Classical RealInnerProductSpace
variable {n N : ℕ} {τ : Equiv.Perm (Fin N)} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- the labels of an antipodal path of three edges and their antipodes -/
def hex (τ : Equiv.Perm (Fin N)) (a b c : Fin N) : Finset (Fin N) := {a, b, c, τ a, τ b, τ c}

namespace IsHullA
variable (H : IsHullA τ T c0 Y R g)
include H

theorem hex_rot (a b c : Fin N) : hex τ b c (τ a) = hex τ a b c := by
  ext u; simp only [hex, mem_insert, mem_singleton, H.anti.inv]; tauto

/-- the neighbours of `a` on the ring -/
theorem hex_nbr (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {a b c : Fin N} (ab : T.edge a b) (bc : T.edge b c) (ca : T.edge c (τ a)) {u : Fin N} (hu : u ∈ hex τ a b c) :
    T.edge a u ↔ u = b ∨ u = τ c := by
  have ac : T.edge a (τ c) := H.reg.rev (H.edge_swap.mp ca)
  constructor
  · intro e
    simp only [hex, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl (H.reg.ne e)
    · exact Or.inl rfl
    · exact absurd ac (H.not_both h0 h1 e)
    · exact absurd e (H.not_tau h0 h1 a)
    · exact absurd e (H.not_both h0 h1 ab)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ab
    · exact ac

theorem hex_ne (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {b c : Fin N} (bc : T.edge b c) : b ≠ τ c := fun e => H.not_tau h0 h1 c (H.reg.rev (by rw [← e]; exact bc))

/-- a sum over the neighbours of `a` on the ring -/
theorem hex_sum (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {a b c : Fin N} (ab : T.edge a b) (bc : T.edge b c) (ca : T.edge c (τ a)) {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ∑ u ∈ T.nbr a, (if u ∈ hex τ a b c then f u else 0) = f b + f (τ c) := by
  rw [← sum_filter, ← sum_pair (H.hex_ne h0 h1 bc)]
  refine sum_congr ?_ fun _ _ => rfl
  ext u
  rw [mem_filter, mem_nbr, mem_insert, mem_singleton]
  constructor
  · rintro ⟨e, hu⟩; exact (H.hex_nbr h0 h1 ab bc ca hu).mp e
  · intro e
    have hu : u ∈ hex τ a b c := by simp only [hex, mem_insert, mem_singleton]; tauto
    exact ⟨(H.hex_nbr h0 h1 ab bc ca hu).mpr e, hu⟩

/-- what holds for the first label of all rotated paths holds on the ring -/
theorem hex_all {P : Fin N → Prop} {a b c : Fin N} (ab : T.edge a b) (bc : T.edge b c) (ca : T.edge c (τ a))
    (h : ∀ a' b' c', T.edge a' b' → T.edge b' c' → T.edge c' (τ a') → hex τ a' b' c' = hex τ a b c → P a') : ∀ x ∈ hex τ a b c, P x := by
  have e1 := H.map.edge ab
  have e2 := H.map.edge bc
  have e3 := H.map.edge ca
  rw [H.anti.inv] at e3
  have r1 := H.hex_rot a b c
  have r2 := (H.hex_rot b c (τ a)).trans r1
  have r3 := (H.hex_rot c (τ a) (τ b)).trans r2
  have r4 := (H.hex_rot (τ a) (τ b) (τ c)).trans r3
  have r5 := (H.hex_rot (τ b) (τ c) (τ (τ a))).trans r4
  rw [H.anti.inv] at r4 r5
  rw [H.anti.inv] at r5
  intro x hx
  simp only [hex, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h _ _ _ ab bc ca rfl
  · exact h _ _ _ bc ca e1 r1
  · exact h _ _ _ ca e1 e2 r2
  · exact h _ _ _ e1 e2 (by rw [H.anti.inv]; exact e3) r3
  · exact h _ _ _ e2 e3 (by rw [H.anti.inv]; exact ab) r4
  · exact h _ _ _ e3 ab (by rw [H.anti.inv]; exact bc) r5

theorem hex_ring (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {a b c : Fin N} (ab : T.edge a b) (bc : T.edge b c) (ca : T.edge c (τ a)) : Ring T (hex τ a b c) where
  two := H.hex_all ab bc ca fun a' b' c' e1 e2 e3 q => by rw [← q]; exact H.hex_sum h0 h1 e1 e2 e3 fun _ => 1
  no := by
    refine fun x u y t hx => (H.hex_all (P := fun x => ∀ u y, T.Tri x u y → u ∈ hex τ a b c → y ∉ hex τ a b c) ab bc ca ?_ x hx) u y t
    intro a' b' c' e1 e2 e3 q u y t hu hy
    rw [← q] at hu hy
    have k1 := (H.hex_nbr h0 h1 e1 e2 e3 hu).mp t.xu
    have k2 := (H.hex_nbr h0 h1 e1 e2 e3 hy).mp (H.reg.rev t.yx)
    have ne := H.reg.ne t.uy
    have both := H.not_both h0 h1 e2
    rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl
    · exact ne rfl
    · exact both t.uy
    · exact both (H.reg.rev t.uy)
    · exact ne rfl

theorem hex_card (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {a b c : Fin N} (ab : T.edge a b) (bc : T.edge b c) (ca : T.edge c (τ a)) : (hex τ a b c).card = 6 := by
  have n1 := H.reg.ne ab
  have n2 := H.reg.ne bc
  have n3 : a ≠ c := fun e => H.not_tau h0 h1 a (by rw [← e] at ca; exact ca)
  have m1 := H.hex_ne h0 h1 ab
  have m2 := H.hex_ne h0 h1 bc
  have m3 : a ≠ τ c := fun e => H.reg.ne ca (by rw [e, H.anti.inv])
  have t := H.anti.ne
  have i := H.anti.inv
  have j := τ.injective
  have m1' : b ≠ τ a := fun e => m1 (by rw [e, i])
  have m2' : c ≠ τ b := fun e => m2 (by rw [e, i])
  have m3' : c ≠ τ a := fun e => m3 (by rw [e, i])
  unfold hex
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair]
  · exact fun e => n2 (j e)
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun e => n1 (j e), fun e => n3 (j e)⟩
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨m3', m2', (t c).symm⟩
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨n2, m1', (t b).symm, m2⟩
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1, n3, (t a).symm, m1, m3⟩

/-- the sum over the darts of the ring: four times the sum over the three edges -/
theorem hex_total (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) {a b c : Fin N} (ab : T.edge a b) (bc : T.edge b c) (ca : T.edge c (τ a)) (f : Fin N → Fin N → ℝ)
    (sy : ∀ x u, f u x = f x u) (an : ∀ x u, f (τ x) (τ u) = f x u) :
    ∑ x ∈ hex τ a b c, ∑ u ∈ T.nbr x, (if u ∈ hex τ a b c then f x u else 0) = 4 * (f a b + f b c + f c (τ a)) := by
  have card := H.hex_card h0 h1 ab bc ca
  have e1 := H.map.edge ab
  have e2 := H.map.edge bc
  have e3 := H.map.edge ca
  rw [H.anti.inv] at e3
  have r1 := H.hex_rot a b c
  have r2 := (H.hex_rot b c (τ a)).trans r1
  have r3 := (H.hex_rot c (τ a) (τ b)).trans r2
  have r4 := (H.hex_rot (τ a) (τ b) (τ c)).trans r3
  have r5 := (H.hex_rot (τ b) (τ c) (τ (τ a))).trans r4
  rw [H.anti.inv] at r4 r5
  rw [H.anti.inv] at r5
  have s0 := H.hex_sum h0 h1 ab bc ca (f a)
  have s1 := H.hex_sum h0 h1 bc ca e1 (f b)
  have s2 := H.hex_sum h0 h1 ca e1 e2 (f c)
  have s3 := H.hex_sum h0 h1 e1 e2 (by rw [H.anti.inv]; exact e3) (f (τ a))
  have s4 := H.hex_sum h0 h1 e2 e3 (by rw [H.anti.inv]; exact ab) (f (τ b))
  have s5 := H.hex_sum h0 h1 e3 ab (by rw [H.anti.inv]; exact bc) (f (τ c))
  rw [r1] at s1; rw [r2] at s2; rw [r3] at s3; rw [r4] at s4; rw [r5] at s5
  -- the six labels are different
  have sum6 : ∀ F : Fin N → ℝ, ∑ x ∈ hex τ a b c, F x = F a + (F b + (F c + (F (τ a) + (F (τ b) + F (τ c))))) := by
    have nd : [a, b, c, τ a, τ b, τ c].Nodup := by
      have : ([a, b, c, τ a, τ b, τ c].toFinset).card = [a, b, c, τ a, τ b, τ c].length := by
        rw [show [a, b, c, τ a, τ b, τ c].toFinset = hex τ a b c by simp [hex], card]; rfl
      exact Multiset.coe_nodup.mp ((Multiset.toFinset_card_eq_card_iff_nodup (m := (↑[a, b, c, τ a, τ b, τ c] : Multiset (Fin N)))).mp this)
    intro F
    rw [show hex τ a b c = [a, b, c, τ a, τ b, τ c].toFinset by simp [hex], List.sum_toFinset F nd]
    simp
  rw [sum6, s0, s1, s2, s3, s4, s5]
  simp only [H.anti.inv]
  have k1 : f a (τ c) = f c (τ a) := by rw [← an a (τ c), H.anti.inv, sy]
  have k3 : f (τ a) c = f c (τ a) := sy _ _
  have k4 : f (τ c) a = f c (τ a) := by rw [← an (τ c) a, H.anti.inv]
  have k5 : f c b = f b c := sy _ _
  have k6 : f b a = f a b := sy _ _
  simp only [an, k1, k3, k4, k5, k6]
  ring

end IsHullA

/-- **No antipodal path of three edges**, from numbers: a path `x u y (τ x)` does not exist. `E / (2¹⁶ 10⁶)` is at most `4 (3 c0 - 3/2) / (1 - c0)`. -/
theorem no_path3 (D : RingData) (S : D.Sym) (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) {L0 L1 : List ℕ} (h : ∀ r ∈ D.rows L0 L1, Holds c0 r) {lo hi : ℕ} {l0 l1 : ℕ → ℕ}
    {lam m0 m1 E : ℤ} (num : D.Num N lo hi 6 L0 L1 l0 l1 lam m0 m1 E) (hE : (E : ℝ) / 10 ^ 6 / 2 ^ 16 ≤ 4 * ((3 * c0 - 3 / 2) / (1 - c0)))
    (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ hi) {x u y : Fin N} (xu : T.edge x u) (uy : T.edge u y) : ¬ T.edge y (τ x) := fun yx => by
  refine D.no_ring S h1 h num H.toIsHull s deg (H.hex_ring h0 h2 xu uy yx) (H.hex_card h0 h2 xu uy yx) (hE.trans ?_)
  rw [H.hex_total h0 h2 xu uy yx (fun x u => (c0 - ⟪Y x, Y u⟫) / (1 - c0)) (fun x u => by rw [real_inner_comm]) (fun x u => by rw [H.anti.prod])]
  have p := H.path3 s.1 h0 h2 xu uy yx
  have cv : 0 < 1 - c0 := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) cv.le

end Lines
#print axioms Lines.no_path3
