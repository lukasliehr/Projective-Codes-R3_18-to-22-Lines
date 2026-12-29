import Lines.ForbidK
import Lines.Total
import Tammes.StarSum
import Tammes.GeoClique

/-! # The price inequality of a triangulation in which some tiles have their own prices

Tiles `t i 0, t i 1, t i 2` (`i : ι`) of the hull are marked; their darts are different. A marked tile has its own weights `S i j` of the corners, its own convexity `p i j` and charge `b i j` of the sides and
its own bound `M i`; all other tiles have the weights `w` and the prices `P` of the vertices, the convexity `p0` and the charge `-z`. `tiles`: the sum over all tiles. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Star
variable {N : ℕ} {T : Atlas N} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

def Pos (a : Poly) : Prop := 0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ 0 ≤ a.2.2
def mom (a : Poly) (x : ℝ) : ℝ := a.1 + a.2.1 * x + a.2.2 * x ^ 2
/-- the function of a side -/
def sf (c : ℝ) (f : ℤ × ℤ × ℤ × ℤ) (R g : ℝ) : ℝ := side c f.1 f.2.1 f.2.2.1 f.2.2.2 R g

theorem mom_nonneg {a : Poly} (h : Pos a) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mom a x := by
  obtain ⟨h0, h1, h2⟩ := h
  have h0 : (0:ℝ) ≤ a.1 := by exact_mod_cast h0
  have h1 : (0:ℝ) ≤ a.2.1 := by exact_mod_cast h1
  have h2 : (0:ℝ) ≤ a.2.2 := by exact_mod_cast h2
  unfold mom; positivity

theorem sf_mk (W : ℤ) (a : Poly) (b : ℤ) (R g : ℝ) : sf c (mk W a b) R g = phi W (mom a (xs c R g) / 2) (b * xs c R g) R g := by
  simp only [sf, mk, side, phi, mom]; push_cast; ring

/-- the sum over all darts of a function that is changed on some different darts -/
theorem ds_extend {α : Type} [Fintype α] (d : α → Fin N × Fin N) (inj : Function.Injective d) (ed : ∀ e, T.edge (d e).1 (d e).2) (v : α → ℝ) (b : Fin N × Fin N → ℝ) :
    ds T (fun x u => Function.extend d v b (x, u)) = ds T (fun x u => b (x, u)) + ∑ e, (v e - b (d e)) := by
  have all (G : Fin N × Fin N → ℝ) : ds T (fun x u => G (x, u)) = ∑ q : Fin N × Fin N, if T.edge q.1 q.2 then G q else 0 := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => by unfold Hull27.Atlas.nbr; rw [sum_filter]
  have key : ds T (fun x u => Function.extend d v b (x, u) - b (x, u)) = ∑ e, (v e - b (d e)) := by
    rw [all fun q => Function.extend d v b q - b q, ← sum_subset (subset_univ (univ.image d)) fun q _ hq => ?_, sum_image fun a _ b _ h => inj h]
    · exact sum_congr rfl fun e _ => by rw [if_pos (ed e), inj.extend_apply]
    · have : ¬ ∃ e, d e = q := fun ⟨e, h⟩ => hq (mem_image.mpr ⟨e, mem_univ _, h⟩)
      rw [Function.extend_apply' _ _ _ this, sub_self, ite_self]
  rw [ds_sub] at key; linarith

variable {ι : Type} [Fintype ι]
theorem tri_all {t : ι → Fin 3 → Fin N} (tri : ∀ i, T.Tri (t i 0) (t i 1) (t i 2)) (i : ι) (j : Fin 3) : T.Tri (t i j) (t i (j + 1)) (t i (j + 2)) := by
  fin_cases j
  · exact tri i
  · exact (tri i).rot
  · exact (tri i).rot.rot

def dart (t : ι → Fin 3 → Fin N) (e : ι × Fin 3) : Fin N × Fin N := (t e.1 e.2, t e.1 (e.2 + 1))

theorem ex_xs (H : IsHull T c Y R g) {x u : Fin N} (e : T.edge x u) : xs c (R x u) (g x u) = Rows.ex c Y x u := by unfold Rows.ex xs; rw [H.prd_eq e]

theorem tiles (H : IsHull T c Y R g) (sep : Sep c Y) (hc : c < 1) (t : ι → Fin 3 → Fin N) (tri : ∀ i, T.Tri (t i 0) (t i 1) (t i 2)) (inj : Function.Injective (dart t))
    (w P : Fin N → ℤ) (S : ι → Fin 3 → ℤ) (p0 : Poly) (z : ℤ) (p : ι → Fin 3 → Poly) (b : ι → Fin 3 → ℤ) (M : ι → ℤ) (pos0 : Pos p0) (pos : ∀ i j, Pos (p i j))
    (two : ∀ e f, dart t f = (dart t e).swap → p f.1 f.2 = p e.1 e.2) (one : ∀ e, (∀ f, dart t f ≠ (dart t e).swap) → p e.1 e.2 = p0)
    (miss : ∀ x u y, T.Tri x u y → TileBound c (mk (w x + w u) p0 (-z)) (mk (w u + w y) p0 (-z)) (mk (w y + w x) p0 (-z)) (P x + P u + P y))
    (known : ∀ i, TileBound c (mk (S i 0 + S i 1) (p i 0) (b i 0)) (mk (S i 1 + S i 2) (p i 1) (b i 1)) (mk (S i 2 + S i 0) (p i 2) (b i 2)) (M i)) :
    ∑ v, (2 * Real.pi * w v - (T.nbr v).card * ((P v : ℝ) / 65536)) - z * ds T (Rows.ex c Y) + ∑ i, ∑ j, ((b i j : ℝ) + z) * Rows.ex c Y (t i j) (t i (j + 1)) +
      ∑ i, ∑ j, ((P (t i j) : ℝ) / 65536 + ((S i j : ℝ) - w (t i j)) * IsHull.crn T R g (t i j) (t i (j + 2))) ≤ ∑ i, (M i : ℝ) / 65536 := by
  have tr := tri_all tri
  have ed (e : ι × Fin 3) : T.edge (dart t e).1 (dart t e).2 := (tr e.1 e.2).a.edge
  set A : Fin N × Fin N → Poly := Function.extend (dart t) (fun e => p e.1 e.2) fun _ => p0 with hA
  set B : Fin N × Fin N → ℤ := Function.extend (dart t) (fun e => b e.1 e.2) fun _ => -z with hB
  have A1 (e) : A (dart t e) = p e.1 e.2 := inj.extend_apply _ _ e
  have B1 (e) : B (dart t e) = b e.1 e.2 := inj.extend_apply _ _ e
  have A0 {q} (h : ∀ e, dart t e ≠ q) : A q = p0 := Function.extend_apply' _ _ _ fun ⟨e, he⟩ => h e he
  have B0 {q} (h : ∀ e, dart t e ≠ q) : B q = -z := Function.extend_apply' _ _ _ fun ⟨e, he⟩ => h e he
  have Apos (q) : Pos (A q) := by
    by_cases h : ∃ e, dart t e = q
    · obtain ⟨e, rfl⟩ := h; rw [A1]; exact pos _ _
    · rw [A0 fun e he => h ⟨e, he⟩]; exact pos0
  have Asym (q : Fin N × Fin N) : A q.swap = A q := by
    by_cases h : ∃ e, dart t e = q
    · obtain ⟨e, rfl⟩ := h
      by_cases k : ∃ f, dart t f = (dart t e).swap
      · obtain ⟨f, hf⟩ := k
        rw [← hf, A1, A1]; exact two e f hf
      · rw [A0 fun f hf => k ⟨f, hf⟩, A1, one e fun f hf => k ⟨f, hf⟩]
    · by_cases k : ∃ f, dart t f = q.swap
      · obtain ⟨f, hf⟩ := k
        rw [← hf, A1, A0 fun e he => h ⟨e, he⟩]
        exact one f fun e he => h ⟨e, by rw [he, hf, Prod.swap_swap]⟩
      · rw [A0 fun e he => h ⟨e, he⟩, A0 fun f hf => k ⟨f, hf⟩]
  have x0 {x u} (e : T.edge x u) : 0 ≤ xs c (R x u) (g x u) := by
    rw [ex_xs H e]; exact div_nonneg (sub_nonneg.mpr (sep.2 x u (H.reg.ne e))) (by linarith)
  have bb := H.toMetric.basic' H.reg (fun v => (w v : ℝ)) (fun x u => mom (A (x, u)) (xs c (R x u) (g x u)) / 2) (fun x u => B (x, u) * xs c (R x u) (g x u))
    (fun x u e => div_nonneg (mom_nonneg (Apos _) (x0 e)) (by norm_num))
    (fun x u e => by rw [ex_xs H e, ex_xs H (H.reg.rev e), show Rows.ex c Y u x = Rows.ex c Y x u by unfold Rows.ex; rw [real_inner_comm], show ((u, x) : Fin N × Fin N) = Prod.swap (x, u) from rfl, Asym])
  set old : Fin N → Fin N → ℝ := fun x u => phi ((w x : ℝ) + w u) (mom (A (x, u)) (xs c (R x u) (g x u)) / 2) (B (x, u) * xs c (R x u) (g x u)) (R x u) (g x u) with hold
  -- one marked tile
  have mark (i : ι) : ∑ j, old (t i j) (t i (j + 1)) + ∑ j, ((S i j : ℝ) - w (t i j)) * IsHull.crn T R g (t i j) (t i (j + 2)) ≤ (M i : ℝ) / 65536 := by
    have k := known i _ _ _ _ (H.toMetric.tile H.reg sep (tri i))
    change sf c _ _ _ + sf c _ _ _ + sf c _ _ _ ≤ _ at k
    rw [sf_mk, sf_mk, sf_mk] at k
    have r1 := H.R_tri (tri i)
    have r2 := (H.R_tri (tri i).rot).trans r1
    have c1 := H.crn_tri (tri i)
    have c2 := H.crn_tri (tri i).rot
    have c0 := H.crn_tri (tri i).rot.rot
    have a0 := A1 (i, 0)
    have a1 := A1 (i, 1)
    have a2 := A1 (i, 2)
    have b0 := B1 (i, 0)
    have b1 := B1 (i, 1)
    have b2 := B1 (i, 2)
    simp only [dart, Fin.isValue, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, zero_add] at a0 a1 a2 b0 b1 b2
    simp only [Fin.sum_univ_three, Fin.isValue, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, zero_add, hold,
      a0, a1, a2, b0, b1, b2, c0, c1, c2, r1, r2, phi]
    simp only [phi] at k
    push_cast at k
    norm_num at k ⊢
    linarith
  set m : Fin N × Fin N → ℝ := Function.extend (dart t) (fun e => (M e.1 : ℝ) / 65536 - ∑ j, ((S e.1 j : ℝ) - w (t e.1 j)) * IsHull.crn T R g (t e.1 j) (t e.1 (j + 2)))
    fun q => (P q.1 : ℝ) / 65536 + (P q.2 : ℝ) / 65536 + (P (T.turn q.1 q.2) : ℝ) / 65536 with hm
  have tile (x u : Fin N) (e : T.edge x u) : old x u + old u (T.turn x u) + old (T.turn x u) x ≤ m (x, u) := by
    by_cases h : ∃ e, dart t e = (x, u)
    · obtain ⟨⟨i, j⟩, h⟩ := h
      rw [← h, hm, inj.extend_apply]
      have k := mark i
      obtain ⟨rfl, rfl⟩ : t i j = x ∧ t i (j + 1) = u := Prod.mk.inj h
      rw [(tr i j).a.next]
      have rot : old (t i j) (t i (j + 1)) + old (t i (j + 1)) (t i (j + 2)) + old (t i (j + 2)) (t i j) = ∑ j, old (t i j) (t i (j + 1)) := by
        rw [Fin.sum_univ_three]
        fin_cases j <;> simp only [Fin.isValue, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, zero_add,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
      rw [rot]; linarith
    · have t0 := H.reg.corner e
      have off (a : Fin N × Fin N) (h : ¬ ∃ e, dart t e = (a.1, a.2)) (y) (r : T.Tri y a.1 a.2) : ¬ ∃ e, dart t e = (y, a.1) := by
        rintro ⟨⟨i, j⟩, k⟩
        obtain ⟨rfl, k'⟩ : t i j = y ∧ t i (j + 1) = a.1 := Prod.mk.inj k
        refine h ⟨(i, j + 1), Prod.ext k' ?_⟩
        have := (tr i j).a.next
        rw [k', r.a.next] at this
        show t i (j + 1 + 1) = a.2
        rw [this]; congr 1; rw [add_assoc]; rfl
      have h2 := off (x, u) h _ t0.rot.rot
      have h1 := off (T.turn x u, x) h2 _ t0.rot
      have k := miss _ _ _ t0 _ _ _ _ (H.toMetric.tile H.reg sep t0)
      change sf c _ _ _ + sf c _ _ _ + sf c _ _ _ ≤ _ at k
      rw [sf_mk, sf_mk, sf_mk] at k
      have r1 := H.R_tri t0
      have r2 := (H.R_tri t0.rot).trans r1
      have E {q} (h : ¬ ∃ e, dart t e = q) : ∀ e, dart t e ≠ q := fun e he => h ⟨e, he⟩
      rw [hm, Function.extend_apply' _ _ _ h]
      simp only [hold, A0 (E h), A0 (E h1), A0 (E h2), B0 (E h), B0 (E h1), B0 (E h2), r1, r2]
      push_cast at k ⊢
      norm_num at k ⊢
      linarith
  have s3 := ds_le tile
  rw [ds_three H.reg old, hm, ds_extend _ inj ed] at s3
  have pay : ds T (fun x u => (P x : ℝ) / 65536 + (P u : ℝ) / 65536 + (P (T.turn x u) : ℝ) / 65536) = 3 * ∑ v, (T.nbr v).card * ((P v : ℝ) / 65536) := by
    have := ds_three H.reg fun x _ => (P x : ℝ) / 65536
    rw [this]; congr 1; simp [ds]
  have chg : ds T (fun x u => B (x, u) * xs c (R x u) (g x u)) = -(z * ds T (Rows.ex c Y)) + ∑ i, ∑ j, ((b i j : ℝ) + z) * Rows.ex c Y (t i j) (t i (j + 1)) := by
    have e1 : ds T (fun x u => B (x, u) * xs c (R x u) (g x u)) = ds T fun x u => Function.extend (dart t) (fun e => (b e.1 e.2 : ℝ) * Rows.ex c Y (dart t e).1 (dart t e).2) (fun q => -(z : ℝ) * Rows.ex c Y q.1 q.2) (x, u) :=
      ds_congr fun x u e => by
        rw [ex_xs H e]
        by_cases h : ∃ e, dart t e = (x, u)
        · obtain ⟨e, h⟩ := h
          rw [← h, B1, inj.extend_apply, h]
        · rw [B0 fun e he => h ⟨e, he⟩, Function.extend_apply' _ _ _ h]; push_cast; ring
    rw [e1, ds_extend _ inj ed, ds_mul, Fintype.sum_prod_type]
    simp only [dart]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have marks : ∑ e : ι × Fin 3, ((M e.1 : ℝ) / 65536 - ∑ j, ((S e.1 j : ℝ) - w (t e.1 j)) * IsHull.crn T R g (t e.1 j) (t e.1 (j + 2)) -
      ((P (dart t e).1 : ℝ) / 65536 + (P (dart t e).2 : ℝ) / 65536 + (P (T.turn (dart t e).1 (dart t e).2) : ℝ) / 65536)) =
      3 * (∑ i, (M i : ℝ) / 65536 - ∑ i, ∑ j, ((P (t i j) : ℝ) / 65536 + ((S i j : ℝ) - w (t i j)) * IsHull.crn T R g (t i j) (t i (j + 2)))) := by
    rw [Fintype.sum_prod_type, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [dart, (tr i _).a.next]
    simp only [Fin.sum_univ_three, Fin.isValue, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, zero_add]
    ring
  rw [pay, marks] at s3
  change 2 * Real.pi * _ + ds T _ ≤ ds T old at bb
  rw [chg] at bb
  rw [sum_sub_distrib, ← mul_sum]
  linarith

end Lines.Forbid
end
#print axioms Lines.Forbid.tiles
