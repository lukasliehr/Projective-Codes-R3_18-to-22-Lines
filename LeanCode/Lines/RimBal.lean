import Lines.ForbidOk

/-! # The rim layer: charges against multipliers when both incidences of every edge have a charge -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid.Rim
open Tammes Hull27 Hull27.Atlas Star Lines.Gen
variable {N n : ℕ} {c : ℝ} {Y : Fin N → V} {p : Pat} {ψ : ℕ → Fin N} {r : Row}

/-- a sum over the triangles of both sheets -/
theorem sum_codes (F : Fine p.faces n) (φ : ℕ → ℝ) : ∑ e : (Fin p.faces.length × Bool) × Fin 3, φ (code (lab p.faces e.1 e.2) (lab p.faces e.1 (e.2 + 1))) = 2 * ((codes p.faces).map φ).sum := by
  rw [codes, List.map_map, sum_crns, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, two_mul]
  congr 1
  rw [← Equiv.sum_comp sgE fun j => (φ ∘ fun c : ℕ × ℕ × ℕ => code c.1 c.2.1) (cr p.faces i j, cr p.faces i (j + 1), cr p.faces i (j + 2))]
  exact sum_congr rfl fun j _ => by rw [F.code_lab i true j, if_pos rfl]; rfl

/-- **The charges pay the multipliers `l`**: `D` contains both darts of every edge of the table -/
theorem balance2 {D : List ℕ} (nd : D.Nodup) {l : List (ℕ × ℤ)} (gr : grow 0 r.tab = true) (x0 : ∀ e ∈ r.tab, 0 ≤ xc c Y ψ e.k) (cl : ∀ e ∈ r.tab, e.k ∈ D ∧ e.k ^^^ 65 ∈ D)
    (lk : ∀ e ∈ l, ∃ t ∈ r.tab, t.k = e.1) (bl : ∀ e ∈ r.tab, load l e.k ≤ (e.b + r.z) + (e.b' + r.z)) :
    (l.map fun e => (e.2 : ℝ) * xc c Y ψ e.1).sum ≤ (D.map fun k => ((chg r k : ℝ) + r.z) * xc c Y ψ (key k)).sum := by
  obtain ⟨ev, nt⟩ := grow_spec gr
  have inj : Set.InjOn Ed.k (r.tab.toFinset : Set Ed) := fun a ha b hb h => List.inj_on_of_nodup_map nt (by simpa using ha) (by simpa using hb) h
  set G : ℕ → ℝ := fun k => ((chg r k : ℝ) + r.z) * xc c Y ψ (key k) with hG
  have right : (D.map G).sum = ∑ e ∈ r.tab.toFinset, (((e.b : ℝ) + r.z) + ((e.b' : ℝ) + r.z)) * xc c Y ψ e.k := by
    rw [← List.sum_toFinset G nd]
    have z0 (k : ℕ) (hk : key k ∉ r.tab.map Ed.k) : G k = 0 := by
      have a : ∀ f ∈ r.tab, f.k ≠ key k := fun f hf h => hk (List.mem_map.mpr ⟨f, hf, h⟩)
      have b : find r (key k) = ⟨key k, r.p0, -r.z, -r.z⟩ := by
        rcases find_spec nt (key k) with ⟨h1, h2⟩ | h
        · exact absurd h2 (a _ h1)
        · exact h.1
      have : chg r k = -r.z := by
        rw [chg_eq]
        rw [key_eq] at b
        split_ifs at b ⊢ <;> rw [b]
      rw [hG]; dsimp only; rw [this]; push_cast; ring
    rw [← sum_filter_add_sum_filter_not D.toFinset (fun k => key k ∈ r.tab.map Ed.k), sum_eq_zero (s := D.toFinset.filter fun k => ¬ _) fun k hk => z0 k (mem_filter.mp hk).2, add_zero,
      ← sum_fiberwise_of_maps_to (t := (r.tab.map Ed.k).toFinset) (g := key) fun k hk => List.mem_toFinset.mpr (mem_filter.mp hk).2, List.sum_toFinset _ nt, List.map_map,
      List.sum_toFinset _ (List.Nodup.of_map _ nt)]
    congr 1
    refine List.map_congr_left fun e he => ?_
    have ek := (ev e he).2
    have fe := find_of nt he
    have ne : e.k ≠ e.k ^^^ 65 := fun h => by have := even_xor (c := e.k); rw [← h, ek] at this; simp at this
    have s : (D.toFinset.filter fun k => key k ∈ r.tab.map Ed.k).filter (fun k => key k = e.k) = ({e.k, e.k ^^^ 65} : Finset ℕ) := by
      ext k
      simp only [mem_filter, List.mem_toFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, h3⟩; have := of_key k; rw [h3] at this; exact this
      · rintro (h | h)
        · have : key k = e.k := by rw [h, key_of ek]
          exact ⟨⟨h ▸ (cl e he).1, by rw [this]; exact List.mem_map.mpr ⟨e, he, rfl⟩⟩, this⟩
        · have : key k = e.k := by rw [h, key_xor, key_of ek]
          exact ⟨⟨h ▸ (cl e he).2, by rw [this]; exact List.mem_map.mpr ⟨e, he, rfl⟩⟩, this⟩
    have g1 : G e.k = ((e.b : ℝ) + r.z) * xc c Y ψ e.k := by
      rw [hG]; dsimp only; rw [key_of ek, chg_eq, if_pos ek, fe]
    have g2 : G (e.k ^^^ 65) = ((e.b' : ℝ) + r.z) * xc c Y ψ e.k := by
      rw [hG]; dsimp only; rw [key_xor, key_of ek, chg_eq, if_neg (by rw [even_xor, ek]; simp), xor_xor65, fe]
    show ∑ k ∈ (D.toFinset.filter fun k => key k ∈ r.tab.map Ed.k).filter (fun k => key k = e.k), G k = _
    rw [s, sum_pair ne, g1, g2]; ring
  have left : (l.map fun e => (e.2 : ℝ) * xc c Y ψ e.1).sum = ∑ e ∈ r.tab.toFinset, (load l e.k : ℝ) * xc c Y ψ e.k := by
    have lk' : ∀ e ∈ l, ∃ i ∈ r.tab.toFinset, i.k = e.1 := fun e he => by
      obtain ⟨t, ht, h⟩ := lk e he
      exact ⟨t, List.mem_toFinset.mpr ht, h⟩
    rw [load_sum r.tab.toFinset Ed.k (fun e => xc c Y ψ e.k) inj l lk']
    congr 1
    refine List.map_congr_left fun e he => ?_
    obtain ⟨i, hi, h⟩ := lk' e he
    have : r.tab.toFinset.filter (fun j => j.k = e.1) = {i} := by
      ext j; rw [mem_filter, mem_singleton]
      exact ⟨fun k => inj (by simpa using k.1) (by simpa using hi) (k.2.trans h.symm), fun k => by rw [k]; exact ⟨hi, h⟩⟩
    rw [this, sum_singleton, h]
  rw [left, right]
  refine sum_le_sum fun e he => mul_le_mul_of_nonneg_right ?_ (x0 e (List.mem_toFinset.mp he))
  have b := bl e (List.mem_toFinset.mp he)
  exact_mod_cast b

end Lines.Forbid.Rim
end
