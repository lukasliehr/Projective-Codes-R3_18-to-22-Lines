import Lines.ForbidFC

/-! # Small forbidden maps: the fast test proves the table, for all classes of a family

`rowsF_sound`: rows that pass `rowsF` (`Lines/ForbidFK.lean`) for a family of classes prove that the small maps of the table do not occur in the hull of antipodal points with the degrees of any class of the family. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Lines.Gen
open Tammes.CertK.Blk (Bk)
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {p : Pat} {ψ : ℕ → Fin N} {ds : List (ℕ × ℕ)}

/-- the known degrees of the small map need room in the class -/
theorem ndg_le (E : Embeds T τ p ψ) (H : IsHullA τ T c Y R g) (C : Cls T ds) (lb : ∀ q ∈ p.degs, 1 ≤ nc p.faces (q.1 / 2)) (nd : (p.degs.map fun q => q.1 / 2).Nodup) {d q : ℕ} (dq : (d, q) ∈ ds) : ndg p.degs d ≤ q := by
  set hs : Finset ℕ := ((p.degs.filter fun q => Nat.beq q.2 d).map fun q => q.1 / 2).toFinset with hhs
  have c1 : hs.card = ndg p.degs d := by
    rw [hhs, List.toFinset_card_of_nodup (nd.sublist (List.Sublist.map _ List.filter_sublist)), List.length_map, ← List.countP_eq_length_filter]; rfl
  have fact (h : ℕ) (hh : h ∈ hs) (b : ℕ) (hb : b < 2) : Lab p (2 * h + b) ∧ (T.nbr (ψ (2 * h + b))).card = d := by
    have l : Lab p (2 * h) ∧ (T.nbr (ψ (2 * h))).card = d := by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
      obtain ⟨hq, qd⟩ := List.mem_filter.mp hq
      have l := (lab_of (lb q hq)).1
      refine ⟨l, ?_⟩
      rw [(deg_half E H l (b := q.1) (by omega)).1, E.deg q hq]; exact Nat.beq_eq.mp qd
    have k := deg_half E H l.1 (b := 2 * h + b) (by omega)
    exact ⟨k.2, k.1 ▸ l.2⟩
  have k : (hs ×ˢ range 2).card ≤ (univ.filter fun v => (T.nbr v).card = d).card :=
    card_le_card_of_injOn (fun x => ψ (2 * x.1 + x.2)) (fun x hx => by
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hx)
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (fact _ h1 _ (mem_range.mp h2)).2⟩)) fun x hx y hy h => by
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hx)
      obtain ⟨k1, k2⟩ := mem_product.mp (mem_coe.mp hy)
      have h2 := mem_range.mp h2
      have k2 := mem_range.mp k2
      have := E.inj _ _ (fact _ h1 _ h2).1 (fact _ k1 _ k2).1 h
      exact Prod.ext (by omega) (by omega)
  rw [card_product, card_range, c1, C.num _ dq] at k
  dsimp only at k; omega

variable {B : Bk} {tr : Tr} {pr : Rows.Sparse.Prices} {lo hi : ℕ} {I k : ℕ} {Ds : List Dg}
theorem nc_dig {r wf : ℕ} (hr : r ≤ 80) (v : ℕ) : dig 8 255 (0 + num 8 cv (fun _ => 1) (crns (facesK r wf))) v = nc (facesK r wf) v := by
  rw [zero_add, show (255 : ℕ) = 2 ^ 8 - 1 from rfl, dig_num, at_one]; · rfl
  intro j
  rw [at_one]
  exact lt_of_le_of_lt List.countP_le_length (by rw [crns_len, facesK_len]; omega)
theorem ndg_dig {D : List (ℕ × ℕ)} (h : D.length < 256) (d : ℕ) : dig 8 255 (0 + num 8 (fun q : ℕ × ℕ => q.2) (fun _ => 1) D) d = ndg D d := by
  rw [zero_add, show (255 : ℕ) = 2 ^ 8 - 1 from rfl, dig_num, at_one]; · rfl
  intro k
  rw [at_one]
  exact lt_of_le_of_lt List.countP_le_length h
/-- the known degrees belong to different vertices of the small map -/
theorem rF3_deg {l h : ℕ} {r n g np ns z p0 cw wd gd Wm V We Wp Ws wf : ℕ} (hr : r ≤ 80) (hgd : gd < 256) (h : rF3 B pr l h I Ds r n g np ns z p0 cw wd gd Wm V We Wp Ws wf = true) :
    (∀ q ∈ degsK gd wd, 1 ≤ nc (facesK r wf) (q.1 / 2)) ∧ ((degsK gd wd).map fun q => q.1 / 2).Nodup := by
  unfold rF3 at h
  obtain ⟨-, -, -, M, -, h⟩ := lpF_ok h
  obtain ⟨-, h⟩ := and2_iff.mp h
  obtain ⟨G1, G2, -, -⟩ := lpG_ok h
  refine ⟨fun q hq => ?_, G2⟩
  exact nc_dig hr _ ▸ (G1 q hq).2

theorem m8 (x : ℕ) : Nat.land x 255 < 256 := by rw [mask255]; exact Nat.mod_lt _ (by decide)
theorem two42 (x : ℕ) : Nat.land x 4398046511103 < 4398046511104 := by rw [mask42]; exact Nat.mod_lt _ (by norm_num)
/-- **One fast row excludes the small map for every class of the family.** -/
theorem rowF_sound (K : Case c N [B] pr lo hi) (lh : lo ≤ hi) (Fm : Fam I k Ds) (ht : Trs tr Ds) (H : IsHullA τ T c Y R g) (sep : Sep c Y) {j : ℕ} (hj : j < k) (C : Cls T (dsF Ds j)) {e w W : ℕ} (co : comF B tr e = true)
    (ok : rowF B pr (lo * 10000000000) (hi * 10000000000) I Ds e w W = true) : None T τ (patK w) := by
  unfold rowF rF0 at ok
  obtain ⟨-, ok⟩ := and2_iff.mp ok
  obtain ⟨r8, ok⟩ := and2_iff.mp ok
  have r8 := ble_iff.mp r8
  unfold rF1 rF2 at ok
  have g8 : Nat.land (Nat.shiftRight w 8) 255 < 256 := by rw [mask255]; exact Nat.mod_lt _ (by decide)
  have pw : patK w = ⟨facesK (Nat.land w 255) (Nat.shiftRight w 24), degsK (Nat.land (Nat.shiftRight w 8) 255) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 (Nat.land w 255))))⟩ := by
    rw [mask255, mask255]; rfl
  have dg := rF3_deg r8 g8 ok
  rw [pw]
  by_cases en : ∀ e ∈ Ds, ndg (degsK (Nat.land (Nat.shiftRight w 8) 255) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 (Nat.land w 255))))) e.d ≤ qf e.A j
  · have one := rF3_ok lh Fm r8 g8 (m8 _) (two42 _) ok hj en
    obtain ⟨n, s, d, good⟩ := K.good
    exact rowOK_sound good K.lo K.hi H sep K.c0 K.c1 K.c2 (K.len H sep) C (comF_ok Fm ht co hj) one
  · push Not at en
    obtain ⟨q, hq, lt⟩ := en
    intro ψ E
    exact absurd (ndg_le E H C dg.1 dg.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)) (not_le.mpr lt)

theorem comsF_ok {b E : ℕ} : ∀ {m : ℕ}, comsF B tr b E m = true → ∀ i < m, comF B tr (dig b (Nat.sub (Nat.pow 2 b) 1) E i) = true
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | m + 1, h, i, hi => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with q | rfl
    · exact comsF_ok h2 i q
    · exact h1
theorem eF_eq (I N : ℕ) : ∀ (Ds : List Dg) (E : ℕ), eF I N Ds E = eS I N Ds E
  | [], _ => rfl
  | e :: l, E => eF_eq I N l (Nat.land E (e.A + I * (b127 - dig 8 255 N e.d)))
/-- the numbers of the degrees exclude the small map for every class -/
theorem exF_sound (Fm : Fam I k Ds) (H : IsHullA τ T c Y R g) {j : ℕ} (hj : j < k) (C : Cls T (dsF Ds j)) {w : ℕ} (ok : exF I Ds w = true) : None T τ (patK w) := by
  unfold exF exF1 at ok
  obtain ⟨r8, ok⟩ := and2_iff.mp ok
  have r8 := ble_iff.mp r8
  have pw : patK w = ⟨facesK (Nat.land w 255) (Nat.shiftRight w 24), degsK (Nat.land (Nat.shiftRight w 8) 255) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 (Nat.land w 255))))⟩ := by
    rw [mask255, mask255]; rfl
  obtain ⟨-, -, -, M, -, ok⟩ := lpF_ok ok
  obtain ⟨G1, G2, -, ok⟩ := lpG_ok ok
  rw [pw]
  intro ψ E
  have lb (q : ℕ × ℕ) (hq : q ∈ degsK (Nat.land (Nat.shiftRight w 8) 255) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 (Nat.land w 255))))) : 1 ≤ nc (facesK (Nat.land w 255) (Nat.shiftRight w 24)) (q.1 / 2) := nc_dig r8 _ ▸ (G1 q hq).2
  have dl : (degsK (Nat.land (Nat.shiftRight w 8) 255) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 (Nat.land w 255))))).length < 256 := by rw [degsK_len]; exact m8 _
  generalize degsK (Nat.land (Nat.shiftRight w 8) 255) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 (Nat.land w 255)))) = D at *
  have b := Fm.bit (N := 0 + num 8 (fun q : ℕ × ℕ => q.2) (fun _ => 1) D) hj (fun e he => ?_) (start_bit Fm.one hj)
  · rw [← eF_eq, beq_iff.mp ok, Nat.zero_testBit] at b
    exact Bool.noConfusion b
  · rw [ndg_dig dl]; exact ndg_le E H C lb G2 (List.mem_map.mpr ⟨e, he, rfl⟩)
/-- **A list of fast rows**: the small maps with the numbers `a, a + 1, …` do not occur, for every class of the family. -/
theorem rowsF_sound (K : Case c N [B] pr lo hi) (lh : lo ≤ hi) (Fm : famOK I k Ds = true) (ht : Trs tr Ds) (H : IsHullA τ T c Y R g) (sep : Sep c Y) {j : ℕ} (hj : j < k) (C : Cls T (dsF Ds j)) {b E m PT : ℕ} (co : comsF B tr b E m = true) :
    ∀ {Ws : List ℕ} {a : ℕ}, rowsF B pr (lo * 10000000000) (hi * 10000000000) I Ds b E m PT Ws a = true → Part T τ PT a (a + Ws.length)
  | [], a, _ => fun i h h' => absurd h' (by simpa using h)
  | W :: Ws, a, ok => by
    obtain ⟨h1, ok⟩ := and2_iff.mp ok
    have rest := rowsF_sound K lh Fm ht H sep hj C co ok
    have one : None T τ (patK (codeK PT a)) := by
      unfold oneF at h1
      rw [brec] at h1
      split_ifs at h1
      · exact exF_sound (famOK_ok Fm) H hj C h1
      · obtain ⟨h1, h2⟩ := and2_iff.mp h1
        exact rowF_sound K lh (famOK_ok Fm) ht H sep hj C (comsF_ok co _ (blt_iff.mp h1)) h2
    intro i h h'
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact one
    · exact rest i h (by rw [List.length_cons] at h'; show i < a + 1 + _; omega)
end Lines.Forbid
end
#print axioms Lines.Forbid.rowsF_sound
