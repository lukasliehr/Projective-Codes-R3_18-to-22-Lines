import Lines.RimTile

/-! # The rim layer: the test of a row is correct

`rimOK_sound`: a row that passes `rimOK` (`Lines/ForbidRimK.lean`) proves that the pattern does not occur in the hull of antipodal points with the given degrees. The hypotheses are those of `rowOK_sound`. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid.Rim
open Tammes Hull27 Hull27.Atlas Star Lines.Gen
open Tammes.CertK.Blk (Bk)
variable {N n : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {p : Pat} {ψ : ℕ → Fin N} {r : Rw} {ds : List (ℕ × ℕ)} {a b : ℕ}

/-! ### The number of marked corners in the test -/
theorem mem_nums {g m k : ℕ} (h1 : k ≤ 2 * g) (h2 : k ≤ m) (h3 : min m (if g = 0 then 0 else g + 1) ≤ k) : k ∈ nums g m := by
  unfold nums
  rw [List.mem_filter, List.mem_range]
  refine ⟨by omega, ?_⟩
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
  refine ⟨h2, ?_⟩
  by_cases z : g = 0
  · subst z; rw [if_pos rfl] at h3; exact h3
  · rw [if_neg z] at h3
    rw [show Nat.beq g 0 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact z]; exact h3

theorem foldr_low {α : Type*} (f : α → ℤ) (l : List α) (z : ℤ) : l.foldr (fun n v => min (f n) v) z ≤ z := by
  induction l with
  | nil => exact le_refl _
  | cons b l ih => rw [List.foldr_cons]; exact (min_le_right _ _).trans ih
theorem foldr_min {α : Type*} (f : α → ℤ) (l : List α) (z : ℤ) {a : α} (h : a ∈ l) : l.foldr (fun n v => min (f n) v) z ≤ f a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem low2_le {lo hi : ℤ} {i k : ℕ} {e : Cl} (he : e ∈ r.cls) (h : may p r.toRow i e = true) (hk : k ∈ nums (gaps r p.faces i) (e.d - nc p.faces i)) : low2 lo hi p r i ≤ cor2 lo hi r p.faces i e k := by
  unfold low2
  generalize r.cls = l at he
  induction l with
  | nil => simp at he
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp he with rfl | he
    · rw [h, cond_true]; exact foldr_min (fun n => cor2 lo hi r p.faces i e n) _ _ hk
    · by_cases m : may p r.toRow i a = true
      · rw [m, cond_true]; exact (foldr_low (fun n => cor2 lo hi r p.faces i a n) _ _).trans (ih he)
      · rw [Bool.eq_false_iff.mpr m, cond_false]; exact ih he

/-! ### The corners at a vertex -/
theorem mk_not {K : Fin N → Fin N → Prop} (r : T.Regular) (w : Whole T K) {x u : Fin N} (e : T.edge x u) (m : Mk T K x u) : ¬ K x u := by
  rcases m with m | m
  · exact m.1
  · exact fun k => m.1 ((w.iff r u (r.corner e)).mpr k)

variable (T p ψ r R g) in
/-- what the known and the marked corners at `v` change -/
def chv (v : Fin N) : ℝ :=
  ∑ x ∈ T.nbr v, (((cw T p ψ r x v : ℝ) - (ce r.toRow (T.nbr v).card).w) * IsHull.crn T R g v x + (((ce r.toRow (T.nbr v).card).P : ℝ) / 65536 - cpay T p ψ r x v))

variable (X : Cx T τ c Y R g p ψ r ds)
include X

theorem Cx.chv_lab (ha : Lab p a) : chv T R g p ψ r (ψ a) =
    ((nc p.faces (a / 2) + (ma T (Kd p ψ) (ψ a)).card : ℕ) : ℝ) * (((ce r.toRow (T.nbr (ψ a)).card).P : ℝ) / 65536) +
      ((wt r.toRow a : ℝ) - (ce r.toRow (T.nbr (ψ a)).card).w) * ∑ x ∈ kn T (Kd p ψ) (ψ a) ∪ ma T (Kd p ψ) (ψ a), IsHull.crn T R g (ψ a) x - (ma T (Kd p ψ) (ψ a)).card * ((rc r a : ℝ) / 65536) := by
  have sub : kn T (Kd p ψ) (ψ a) ∪ ma T (Kd p ψ) (ψ a) ⊆ T.nbr (ψ a) := union_subset (filter_subset _ _) (filter_subset _ _)
  have dj : Disjoint (kn T (Kd p ψ) (ψ a)) (ma T (Kd p ψ) (ψ a)) := disjoint_left.mpr fun x h k => by
    have k := mem_filter.mp k
    exact mk_not X.H.reg X.whole (X.H.reg.rev (mem_nbr.mp k.1)) k.2 (mem_filter.mp h).2
  unfold chv
  obtain ⟨e, he⟩ : ∃ e, e = ce r.toRow (T.nbr (ψ a)).card := ⟨_, rfl⟩
  rw [← he]
  rw [← sum_subset sub fun x hx nx => ?_, sum_union dj, sum_union dj]
  · have a1 : ∑ x ∈ kn T (Kd p ψ) (ψ a), (((cw T p ψ r x (ψ a) : ℝ) - e.w) * IsHull.crn T R g (ψ a) x + ((e.P : ℝ) / 65536 - cpay T p ψ r x (ψ a))) =
        (kn T (Kd p ψ) (ψ a)).card * ((e.P : ℝ) / 65536) + ((wt r.toRow a : ℝ) - e.w) * ∑ x ∈ kn T (Kd p ψ) (ψ a), IsHull.crn T R g (ψ a) x := by
      refine (sum_congr rfl (g := fun x => (e.P : ℝ) / 65536 + ((wt r.toRow a : ℝ) - e.w) * IsHull.crn T R g (ψ a) x) fun x hx => ?_).trans (by rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum])
      have k := (mem_filter.mp hx).2
      rw [X.cw_lab ha (.inl k), show cpay T p ψ r x (ψ a) = 0 by unfold cpay; rw [if_pos k]]; ring
    have a2 : ∑ x ∈ ma T (Kd p ψ) (ψ a), (((cw T p ψ r x (ψ a) : ℝ) - e.w) * IsHull.crn T R g (ψ a) x + ((e.P : ℝ) / 65536 - cpay T p ψ r x (ψ a))) =
        (ma T (Kd p ψ) (ψ a)).card * ((e.P : ℝ) / 65536) + ((wt r.toRow a : ℝ) - e.w) * ∑ x ∈ ma T (Kd p ψ) (ψ a), IsHull.crn T R g (ψ a) x - (ma T (Kd p ψ) (ψ a)).card * ((rc r a : ℝ) / 65536) := by
      refine (sum_congr rfl (g := fun x => (e.P : ℝ) / 65536 + ((wt r.toRow a : ℝ) - e.w) * IsHull.crn T R g (ψ a) x - (rc r a : ℝ) / 65536) fun x hx => ?_).trans
        (by rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum])
      have h := mem_filter.mp hx
      rw [X.cw_lab ha (.inr h.2), X.cpay_lab ha (mk_not X.H.reg X.whole (X.H.reg.rev (mem_nbr.mp h.1)) h.2) h.2]; ring
    rw [a1, a2, ← X.kn_card ha]; push_cast; ring
  · rw [mem_union, not_or] at nx
    have k1 : ¬ Kd p ψ x (ψ a) := fun k => nx.1 (mem_filter.mpr ⟨hx, k⟩)
    have k2 : ¬ Mk T (Kd p ψ) x (ψ a) := fun k => nx.2 (mem_filter.mpr ⟨hx, k⟩)
    rw [cw_free k1 k2, cpay_free k1 k2, ← he]; ring

/-- a vertex without label has no known and no marked corner -/
theorem Cx.chv_out {v : Fin N} (h : ∀ a, Lab p a → ψ a ≠ v) : chv T R g p ψ r v = 0 := by
  have k0 {x : Fin N} (k : Kd p ψ x v) : False := by obtain ⟨a, b, q, -, e⟩ := k; exact h b q.lab.2 e
  have k1 {x : Fin N} (k : Kd p ψ v x) : False := by obtain ⟨a, b, q, e, -⟩ := k; exact h a q.lab.1 e
  unfold chv
  refine sum_eq_zero fun x hx => ?_
  have e := X.H.reg.rev (mem_nbr.mp hx)
  have m : ¬ Mk T (Kd p ψ) x v := by
    rintro (m | m)
    · exact k1 m.2
    · exact k0 m.2
  rw [cw_free (fun k => k0 k) m, cpay_free (fun k => k0 k) m, sub_self, sub_self, zero_mul, add_zero]

theorem Cx.vert {lo hi : ℤ} (bounds : ∀ v u, T.edge v u → (lo : ℝ) / 65536 ≤ IsHull.crn T R g v u ∧ IsHull.crn T R g v u ≤ (hi : ℝ) / 65536) (ha : Lab p a) :
    (low2 lo hi p r (a / 2) : ℝ) ≤ scale * chv T R g p ψ r (ψ a) := by
  obtain ⟨m1, m2, m3⟩ := X.may ha
  obtain ⟨c1, c2, c3⟩ := ma_card X.H.reg X.whole (ψ a)
  have kc := X.kn_card ha
  have gc := X.gaps_eq ha
  have ev := X.chv_lab ha
  have sub : kn T (Kd p ψ) (ψ a) ∪ ma T (Kd p ψ) (ψ a) ⊆ T.nbr (ψ a) := union_subset (filter_subset _ _) (filter_subset _ _)
  have dj : Disjoint (kn T (Kd p ψ) (ψ a)) (ma T (Kd p ψ) (ψ a)) := disjoint_left.mpr fun x h k => by
    have k := mem_filter.mp k
    exact mk_not X.H.reg X.whole (X.H.reg.rev (mem_nbr.mp k.1)) k.2 (mem_filter.mp h).2
  have h1 := low2_le (lo := lo) (hi := hi) (k := (ma T (Kd p ψ) (ψ a)).card) m1 m3 (mem_nums (by rw [gc]; exact c2) (by rw [m2, ← kc]; omega) (by rw [gc, m2, ← kc]; exact c3))
  have h2 := corr_le X.H.toIsHull (ψ a) _ sub (fun u hu => bounds _ u (mem_nbr.mp hu)) (r.s.getD (a / 2) 0) _ m2 (k := nc p.faces (a / 2) + (ma T (Kd p ψ) (ψ a)).card) (by rw [card_union_of_disjoint dj, kc])
  have h1 : (low2 lo hi p r (a / 2) : ℝ) ≤ (cor2 lo hi r p.faces (a / 2) (ce r.toRow (T.nbr (ψ a)).card) (ma T (Kd p ψ) (ψ a)).card : ℤ) := by exact_mod_cast h1
  have h3 : ((cor2 lo hi r p.faces (a / 2) (ce r.toRow (T.nbr (ψ a)).card) (ma T (Kd p ψ) (ψ a)).card : ℤ) : ℝ) =
      (corr lo hi (r.s.getD (a / 2) 0) (ce r.toRow (T.nbr (ψ a)).card) (nc p.faces (a / 2) + (ma T (Kd p ψ) (ψ a)).card) : ℝ) - (ma T (Kd p ψ) (ψ a)).card * (rc r a : ℝ) * 10000000000 := by
    show ((corr lo hi (r.s.getD (a / 2) 0) _ (nc p.faces (a / 2) + _) - ((ma T (Kd p ψ) (ψ a)).card : ℤ) * rc r a * 10000000000 : ℤ) : ℝ) = _
    push_cast; ring
  rw [h3] at h1
  have wr : wt r.toRow a = r.s.getD (a / 2) 0 := rfl
  rw [ev, wr, mul_sub]
  have s : scale * ((ma T (Kd p ψ) (ψ a)).card * ((rc r a : ℝ) / 65536)) = (ma T (Kd p ψ) (ψ a)).card * (rc r a : ℝ) * 10000000000 := by unfold scale; ring
  rw [s]; linarith only [h1, h2]

omit X in
theorem sum_two (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih]; ring

theorem Cx.verts {lo hi : ℤ} (bounds : ∀ v u, T.edge v u → (lo : ℝ) / 65536 ≤ IsHull.crn T R g v u ∧ IsHull.crn T R g v u ≤ (hi : ℝ) / 65536) :
    2 * (isum (fun i => low2 lo hi p r i) r.s.length : ℝ) ≤ scale * ∑ v, chv T R g p ψ r v := by
  have lb {a : ℕ} (h : a < 2 * r.s.length) : Lab p a := by
    obtain ⟨l1, l2⟩ := lab_of (X.hn (a / 2) (by omega))
    rcases Nat.mod_two_eq_zero_or_one a with e | e
    · rwa [show 2 * (a / 2) = a by omega] at l1
    · rwa [show 2 * (a / 2) + 1 = a by omega] at l2
  have all : ∑ v, chv T R g p ψ r v = ∑ i ∈ range r.s.length, (chv T R g p ψ r (ψ (2 * i)) + chv T R g p ψ r (ψ (2 * i + 1))) := by
    rw [← sum_two fun a => chv T R g p ψ r (ψ a), ← sum_subset (subset_univ ((range (2 * r.s.length)).image ψ)) fun v _ hv => X.chv_out fun a ha ea => hv ?_, sum_image fun a ha b hb e => ?_]
    · exact X.E.inj _ _ (lb (mem_range.mp ha)) (lb (mem_range.mp hb)) e
    · refine mem_image.mpr ⟨a, mem_range.mpr ?_, ea⟩
      obtain ⟨e, j, rfl⟩ := lab_iff.mp ha
      have := (X.F.lab_rng e j).2.1; omega
  rw [all, isum_eq, mul_sum]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := mem_range.mp hi
  have a := X.vert bounds (lb (show 2 * i < 2 * r.s.length by omega))
  have b := X.vert bounds (lb (show 2 * i + 1 < 2 * r.s.length by omega))
  rw [show 2 * i / 2 = i by omega] at a
  rw [show (2 * i + 1) / 2 = i by omega] at b
  linarith only [a, b]

/-- all corners -/
theorem Cx.split : ∑ u, ∑ x ∈ T.nbr u, (cw T p ψ r x u : ℝ) * IsHull.crn T R g u x - Star.ds T (cpay T p ψ r) =
    ∑ u, chv T R g p ψ r u + ∑ u, (2 * Real.pi * (ce r.toRow (T.nbr u).card).w - (T.nbr u).card * (((ce r.toRow (T.nbr u).card).P : ℝ) / 65536)) := by
  rw [← ds_rev X.H.reg (cpay T p ψ r)]
  unfold Star.ds
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  have e1 : ∑ x ∈ T.nbr u, ((ce r.toRow (T.nbr u).card).w : ℝ) * IsHull.crn T R g u x = (ce r.toRow (T.nbr u).card).w * (2 * Real.pi) := by rw [← mul_sum, X.H.toIsHull.crn_sum]
  have e2 : ∑ x ∈ T.nbr u, ((ce r.toRow (T.nbr u).card).P : ℝ) / 65536 = (T.nbr u).card * (((ce r.toRow (T.nbr u).card).P : ℝ) / 65536) := by rw [sum_const, nsmul_eq_mul]
  rw [mul_comm (2 * Real.pi), ← e1, ← e2, chv, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

/-! ### The payments -/
theorem Cx.ds_kpay (ln : p.faces.length = r.m.length) : Star.ds T (kpay p ψ r) = 2 * (r.m.sum : ℝ) / 65536 := by
  have k := ds_extend (T := T) (dart (tr p ψ)) (dart_inj X.E X.F) (fun e => (tri_all (tr_tri X.E X.H.map X.H.reg) e.1 e.2).a.edge) (fun e => ((r.m.getD e.1.1 0 : ℤ) : ℝ) / 65536 / 3) fun _ => 0
  have z : Star.ds T (fun _ _ => (0 : ℝ)) = 0 := by simp [Star.ds]
  rw [z, zero_add] at k
  refine Eq.trans k ?_
  have e : (r.m.sum : ℝ) = ∑ i : Fin p.faces.length, ((r.m.getD i 0 : ℤ) : ℝ) := by
    have k := Fin.sum_univ_fun_getElem r.m fun x : ℤ => (x : ℝ)
    rw [← Fin.sum_congr' _ ln] at k
    rw [show (r.m.sum : ℝ) = (r.m.map fun x : ℤ => (x : ℝ)).sum from map_list_sum (Int.castRingHom ℝ) r.m, ← k]
    exact sum_congr rfl fun i _ => by rw [List.getD_eq_getElem _ _ (ln ▸ i.2)]; rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, e, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, Fin.sum_univ_three]; dsimp only; ring

omit X in
theorem sum_filt {α : Type*} (P : α → Bool) (f : α → ℤ) (l : List α) : (((l.filter P).map f).sum : ℝ) = (l.map fun a => if P a = true then (f a : ℝ) else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    by_cases h : P a = true
    · rw [List.filter_cons_of_pos h, List.map_cons, List.sum_cons, if_pos h]; push_cast; rfl
    · rw [List.filter_cons_of_neg h, if_neg h, zero_add]

/-- the payment by the number of the dart -/
def pk (r : Rw) (k : ℕ) : ℤ := List.rec 0 (fun e _ ih => bif Nat.beq e.1 (key k) then e.2 else ih) r.pay

theorem Cx.ds_rpay : Star.ds T (rpay p ψ r) = 2 * (Rim.paid r p.faces : ℝ) / 65536 := by
  have k := X.ds_rim (fun x u => (pm r (ix p ψ x) (ix p ψ u) : ℝ) / 65536) (fun k => (pk r k : ℝ) / 65536) fun a b h => by
    obtain ⟨ha, hb, ne⟩ := h.rng X.F
    rw [ix_of X.E h.lab.1, ix_of X.E h.lab.2, pm_comm ha hb ne]; rfl
  refine Eq.trans k ?_
  unfold Rim.paid
  rw [sum_filt, mul_div_assoc]
  congr 1
  rw [show codes p.faces = (crns p.faces).map fun c => code c.1 c.2.1 from rfl, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨i, j, rfl⟩ := mem_crns.mp hq
  have h : PP p.faces (cr p.faces i j) (cr p.faces i (j + 1)) := ⟨(i, false), j, rfl, rfl⟩
  obtain ⟨ha, hb, ne⟩ := h.rng X.F
  have s : code (cr p.faces i j) (cr p.faces i (j + 1)) ^^^ 65 ∈ codes p.faces ↔ seen p.faces (cr p.faces i (j + 1)) (cr p.faces i j) = true := by rw [code_swap ha hb ne, PP_code X.F hb ha, seen_iff X.F hb ha]
  change (if code (cr p.faces i j) (cr p.faces i (j + 1)) ^^^ 65 ∈ codes p.faces then (0 : ℝ) else (pm r (cr p.faces i j) (cr p.faces i (j + 1)) : ℝ) / 65536) =
    (if (!seen p.faces (cr p.faces i (j + 1)) (cr p.faces i j)) = true then (pm r (cr p.faces i j) (cr p.faces i (j + 1)) : ℝ) else 0) * 65536⁻¹
  by_cases t : seen p.faces (cr p.faces i (j + 1)) (cr p.faces i j) = true
  · rw [if_pos (s.mpr t), if_neg (by rw [t]; simp), zero_mul]
  · rw [if_neg fun k => t (s.mp k), if_pos (by rw [Bool.eq_false_iff.mpr t]; rfl), div_eq_mul_inv]

/-! ### The charges -/
/-- the darts of the known triangles and their reverses, one of each pair of sheets -/
def both2 (F : Fs) : List ℕ := codes F ++ ((codes F).filter fun k => decide (k ^^^ 65 ∉ codes F)).map (· ^^^ 65)

omit X in
theorem both2_mem {F : Fs} {k : ℕ} (h : k ∈ codes F) : k ∈ both2 F ∧ k ^^^ 65 ∈ both2 F := by
  refine ⟨List.mem_append_left _ h, ?_⟩
  by_cases q : k ^^^ 65 ∈ codes F
  · exact List.mem_append_left _ q
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨h, decide_eq_true q⟩, rfl⟩)
omit X in
theorem both2_nd {F : Fs} (nd : (codes F).Nodup) : (both2 F).Nodup := by
  refine List.Nodup.append nd (List.Nodup.map (fun a b h => ?_) (nd.filter _)) fun k h1 h2 => ?_
  · have h : a ^^^ 65 = b ^^^ 65 := h
    rw [← xor_xor65 a, h, xor_xor65]
  · obtain ⟨q, hq, e⟩ := List.mem_map.mp h2
    have hq := of_decide_eq_true (List.mem_filter.mp hq).2
    exact hq (by rw [show q ^^^ 65 = k from e]; exact h1)

theorem Cx.ds_charge : Star.ds T (fun x u => (Bf p ψ r x u : ℝ) * Rows.ex c Y x u) =
    -(r.z : ℝ) * Star.ds T (Rows.ex c Y) + 2 * ((both2 p.faces).map fun k => ((chg r.toRow k : ℝ) + r.z) * xc c Y ψ (key k)).sum := by
  set G : Fin N → Fin N → ℝ := fun x u => ((chg r.toRow (code (ix p ψ x) (ix p ψ u)) : ℝ) + r.z) * Rows.ex c Y x u with hG
  set φ : ℕ → ℝ := fun k => ((chg r.toRow k : ℝ) + r.z) * xc c Y ψ (key k) with hφ
  have val {a b : ℕ} (la : Lab p a) (lb : Lab p b) : G (ψ a) (ψ b) = φ (code a b) := by
    rw [hG, hφ]; dsimp only
    rw [ix_of X.E la, ix_of X.E lb, ex_key X.E X.H.anti la lb (X.lt la) (X.lt lb)]
  have k1 := X.ds_known G φ fun a b h => val h.lab.1 h.lab.2
  have k2 := X.ds_rim G (fun k => φ (k ^^^ 65)) fun a b h => by
    obtain ⟨ha, hb, ne⟩ := h.rng X.F
    rw [code_swap ha hb ne]; exact val h.lab.2 h.lab.1
  have e : Star.ds T (fun x u => (Bf p ψ r x u : ℝ) * Rows.ex c Y x u) = Star.ds T fun x u => (-(r.z : ℝ) * Rows.ex c Y x u + if Kd p ψ x u then G x u else 0) + if Rm (Kd p ψ) x u then G x u else 0 := by
    refine ds_congr fun x u _ => ?_
    rw [hG]; dsimp only
    by_cases h : Kd p ψ x u
    · rw [if_pos h, if_neg fun k => k.1 h]; unfold Bf; rw [if_pos (.inl h)]; ring
    · by_cases h' : Kd p ψ u x
      · rw [if_neg h, if_pos ⟨h, h'⟩]; unfold Bf; rw [if_pos (.inr h')]; ring
      · rw [if_neg h, if_neg fun k => h' k.2, Bf_free h h']; push_cast; ring
  have s : ((both2 p.faces).map φ).sum = ((codes p.faces).map φ).sum + ((codes p.faces).map fun k => if k ^^^ 65 ∈ codes p.faces then 0 else φ (k ^^^ 65)).sum := by
    unfold both2
    rw [List.map_append, List.sum_append, List.map_map]
    congr 1
    generalize hF : codes p.faces = C
    have : ∀ l : List ℕ, ((l.filter fun k => decide (k ^^^ 65 ∉ C)).map (φ ∘ fun k => k ^^^ 65)).sum = (l.map fun k => if k ^^^ 65 ∈ C then 0 else φ (k ^^^ 65)).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ← ih]
        by_cases h : a ^^^ 65 ∈ C
        · rw [List.filter_cons_of_neg (by simpa using h), if_pos h, zero_add]
        · rw [List.filter_cons_of_pos (by simpa using h), if_neg h, List.map_cons, List.sum_cons]; rfl
    exact this C
  rw [e, ds_add, ds_add, ds_mul, k1, k2, s]; ring

theorem Cx.xc0 {e : Ed} (he : e ∈ r.tab) : 0 ≤ xc c Y ψ e.k := by
  obtain ⟨ev, -⟩ := grow_spec X.Q.gr
  obtain ⟨u, v, h, k⟩ : ∃ u v, PP p.faces u v ∧ key (code u v) = e.k := by
    rcases X.Q.seen e he with s | s <;> obtain ⟨u, v, h, k⟩ := mem_codes s <;> refine ⟨u, v, h, ?_⟩ <;> rw [k]
    · exact key_of (ev e he).2
    · rw [key_xor]; exact key_of (ev e he).2
  rw [← k, ex_key X.E X.H.anti h.lab.1 h.lab.2 (X.lt h.lab.1) (X.lt h.lab.2)]
  exact ex_nonneg X.H.toIsHull X.sep X.h1 (X.edge ⟨_, _, h, rfl, rfl⟩)
omit X

/-! ### All tests together -/
theorem shape2_iff {pr : Rows.Sparse.Prices} (h : shape2 pr ds p r = true) :
    r.cls.map (fun e => (e.d, e.q)) = ds ∧ Fine p.faces r.s.length ∧ (∀ i < r.s.length, 1 ≤ nc p.faces i) ∧ Ready p r.toRow ∧ 0 ≤ r.z ∧ nonneg r.p0 = true ∧
      r.path.all (pathOK pr) = true ∧ r.star.all (starOK pr p) = true ∧ (∀ e ∈ r.tab, nonneg e.p = true) ∧ (∀ k ∈ codes p.faces, ∃ t ∈ r.tab, t.k = key k) ∧
      (loads p r.toRow).all (fun e => r.tab.any fun t => Nat.beq t.k e.1) = true ∧ ∀ e ∈ r.tab, load (loads p r.toRow) e.k ≤ (e.b + r.z) + (e.b' + r.z) := by
  unfold shape2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, h12, h13, h14, h15⟩ := h
  refine ⟨h1, ⟨fun i j => ?_, (distinct_ok h6).1⟩, fun i hi => ?_, ⟨fun q hq => ?_, fun q hq => ?_, (distinct_ok h5).1, h9, fun e he => ?_⟩, h7, h8, h10, h11, fun e he => ?_, fun k hk => ?_, h14, fun e he => ?_⟩
  · have k := List.all_eq_true.mp h2 _ (mem_crns.mpr ⟨i, j, rfl⟩)
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq] at k
    exact ⟨k.1, k.2.1, k.2.2⟩
  · exact Nat.ble_eq.mp (List.all_eq_true.mp h3 i (List.mem_range.mpr hi))
  · have k := List.all_eq_true.mp h4 q hq
    simp only [Bool.and_eq_true, Nat.ble_eq] at k
    exact k.1
  · have k := List.all_eq_true.mp h4 q hq
    simp only [Bool.and_eq_true, Nat.ble_eq] at k
    exact k.2
  · have k := List.all_eq_true.mp h12 e he
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at k
    exact k.2
  · have k := List.all_eq_true.mp h12 e he
    rw [Bool.and_eq_true] at k
    exact k.1
  · obtain ⟨t, ht, k⟩ := List.any_eq_true.mp (List.all_eq_true.mp h13 k hk)
    exact ⟨t, ht, Nat.beq_eq.mp k⟩
  · exact of_decide_eq_true (List.all_eq_true.mp h15 e he)

/-- **A row that passes the test with rim layer excludes the pattern.** -/
theorem rimOK_sound {L : List Bk} {nT : ℕ} {sT dT : List ℕ} {pr : Rows.Sparse.Prices} {lo hi : ℤ} (good : CertK.Blk.Good c nT sT dT L) (hL : TileBound c (-1, 0, 0, 0) (-1, 0, 0, 0) (0, 0, 0, 0) (-lo))
    (hU : TileBound c (1, 0, 0, 0) (1, 0, 0, 0) (0, 0, 0, 0) hi) (H : IsHullA τ T c Y R g) (sep : Sep c Y) (h0 : 0 ≤ c) (hc : c < 1) (h2 : 1 ≤ 2 * c ^ 2) (B : Rows.Sparse.Bounds pr T c Y)
    (C : Cls T ds) (ms : miss L r.p0 r.z r.cls = true) (ok : rimOK L pr lo hi ds p r = true) : None T τ p := by
  intro ψ E
  unfold rimOK at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨sh, tot, kn, l1, l2⟩ := ok
  obtain ⟨eq, F, hn, Q, z0, p0, pth, str, cv, tk, lk, bl⟩ := shape2_iff sh
  have X : Cx T τ c Y R g p ψ r ds := ⟨E, F, H, sep, h0, hc, h2, C, Q, eq, tk, hn⟩
  have gr := grow_spec Q.gr
  have bounds (v u : Fin N) (e : T.edge v u) : (lo : ℝ) / 65536 ≤ IsHull.crn T R g v u ∧ IsHull.crn T R g v u ≤ (hi : ℝ) / 65536 := by
    have t := H.reg.corner (H.reg.rev e)
    have tw := H.toMetric.tile H.reg sep t
    have l := hL _ _ _ _ tw
    have h := hU _ _ _ _ tw
    rw [H.toIsHull.crn_tri t]
    simp [side] at l h
    constructor <;> linarith
  have pl (k : ℕ) : Pos (pol r.toRow k) := by
    unfold pol
    rcases find_spec gr.2 (key k) with ⟨h1, -⟩ | ⟨h, -⟩
    · exact nonneg_pos (cv _ h1)
    · rw [h]; exact nonneg_pos p0
  have J := priced H.toIsHull sep hc (cw T p ψ r) (Bf p ψ r) (Af p ψ r) (pay T p ψ r) (fun x u => by unfold Af; split_ifs; exacts [pl _, nonneg_pos p0]) X.Af_comm fun x u y t => X.paid good kn ms l1 l2 t
  have ln : p.faces.length = r.m.length := by
    unfold known at kn
    exact Nat.beq_eq.mp (Bool.and_eq_true _ _ ▸ kn).1
  have pp : Star.ds T (pay T p ψ r) = Star.ds T (cpay T p ψ r) + 2 * (paid r p.faces : ℝ) / 65536 + 2 * (r.m.sum : ℝ) / 65536 := by
    rw [← X.ds_rpay, ← X.ds_kpay ln, ← ds_add, ← ds_add]; rfl
  have S := X.split
  have A := base_le (r := r.toRow) eq C
  have P := X.verts bounds
  have D := B.budget
  have G1 := gain_le E F H sep h0 hc h2 B Q pth str lk
  have G2 := balance2 (both2_nd F.nd) Q.gr (fun e he => X.xc0 he) (fun e he => by
    rcases Q.seen e he with h | h
    · exact both2_mem h
    · have := both2_mem h; rw [xor_xor65] at this; exact this.symm) (fun e he => by
      obtain ⟨t, ht, k⟩ := List.any_eq_true.mp (List.all_eq_true.mp lk e he)
      exact ⟨t, ht, Nat.beq_eq.mp k⟩) bl
  rw [X.ds_charge, pp] at J
  have sc : 0 ≤ scale := by norm_num [scale]
  have J : ∑ v, chv T R g p ψ r v + ∑ u, (2 * Real.pi * (ce r.toRow (T.nbr u).card).w - (T.nbr u).card * (((ce r.toRow (T.nbr u).card).P : ℝ) / 65536)) +
      (-(r.z : ℝ) * Star.ds T (Rows.ex c Y) + 2 * ((both2 p.faces).map fun k => ((chg r.toRow k : ℝ) + r.z) * xc c Y ψ (key k)).sum) ≤ 2 * (paid r p.faces : ℝ) / 65536 + 2 * (r.m.sum : ℝ) / 65536 := by
    linarith only [J, S]
  have J := mul_le_mul_of_nonneg_left J sc
  have zr : (0 : ℝ) ≤ r.z := by exact_mod_cast z0
  have D : 1000000 * Star.ds T (Rows.ex c Y) ≤ 4 * (pr.budget : ℝ) := D
  have D := mul_le_mul_of_nonneg_left D zr
  have tot : (0 : ℝ) < (total2 pr lo hi p r : ℤ) := by exact_mod_cast tot
  unfold total2 at tot
  generalize r.m.sum = mm at tot J
  generalize paid r p.faces = m2 at tot J
  push_cast at tot
  generalize Star.ds T (Rows.ex c Y) = d1 at *
  generalize ((both2 p.faces).map fun k => ((chg r.toRow k : ℝ) + r.z) * xc c Y ψ (key k)).sum = d2 at *
  generalize ((loads p r.toRow).map fun e => (e.2 : ℝ) * xc c Y ψ e.1).sum = d3 at *
  have s1 : (scl : ℝ) = 10000000000 := by norm_num [scl]
  rw [s1] at tot
  have s2 : scale = 655360000000000 := by norm_num [scale]
  rw [s2] at J A P
  linarith only [J, A, P, D, G1, G2, tot]

end Lines.Forbid.Rim
end
#print axioms Lines.Forbid.Rim.rimOK_sound
