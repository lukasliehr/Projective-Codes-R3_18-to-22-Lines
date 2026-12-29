import Lines.ForbidF6
import Lines.ForbidPk

/-! # The fast test of a row is sound

`rowF_ok`: a row that passes `rowF` (`Lines/ForbidFK.lean`) passes `rowOK`. -/

noncomputable section
open Finset
namespace Lines.Forbid
open Lines.Gen (anti distinct)
open Tammes.CertK.Blk (Bk Sd)

/-- the row with these packed parts -/
def rowS (ds : List (ℕ × ℕ)) (r n g np ns z p0 cw Wm V We Wp Ws : ℕ) : Row :=
  ⟨clsS ds cw, polN p0, z, (tabN g We).map edN, (vN n V).map fun x : ℕ => (x : ℤ) - 32768, (mN r Wm).map fun x : ℕ => (x : ℤ) - 17179869184, (pathN np Wp).map ptS, (starN ns Ws).map srS⟩

theorem facesK_len : ∀ r W : ℕ, (facesK r W).length = r
  | 0, _ => rfl
  | r + 1, _ => by show (facesK r _).length + 1 = _; rw [facesK_len r]
theorem degsK_len : ∀ r W : ℕ, (degsK r W).length = r
  | 0, _ => rfl
  | r + 1, _ => by show (degsK r _).length + 1 = _; rw [degsK_len r]
theorem degsK_lt : ∀ {r W : ℕ}, ∀ q ∈ degsK r W, q.2 < 16
  | 0, _, _, h => absurd h List.not_mem_nil
  | r + 1, W, q, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.mod_lt _ (by decide)
    · exact degsK_lt q h
theorem tabN_len : ∀ r W : ℕ, (tabN r W).length = r
  | 0, _ => rfl
  | r + 1, _ => by show (tabN r _).length + 1 = _; rw [tabN_len r]
theorem crns_len (F : List (ℕ × ℕ × ℕ)) : (crns F).length = 3 * F.length := by
  induction F with
  | nil => rfl
  | cons f F ih => rw [crns_cons, List.length_cons, List.length_cons, List.length_cons, ih, List.length_cons]; ring
theorem num_ge (w : ℕ) {α : Type*} (f g : α → ℕ) : ∀ {l : List α} {a : α}, a ∈ l → g a * 2 ^ (w * f a) ≤ num w f g l
  | b :: l, a, h => by
    rw [num_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := num_ge w f g h; omega

/-- the known degree is a digit -/
theorem dgr_at (i : ℕ) : ∀ {G : List (ℕ × ℕ)}, (G.map fun q => q.1 / 2).Nodup → at_ (fun q : ℕ × ℕ => q.1 / 2) (fun q => q.2) G i = dgr G i
  | [], _ => rfl
  | q :: G, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have e : dgr (q :: G) i = bif Nat.beq (q.1 / 2) i then q.2 else dgr G i := rfl
    rw [at_cons, e, dgr_at i h.2]
    by_cases k : q.1 / 2 = i
    · rw [if_pos k, beq_iff.mpr k, cond_true]
      have z : dgr G i = 0 := by
        rw [← dgr_at i h.2]
        unfold at_
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact if_neg fun j => h.1 (List.mem_map.mpr ⟨a, ha, j.trans k.symm⟩)
      rw [z, add_zero]
    · have b : Nat.beq (q.1 / 2) i = false := by rw [Bool.eq_false_iff]; exact fun j => k (beq_iff.mp j)
      rw [if_neg k, b, cond_false, zero_add]
theorem dgr_lt {G : List (ℕ × ℕ)} (h : ∀ q ∈ G, q.2 < 16) (i : ℕ) : dgr G i < 16 := by
  induction G with
  | nil => show 0 < 16; decide
  | cons q G ih =>
    show (bif Nat.beq (Nat.div q.1 2) i then q.2 else dgr G i) < 16
    cases Nat.beq (Nat.div q.1 2) i
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    · exact h q List.mem_cons_self
theorem distinct_of : ∀ {l : List ℕ} {M : ℕ}, l.Nodup → (∀ c ∈ l, M.testBit c = false) → distinct M l = true
  | [], _, _, _ => rfl
  | c :: l, M, nd, h => by
    rw [List.nodup_cons] at nd
    show Tammes.FaceK.and2 (Nat.beq (Nat.land (Nat.shiftRight M c) 1) 0) (distinct (Nat.lor M (Nat.shiftLeft 1 c)) l) = true
    refine and2_iff.mpr ⟨?_, distinct_of nd.2 fun k hk => ?_⟩
    · rw [beq_iff, tb, h c List.mem_cons_self]; rfl
    · rw [shl, one_mul]
      show (M ||| 2 ^ c).testBit k = false
      rw [Nat.testBit_or, h k (List.mem_cons_of_mem _ hk), Bool.false_or, Nat.testBit_two_pow]
      exact decide_eq_false fun e => nd.1 (e ▸ hk)

/-! ### Multipliers -/
def castp (e : ℕ × ℕ) : ℕ × ℤ := (e.1, (e.2 : ℤ))
theorem load_cast (k : ℕ) : ∀ l : List (ℕ × ℕ), load (l.map castp) k = (at_ Prod.fst Prod.snd l k : ℤ)
  | [] => rfl
  | e :: l => by
    have h : load ((e :: l).map castp) k = bif Nat.beq e.1 k then (e.2 : ℤ) + load (l.map castp) k else load (l.map castp) k := rfl
    rw [h, load_cast k l, at_cons]
    by_cases c : e.1 = k
    · rw [beq_iff.mpr c, if_pos c, cond_true]; push_cast; rfl
    · rw [show Nat.beq e.1 k = false by rw [Bool.eq_false_iff]; exact fun j => c (beq_iff.mp j), if_neg c, cond_false, zero_add]
theorem ld_cast (m : ℕ) (l : List ℕ) : (ld m l).map castp = l.map fun k => (k, (m : ℤ)) := by unfold ld; rw [List.map_map]; rfl
theorem steps_key : ∀ {l : List ℕ} {a k : ℕ}, k ∈ steps a l → even k = true
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: l, a, k, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact key_even
    · exact steps_key h
theorem crn_rot {F : List (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ} (h : c ∈ crns F) : (c.2.1, c.2.2, c.1) ∈ crns F := by
  unfold crns at *
  rw [List.mem_flatMap] at *
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl <;> simp
theorem code_mem {F : List (ℕ × ℕ × ℕ)} {c : ℕ × ℕ × ℕ} (h : c ∈ crns F) : code c.1 c.2.1 ∈ codes F := List.mem_map.mpr ⟨c, h, rfl⟩
theorem star_key {F : List (ℕ × ℕ × ℕ)} {v d k : ℕ} (h : k ∈ star F v d) : ∃ c ∈ codes F, k = key c := by
  rw [star_eq] at h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  have hc := (List.mem_filter.mp hc).1
  unfold sk
  cases Nat.ble d 5
  · cases Nat.beq (Nat.land c.1 1) 0
    · exact ⟨_, code_mem hc, rfl⟩
    · exact ⟨_, code_mem (crn_rot (crn_rot hc)), rfl⟩
  · exact ⟨_, code_mem (crn_rot hc), rfl⟩

/-! ### The assembly -/
theorem isum_sum (f : ℕ → ℤ) (n : ℕ) : isum f n = ∑ i ∈ range n, f i := isum_eq f n
theorem sum_sub (c : ℤ) : ∀ l : List ℕ, (l.map fun x : ℕ => (x : ℤ) - c).sum = (l.sum : ℤ) - l.length * c
  | [] => by simp
  | a :: l => by rw [List.map_cons, List.sum_cons, sum_sub c l, List.sum_cons, List.length_cons]; push_cast; ring
theorem polN_pos (p : ℕ) : nonneg (polN p) = true := by
  unfold nonneg polN
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨decide_eq_true (Nat.cast_nonneg _), decide_eq_true (Nat.cast_nonneg _), decide_eq_true (Nat.cast_nonneg _)⟩

/-- the entry of a side of the pattern -/
theorem side_of {l : List ℕ} {o : ℕ} {M S p0 z V : ℕ} {R : Row} (hT : R.tab = l.map edN) (gr : grow o (l.map edN) = true) (ok : ∀ e ∈ l, EdOk M S p0 z e) {x y n : ℕ} (hx : x / 2 < n) (hy : y / 2 < n)
    (hs : ∀ a < n, R.s.getD a 0 = (dig 16 65535 V a : ℤ) - 32768) (h : at_ Prod.fst Prod.snd (l.flatMap sds) (code x y) ≠ 0) :
    (∃ e ∈ l, code x y = ek e ∨ code x y = ek e ^^^ 65) ∧ Sd1 R V (at_ Prod.fst Prod.snd (l.flatMap sds) (code x y)) x y := by
  have nd : (R.tab.map Ed.k).Nodup := by rw [hT]; exact (grow_spec gr).2
  have w1 : wt R x = (dig 16 65535 V (x / 2) : ℤ) - 32768 := hs _ hx
  have w2 : wt R y = (dig 16 65535 V (y / 2) : ℤ) - 32768 := hs _ hy
  rcases sds_at gr (code x y) with k | ⟨e, he, ⟨k, v⟩ | ⟨k, v⟩⟩
  · exact absurd k h
  all_goals
    have me : edN e ∈ R.tab := by rw [hT]; exact List.mem_map_of_mem he
    have f1 : find R (ek e) = edN e := find_of nd me
    have ev : even (ek e) = true := ((grow_spec gr).1 (edN e) (List.mem_map_of_mem he)).2
  · refine ⟨⟨e, he, .inl k⟩, ?_⟩
    have s : sd R x y = mk ((dig 16 65535 V (x / 2) : ℤ) - 32768 + ((dig 16 65535 V (y / 2) : ℤ) - 32768)) (polN (ep e)) ((ex e : ℤ) - 16384) := by
      unfold sd pol
      rw [chg_eq, k, ev, if_pos rfl, key_of ev, f1, w1, w2]; rfl
    unfold Sd1
    rw [v, s]
    exact ⟨sT_eq (ep_lt e) (ex_lt e), small_mk (ex_lt e) (ok e he).x1⟩
  · refine ⟨⟨e, he, .inr k⟩, ?_⟩
    have s : sd R x y = mk ((dig 16 65535 V (x / 2) : ℤ) - 32768 + ((dig 16 65535 V (y / 2) : ℤ) - 32768)) (polN (ep e)) ((ey e : ℤ) - 16384) := by
      unfold sd pol
      rw [chg_eq, k, even_xor, ev, if_neg (by decide), key_xor, key_of ev, xor_xor65, f1, w1, w2]; rfl
    unfold Sd1
    rw [v, s]
    exact ⟨sT_eq (ep_lt e) (ey_lt e), small_mk (ey_lt e) (ok e he).y1⟩

theorem vN_get (n V a : ℕ) (h : a < n) : ((vN n V).map fun x : ℕ => (x : ℤ) - 32768).getD a 0 = (dig 16 65535 V a : ℤ) - 32768 := by
  have l : a < ((vN n V).map fun x : ℕ => (x : ℤ) - 32768).length := by rw [List.length_map, vN_len]; exact h
  have l' : a < (vN n V).length := by rw [vN_len]; exact h
  rw [List.getD_eq_getElem _ _ l, List.getElem_map, ← vN_dig h, List.getD_eq_getElem _ _ l']

/-! ### The smallest value for the largest numbers -/
theorem lowT_mono {lo hi : ℤ} {t t' : Cl → Bool} {s : ℤ} {k : ℕ} {f g : Dg → ℕ} : ∀ {l : List Dg} {W : ℕ}, (∀ e ∈ l, f e ≤ g e) → (∀ d q q' w P, q ≤ q' → t' ⟨d, q, w, P⟩ = true → t ⟨d, q', w, P⟩ = true) →
    lowT lo hi t s k (clsS (l.map fun e => (e.d, g e)) W) ≤ lowT lo hi t' s k (clsS (l.map fun e => (e.d, f e)) W)
  | [], _, _, _ => le_rfl
  | e :: l, W, h, ht => by
    have i := lowT_mono (lo := lo) (hi := hi) (s := s) (k := k) (W := Nat.shiftRight W 56) (fun q hq => h q (List.mem_cons_of_mem _ hq)) ht
    have u := ht e.d (f e) (g e) ((Nat.land W 65535 : ℕ) - 32768) ((Nat.land (Nat.shiftRight W 16) 1099511627775 : ℕ) - 549755813888) (h e List.mem_cons_self)
    show (bif t ⟨e.d, g e, _, _⟩ then min (corr lo hi s ⟨e.d, g e, _, _⟩ k) (lowT lo hi t s k (clsS (l.map fun e => (e.d, g e)) (Nat.shiftRight W 56))) else lowT lo hi t s k (clsS (l.map fun e => (e.d, g e)) (Nat.shiftRight W 56))) ≤
      bif t' ⟨e.d, f e, _, _⟩ then min (corr lo hi s ⟨e.d, f e, _, _⟩ k) (lowT lo hi t' s k (clsS (l.map fun e => (e.d, f e)) (Nat.shiftRight W 56))) else lowT lo hi t' s k (clsS (l.map fun e => (e.d, f e)) (Nat.shiftRight W 56))
    cases c' : t' ⟨e.d, f e, (Nat.land W 65535 : ℕ) - 32768, (Nat.land (Nat.shiftRight W 16) 1099511627775 : ℕ) - 549755813888⟩ with
    | true => rw [u c', cond_true, cond_true]; exact min_le_min le_rfl i
    | false =>
      rw [cond_false]
      cases t ⟨e.d, g e, (Nat.land W 65535 : ℕ) - 32768, (Nat.land (Nat.shiftRight W 16) 1099511627775 : ℕ) - 549755813888⟩
      · exact i
      · exact (min_le_right _ _).trans i
theorem low_mono {lo hi : ℤ} {p : Pat} {R R' : Row} {f g : Dg → ℕ} {l : List Dg} {W : ℕ} (h : ∀ e ∈ l, f e ≤ g e) (h1 : R.cls = clsS (l.map fun e => (e.d, g e)) W) (h2 : R'.cls = clsS (l.map fun e => (e.d, f e)) W) (hs : R.s = R'.s)
    (ht : R.tab = R'.tab) (i : ℕ) : low lo hi p R i ≤ low lo hi p R' i := by
  have e (R : Row) : low lo hi p R i = lowT lo hi (may p R i) (R.s.getD i 0) (nc p.faces i) R.cls := rfl
  rw [e, e, h1, h2, hs]
  refine lowT_mono h fun d q q' w P hq k => ?_
  have n : nb R i = nb R' i := by unfold nb; rw [ht]
  unfold may at k ⊢
  rw [n]
  cases b : Nat.beq (dgr p.degs i) 0 with
  | false => rw [b, cond_false] at k; exact k
  | true =>
    rw [b, cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at k
    rw [cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    exact ⟨k.1, lt_of_lt_of_le k.2 hq⟩

theorem tot_eq (bu r n z G U X0 I X Y E U1 V1 : ℕ) : tot bu r n z G U X0 (tt I X Y E U1 V1) = tt I X Y E U1 V1 (X0 + (G * 655360000 + r * 171798691840000000000)) (n * 1237940039285380274899124224 + (2 * z * bu * 655360000 + U * 10000000000)) := rfl
/-- the total -/
theorem total_pos {pr : Rows.Sparse.Prices} {lo hi : ℤ} {p : Pat} {R R0 : Row} {n r z X U G x y B a b : ℕ} (hx : (x : ℤ) - y = base R.cls) (hn : R.s.length = n) (hz : R.z = z) (hX : (X : ℤ) ≤ (0 : ℕ) + ∑ j ∈ range n, (low lo hi p R0 (0 + j) + B))
    (lm : ∀ i, low lo hi p R0 i ≤ low lo hi p R i) (hG : gain pr p R = G) (hm : R.m.sum = (U : ℤ) - r * a) (hb : b = a * 10000000000)
    (h : y + (n * B + (2 * z * pr.budget * 655360000 + U * 10000000000)) < x + (X + (G * 655360000 + r * b))) : 0 < total pr lo hi p R := by
  unfold total
  rw [isum_sum, hn, hG, hz, hm, ← hx]
  have k : ∑ j ∈ range n, (low lo hi p R0 (0 + j) + (B : ℤ)) ≤ ∑ j ∈ range n, low lo hi p R j + n * B := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    refine Int.add_le_add_right (sum_le_sum fun j _ => ?_) _
    rw [zero_add]; exact lm j
  have h : (y : ℤ) + (n * B + (2 * z * pr.budget * 655360000 + U * 10000000000)) < x + (X + (G * 655360000 + r * b)) := by exact_mod_cast h
  rw [hb] at h
  unfold scl
  push_cast at h hX ⊢
  linarith only [h, hX, k]

set_option maxHeartbeats 1000000 in
theorem rF3_ok {B : Bk} {pr : Rows.Sparse.Prices} {lo hi : ℕ} (lh : lo ≤ hi) {I k : ℕ} {Ds : List Dg} (Fm : Fam I k Ds) {r n g np ns z p0 cw wd gd Wm V We Wp Ws wf : ℕ} (hr : r ≤ 80) (hgd : gd < 256) (hg : g < 256) (hp0 : p0 < 4398046511104)
    (h : rF3 B pr (lo * 10000000000) (hi * 10000000000) I Ds r n g np ns z p0 cw wd gd Wm V We Wp Ws wf = true) {c : ℕ} (hc : c < k) (en : ∀ e ∈ Ds, ndg (degsK gd wd) e.d ≤ qf e.A c) :
    rowOK [B] pr lo hi (dsF Ds c) ⟨facesK r wf, degsK gd wd⟩ (rowS (dsF Ds c) r n g np ns z p0 cw Wm V We Wp Ws) = true := by
  obtain ⟨ds, hds⟩ : ∃ ds, ds = dsF Ds c := ⟨_, rfl⟩
  rw [← hds]
  unfold rF3 at h
  obtain ⟨F1, F2, -, M, hM, h⟩ := lpF_ok h
  obtain ⟨hn, h⟩ := and2_iff.mp h
  obtain ⟨G1, G2, -, h⟩ := lpG_ok h
  obtain ⟨hd, h⟩ := lpC_ok h
  obtain ⟨P1, h⟩ := lpQ_ok h
  have hM (k : ℕ) : M.testBit k = true ↔ k ∈ codes (facesK r wf) := by rw [hM k, Nat.zero_testBit]; simp
  have lb := lbl (r := r) (W := wf)
  have gl := degsK_lt (r := gd) (W := wd)
  have fl := facesK_len r wf
  have dl := degsK_len gd wd
  obtain ⟨p, hp⟩ : ∃ p : Pat, p = ⟨facesK r wf, degsK gd wd⟩ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Row, R = rowS ds r n g np ns z p0 cw Wm V We Wp Ws := ⟨_, rfl⟩
  have pf : facesK r wf = p.faces := by rw [hp]
  have pd : degsK gd wd = p.degs := by rw [hp]
  rw [← hp, ← hR]
  rw [pf] at F1 F2 hM lb fl
  rw [pf, pd] at h
  rw [pd] at G1 G2 gl dl
  rw [pf] at hn G1
  rw [pd] at en
  -- the digits
  rw [zero_add] at hn h G1
  have hC (v : ℕ) : dig 8 255 (num 8 cv (fun _ => 1) (crns p.faces)) v = nc p.faces v := by
    rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, dig_num, at_one]; · rfl
    intro k
    rw [at_one]
    exact lt_of_le_of_lt List.countP_le_length (by rw [crns_len, fl]; omega)
  have hD (v : ℕ) : dig 8 255 (0 + num 8 (fun q : ℕ × ℕ => q.1 / 2) (fun q => q.2) p.degs) v = dgr p.degs v := by
    rw [zero_add, show (255 : ℕ) = 2 ^ 8 - 1 from rfl, dig_num, dgr_at v G2]
    intro k
    rw [dgr_at k G2]
    exact (dgr_lt gl k).trans (by norm_num)
  have hN (d : ℕ) : dig 8 255 (0 + num 8 (fun q : ℕ × ℕ => q.2) (fun _ => 1) p.degs) d = ndg p.degs d := by
    rw [zero_add, show (255 : ℕ) = 2 ^ 8 - 1 from rfl, dig_num, at_one]; · rfl
    intro k
    rw [at_one]
    exact lt_of_le_of_lt List.countP_le_length (by rw [dl]; omega)
  obtain ⟨S1, h⟩ := lpR_ok hC hD h
  obtain ⟨hZ, h⟩ := and2_iff.mp h
  obtain ⟨E1, E2, h⟩ := lpE_ok h
  -- the sides of the pattern
  have cm {k : ℕ} (hk : k ∈ codes p.faces) : ∃ x y, k = code x y ∧ x < 64 ∧ y < 64 ∧ x / 2 ≠ y / 2 := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    refine ⟨c.1, c.2.1, rfl, ?_, ?_, F1 c hc⟩
    all_goals
      unfold crns at hc
      obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨l1, l2, l3⟩ := lb f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> assumption
  have half : ∀ e ∈ tabN g We, ek e / 128 ≠ ek e % 64 / 2 := fun e he => by
    have q (k : ℕ) : k / 128 = k / 64 / 2 := by omega
    rw [q]
    rcases (E2 e he).seen with s | s
    · obtain ⟨x, y, k, hx, hy, hxy⟩ := cm ((hM _).mp s)
      rw [k]; exact (code_half hx hy hxy).ne
    · obtain ⟨x, y, k, hx, hy, hxy⟩ := cm ((hM _).mp s)
      have k : ek e = code y x := by rw [← code_swap hx hy hxy, ← k, xor_xor65]
      rw [k]; exact (code_half hy hx hxy.symm).ne
  have ht : R.tab = (tabN g We).map edN := by rw [hR]; rfl
  have hB (v : ℕ) : dig 8 255 (0 + num 8 id (fun _ => 1) ((tabN g We).flatMap ens)) v = nb R v := by
    rw [zero_add, show (255 : ℕ) = 2 ^ 8 - 1 from rfl, dig_num, ens_at v _ half]; · unfold nb; rw [ht]
    intro k
    rw [ens_at k _ half]
    exact lt_of_le_of_lt List.countP_le_length (by rw [List.length_map, tabN_len]; exact hg)
  have hT (c : ℕ) : dig 64 18446744073709551615 (0 + num 64 Prod.fst Prod.snd ((tabN g We).flatMap sds)) c = at_ Prod.fst Prod.snd ((tabN g We).flatMap sds) c := by
    rw [zero_add, show (18446744073709551615 : ℕ) = 2 ^ 64 - 1 from rfl]; exact dig_num 64 _ _ _ (sds_lt E1) c
  have hs (a : ℕ) (ha : a < n) : R.s.getD a 0 = (dig 16 65535 V a : ℤ) - 32768 := by rw [hR]; exact vN_get n V a ha
  -- the vertices
  obtain ⟨R0, hR0⟩ : ∃ R0 : Row, R0 = { R with cls := clsS (mds Ds) cw } := ⟨_, rfl⟩
  have r1 : R0.s = R.s := by rw [hR0]
  have r2 : R0.tab = R.tab := by rw [hR0]
  have hB0 (v : ℕ) : dig 8 255 (0 + num 8 id (fun _ => 1) ((tabN g We).flatMap ens)) v = nb R0 v := by rw [hB]; unfold nb; rw [r2]
  obtain ⟨V1, X', h, hX⟩ := lpV_ok lh (R := R0) (by rw [hR0]) hC hD hB0 hN hd (fun j hj => by rw [zero_add, vN_dig hj, r1]; exact hs j hj) h
  have lm (i : ℕ) : low lo hi p R0 i ≤ low lo hi p R i :=
    low_mono (f := fun e => qf e.A c) (g := Dg.m) (l := Ds) (W := cw) (fun e he => (Fm.dg e he).2.2 c hc) (by rw [hR0]; rfl) (by rw [hR, hds]; rfl) r1 r2 i
  -- the triangles
  obtain ⟨T1, h⟩ := lpT_ok h
  have rn (c : ℕ × ℕ × ℕ) (hc : c ∈ crns p.faces) : c.1 / 2 < n := by
    have k : 2 ^ (8 * cv c) ≤ num 8 cv (fun _ => 1) (crns p.faces) := by simpa only [one_mul] using num_ge 8 cv (fun _ => 1) hc
    have hn := blt_iff.mp hn
    rw [shl, one_mul] at hn
    have k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt k hn)
    have k : 8 * (c.1 / 2) < 8 * n := k
    omega
  have fm {f : ℕ × ℕ × ℕ} (hf : f ∈ p.faces) : f ∈ crns p.faces := List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩
  have tile (q : (ℕ × ℕ × ℕ) × ℕ) (hq : q ∈ p.faces.zip (mN p.faces.length Wm)) :
      ((∃ e ∈ tabN g We, code q.1.1 q.1.2.1 = ek e ∨ code q.1.1 q.1.2.1 = ek e ^^^ 65) ∧ (∃ e ∈ tabN g We, code q.1.2.1 q.1.2.2 = ek e ∨ code q.1.2.1 q.1.2.2 = ek e ^^^ 65) ∧
        ∃ e ∈ tabN g We, code q.1.2.2 q.1.1 = ek e ∨ code q.1.2.2 q.1.1 = ek e ^^^ 65) ∧
      tileOK [B] (sd R q.1.1 q.1.2.1) (sd R q.1.2.1 q.1.2.2) (sd R q.1.2.2 q.1.1) ((q.2 : ℤ) - 17179869184) = true := by
    have t := T1 q hq
    obtain ⟨⟨x, y, u⟩, m⟩ := q
    have mf := fm (List.of_mem_zip hq).1
    have nx := rn _ mf
    have ny := rn _ (crn_rot mf)
    have nu := rn _ (crn_rot (crn_rot mf))
    dsimp only at nx ny nu t ⊢
    have so {x y : ℕ} (hx : x / 2 < n) (hy : y / 2 < n) := side_of (x := x) (y := y) ht E1 E2 hx hy hs
    have one {x y : ℕ} (hx : x / 2 < n) (hy : y / 2 < n) (h : 4611686018427387904 ≤ dig 64 18446744073709551615 (0 + num 64 Prod.fst Prod.snd ((tabN g We).flatMap sds)) (code x y)) :
        (∃ e ∈ tabN g We, code x y = ek e ∨ code x y = ek e ^^^ 65) ∧ Sd1 R V (dig 64 18446744073709551615 (0 + num 64 Prod.fst Prod.snd ((tabN g We).flatMap sds)) (code x y)) x y := by
      rw [hT] at h ⊢
      exact so hx hy (by omega)
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := lT1_ok (fun h => (one nx ny h).2) (fun h => (one ny nu h).2) (fun h => (one nu nx h).2) t
    exact ⟨⟨(one nx ny a1).1, (one ny nu a2).1, (one nu nx a3).1⟩, a4⟩
  -- every side of the pattern is in the table
  have pres {k : ℕ} (hk : k ∈ codes p.faces) : ∃ e ∈ tabN g We, k = ek e ∨ k = ek e ^^^ 65 := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
    unfold crns at hc
    obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    have li : i < (p.faces.zip (mN p.faces.length Wm)).length := by rw [List.length_zip, mN_len, min_self]; exact hi
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := tile _ (List.getElem_mem li)
    rw [List.getElem_zip] at a1 a2 a3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    exacts [a1, a2, a3]
  have evk (e : ℕ) (he : e ∈ tabN g We) : even (ek e) = true := ((grow_spec E1).1 (edN e) (List.mem_map_of_mem he)).2
  have presk {k : ℕ} (ev : even k = true) (sk : Seen M k) : ∃ e ∈ tabN g We, ek e = k := by
    have no {e : ℕ} (he : e ∈ tabN g We) : k ≠ ek e ^^^ 65 := fun j => by rw [j, even_xor, evk e he] at ev; exact Bool.noConfusion ev
    rcases sk with s | s
    · obtain ⟨e, he, j | j⟩ := pres ((hM _).mp s)
      · exact ⟨e, he, j.symm⟩
      · exact absurd j (no he)
    · obtain ⟨e, he, j | j⟩ := pres ((hM _).mp s)
      · exact absurd (by rw [← j, xor_xor65]) (no he)
      · exact ⟨e, he, by have := congrArg (· ^^^ 65) j; simp only [xor_xor65] at this; exact this.symm⟩
  -- the multipliers
  have hl : loads p R = ((pathN np Wp).flatMap ptL ++ (starN ns Ws).flatMap (srL p.faces (dgr p.degs))).map castp := by
    rw [List.map_append, List.map_flatMap, List.map_flatMap, hR]
    unfold loads rowS
    dsimp only
    rw [List.flatMap_map, List.flatMap_map]
    congr 1
    · congr 1; funext q; unfold ptL; rw [ld_cast]; rfl
    · congr 1; funext q; unfold srL; rw [ld_cast]; rfl
  rw [zero_add, ← num_append] at E2
  rw [zero_add, ← List.sum_append, ← List.map_append] at hZ
  have seenl (e : ℕ × ℕ) (he : e ∈ (pathN np Wp).flatMap ptL ++ (starN ns Ws).flatMap (srL p.faces (dgr p.degs))) : even e.1 = true ∧ Seen M e.1 := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      exact ⟨steps_key hk, (P1 q hq).2 k hk⟩
    · obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      obtain ⟨c, hc, rfl⟩ := star_key hk
      exact ⟨key_even, seen_key (.inl ((hM _).mpr hc))⟩
  generalize (pathN np Wp).flatMap ptL ++ (starN ns Ws).flatMap (srL p.faces (dgr p.degs)) = LL at *
  have hS (k : ℕ) : dig 20 1048575 (num 20 Prod.fst Prod.snd LL) k = at_ Prod.fst Prod.snd LL k := by
    rw [show (1048575 : ℕ) = 2 ^ 20 - 1 from rfl]
    exact dig_num 20 _ _ _ (fun k => lt_of_le_of_lt (at_le _ _ _ _) (blt_iff.mp hZ)) k
  have lk : ((loads p R).all fun e => R.tab.any fun t => Nat.beq t.k e.1) = true := by
    rw [hl, List.all_eq_true]
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, ht', e⟩ := presk (seenl q hq).1 (seenl q hq).2
    rw [ht]
    exact List.any_eq_true.mpr ⟨edN t, List.mem_map_of_mem ht', Nat.beq_eq.mpr e⟩
  have bM (k : ℕ) : Nat.testBit (mask (codes p.faces)) k = M.testBit k := by
    rw [Bool.eq_iff_iff, mask_bit, hM]
  have cn : conv R (mask (codes p.faces)) = true := by
    unfold conv
    rw [ht, List.all_eq_true]
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    rw [bM, bM, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨polN_pos (ep q), (E2 q hq).conv.imp (fun j => ?_) id⟩
    show polN (ep q) = R.p0
    rw [j, hR]; rfl
  have bl : bal R (mask (codes p.faces)) (loads p R) = true := by
    unfold bal
    rw [hl, ht, List.all_eq_true]
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    rw [bM, bM, load_cast, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨(E2 q hq).seen, ?_⟩
    have b := (E2 q hq).bal
    rw [hS] at b
    have z0 : R.z = z := by rw [hR]; rfl
    rw [z0]
    refine b.trans (le_of_eq ?_)
    show _ = (bif M.testBit (ek q) then (ex q : ℤ) - 16384 + z else 0) + (bif M.testBit (ek q ^^^ 65) then (ey q : ℤ) - 16384 + z else 0)
    cases M.testBit (ek q) <;> cases M.testBit (ek q ^^^ 65) <;> rfl
  -- the total
  have E := Fm.bit hc (fun e he => by rw [hN]; exact en e he) (start_bit Fm.one hc)
  have hA (e : Dg) (he : e ∈ Ds) := (Fm.dg e he).1
  have t := h
  rw [tot_eq] at t
  simp only [zero_add] at t E
  rw [xS_pk hA, yS_pk hA] at t
  have t := tt_ok Fm.one (fun j hj => xS_mono (fun e he => (Fm.dg e he).2.2 j hj) cw) (fun j hj => yS_mono (fun e he => (Fm.dg e he).2.2 j hj) cw) t hc E
  have c1 : R.cls = clsS (Ds.map fun e => (e.d, qf e.A c)) cw := by rw [hR, hds]; rfl
  have z0 : R.z = z := by rw [hR]; rfl
  have s0 : R.s.length = n := by rw [hR]; exact (List.length_map _).trans (vN_len n V)
  have m0 : R.m = (mN r Wm).map fun x : ℕ => (x : ℤ) - (17179869184 : ℕ) := by rw [hR]; rfl
  have g0 : gain pr p R = (((pathN np Wp).map fun q => q.1 * pr.path q.2.tail.length).sum + ((starN ns Ws).map fun q => q.1 * pr.star (dgr p.degs q.2)).sum : ℕ) := by
    unfold gain
    have p1 : R.path = (pathN np Wp).map ptS := by rw [hR]; rfl
    have p2 : R.star = (starN ns Ws).map srS := by rw [hR]; rfl
    rw [p1, p2, List.map_map, List.map_map, Nat.cast_add, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map]
    rfl
  have tp : 0 < total pr lo hi p R := by
    refine total_pos (R0 := R0) (a := 17179869184) (n := n) (r := r) (z := z) ?_ s0 z0 hX lm g0 ?_ (by norm_num) t
    · rw [c1]; exact xy_base (fun e => qf e.A c) Ds cw
    · rw [m0, sum_sub, mN_len, fl]
  -- the assembly
  have kn : known [B] R p.faces = true := by
    unfold known
    rw [Bool.and_eq_true, m0]
    refine ⟨Nat.beq_eq.mpr (by rw [List.length_map, mN_len, fl]), ?_⟩
    rw [List.zip_map_right, List.all_eq_true]
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    rw [← fl] at hq
    exact (tile q hq).2
  have cl : R.cls.map (fun e => (e.d, e.q)) = ds := by rw [hR]; exact clsS_map _ _
  have q0 : nonneg R.p0 = true := by rw [hR]; exact polN_pos p0
  have pa : R.path.all (pathOK pr) = true := by
    rw [show R.path = (pathN np Wp).map ptS by rw [hR]; rfl, List.all_eq_true]
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact (P1 q hq).1
  have sa : R.star.all (starOK pr p) = true := by
    rw [show R.star = (starN ns Ws).map srS by rw [hR]; rfl, List.all_eq_true]
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact S1 q hq
  have gr : grow 0 R.tab = true := by rw [ht]; exact E1
  have d1 : distinct 0 (p.degs.map fun q => Nat.div q.1 2) = true := distinct_of G2 fun _ _ => Nat.zero_testBit _
  have d2 : distinct 0 (codes p.faces) = true := distinct_of F2 fun _ _ => Nat.zero_testBit _
  unfold rowOK shape
  simp only [ff_eq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨cl, ?_, ?_, ?_, d1, d2, ?_, q0, gr, pa, sa⟩, cn, lk, bl⟩, tp, kn⟩
  · rw [List.all_eq_true]
    intro e he
    have hx := F1 e he
    have hv := rn e he
    have b : e.1 < 64 := by
      unfold crns at he
      obtain ⟨f, hf, he⟩ := List.mem_flatMap.mp he
      obtain ⟨l1, l2, l3⟩ := lb f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> assumption
    rw [s0, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, Bool.not_eq_true', Bool.eq_false_iff]
    exact ⟨b, hv, fun j => hx (Nat.beq_eq.mp j)⟩
  · rw [s0, List.all_eq_true]
    intro i hi
    have := V1 i (List.mem_range.mp hi)
    rw [zero_add] at this
    exact Nat.ble_eq.mpr this
  · rw [List.all_eq_true]
    intro q hq
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
    have := G1 q hq
    rw [hC] at this
    exact this
  · rw [z0]; exact Nat.cast_nonneg _
end Lines.Forbid
end
