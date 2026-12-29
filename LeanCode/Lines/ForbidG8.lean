import Lines.ForbidG7
import Lines.ForbidB

/-! # The cheaper rows are sound

`blkG_sound`: a block that passes `blkG` (`Lines/ForbidGK.lean`) proves that its small maps do not occur, for every class of the family. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Forbid.G
open Tammes Hull27 Hull27.Atlas
open Lines.Gen (anti distinct)
open Tammes.CertK.Blk (Bk Sd)
local notation "dg" => dig 40 1099511627775

/-- the lanes of the darts of a row -/
def zN (r wf Wm : ℕ) : ℕ := num 40 Prod.fst lnV ((trN r wf Wm).flatMap sdT5)
/-- the row with these packed parts -/
def rowT (ds : List (ℕ × ℕ)) (r n np ns z p0 cw Wm V Wp Ws wf nn qq : ℕ) : Row :=
  ⟨clsS ds cw, polN p0, z, (tbl (zN r wf Wm)).map (edG (zN r wf Wm) nn qq), (vN n V).map fun x : ℕ => (x : ℤ) - 32768, (trN r wf Wm).map fun t => (t.2.1 : ℤ) - 17179869184, (pathN np Wp).map ptS, (starN ns Ws).map srS⟩
theorem trN_len (r w W : ℕ) : (trN r w W).length = r := by
  have := congrArg List.length (trN_faces r w W)
  rwa [List.length_map, facesK_len] at this

set_option maxHeartbeats 1000000 in
theorem rG3_ok {B : Bk} (hB : TabS B) {mnF : Vr} {bs : ℕ} {pr : Rows.Sparse.Prices} {lo hi : ℕ} (lh : lo ≤ hi) (hlo : lo * 10000000000 ≤ 1152921504606846976) {I k : ℕ} {Ds : List Dg} (VV : Vrs mnF bs Ds) (Fm : Fam I k Ds)
    {r n np ns z h0 nn qq p0 cw wd gd Wm V Wp Ws wf : ℕ} (hr : r ≤ 80) (hgd : gd < 256) (hz : z ≤ 8192) (hh : h0 < 16384) (hnn : nn < 16384) (hqq : qq < 16384) (hp0 : polN p0 = ((h0 : ℤ), (nn : ℤ), (qq : ℤ)))
    (h : rG3 (blT B) mnF bs pr (lo * 10000000000) (hi * 10000000000) I Ds r n np ns z h0 (nQ (blT B) nn qq) cw wd gd Wm V Wp Ws wf = true) {c : ℕ} (hc : c < k) (en : ∀ e ∈ Ds, ndg (degsK gd wd) e.d ≤ qf e.A c) :
    rowOK [B] pr lo hi (dsF Ds c) ⟨facesK r wf, degsK gd wd⟩ (rowT (dsF Ds c) r n np ns z p0 cw Wm V Wp Ws wf nn qq) = true := by
  obtain ⟨ds, hds⟩ : ∃ ds, ds = dsF Ds c := ⟨_, rfl⟩
  rw [← hds]
  unfold rG3 at h
  obtain ⟨T1, h⟩ := lpH_ok hB hnn hqq h
  obtain ⟨hn, h⟩ := and2_iff.mp h
  obtain ⟨G1, G2, -, h⟩ := lpG_ok h
  obtain ⟨hd, h⟩ := lpC_ok h
  obtain ⟨P1, h⟩ := lpQ_ok h
  have lb := lbl (r := r) (W := wf)
  have gl := degsK_lt (r := gd) (W := wd)
  have fl := facesK_len r wf
  have dl := degsK_len gd wd
  have tf := trN_faces r wf Wm
  have tl := trN_len r wf Wm
  have tlt := trN_lt (r := r) (w := wf) (W := Wm)
  obtain ⟨p, hp⟩ : ∃ p : Pat, p = ⟨facesK r wf, degsK gd wd⟩ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Row, R = rowT ds r n np ns z p0 cw Wm V Wp Ws wf nn qq := ⟨_, rfl⟩
  have pf : facesK r wf = p.faces := by rw [hp]
  have pd : degsK gd wd = p.degs := by rw [hp]
  rw [← hp, ← hR]
  rw [pf] at lb fl tf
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
  obtain ⟨S1, h⟩ := lpR_ok pf.symm hC hD h
  obtain ⟨hZ, h⟩ := and2_iff.mp h
  obtain ⟨E1, h⟩ := and2_iff.mp h
  have zz : 0 + num 40 Prod.fst lnV ((trN r wf Wm).flatMap sdT5) = zN r wf Wm := zero_add _
  rw [zz] at h E1
  -- the multipliers
  have hl : loads p R = ((pathN np Wp).flatMap ptL ++ (starN ns Ws).flatMap (srL p.faces (dgr p.degs))).map castp := by
    rw [List.map_append, List.map_flatMap, List.map_flatMap, hR]
    unfold loads rowT
    dsimp only
    rw [List.flatMap_map, List.flatMap_map]
    congr 1
    · congr 1; funext q; unfold ptL; rw [ld_cast]; rfl
    · congr 1; funext q; unfold srL; rw [ld_cast]; rfl
  rw [zero_add, ← num_append] at E1
  rw [zero_add, ← List.sum_append, ← List.map_append] at hZ
  -- the lanes
  have sl : ∀ e ∈ (trN r wf Wm).flatMap sdT5, e.1 < 4096 ∧ e.2 < 268435456 := by
    intro e he
    obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp he
    obtain ⟨k1, k2, k3⟩ := tlt t ht
    obtain ⟨l1, l2, l3⟩ := lb t.1 (by rw [← tf]; exact List.mem_map_of_mem ht)
    unfold sdT5 at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    exacts [⟨code_lt l1 l2, k1⟩, ⟨code_lt l2 l3, k2⟩, ⟨code_lt l3 l1, k3⟩]
  have sn : ((trN r wf Wm).flatMap sdT5).length ≤ 240 := by
    have := congrArg List.length (trN_codes (trN r wf Wm))
    rw [tf, List.length_map] at this
    rw [this]; unfold codes; rw [List.length_map, crns_len, fl]; omega
  have sc : ((trN r wf Wm).flatMap sdT5).map Prod.fst = codes p.faces := by rw [trN_codes, tf]
  have sd' (k : ℕ) : dg (zN r wf Wm) k = at_ Prod.fst lnV ((trN r wf Wm).flatMap sdT5) k := sides_dg (fun e he => (sl e he).2) sn k
  have seenl (e : ℕ × ℕ) (he : e ∈ (pathN np Wp).flatMap ptL ++ (starN ns Ws).flatMap (srL p.faces (dgr p.degs))) : ev e.1 = true ∧ (0 < e.2 ∨ Seen (mask (codes p.faces)) e.1) := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      obtain ⟨o1, o2⟩ := P1 q hq
      unfold pathOK at o1
      simp only [Bool.and_eq_true, List.all_eq_true] at o1
      have a (b : ℕ) (hb : b ∈ q.2) : b < 64 := Nat.blt_eq.mp (o1.1.1 b hb)
      have ne : q.2 ≠ [] := fun j => by
        have := o1.2.1
        rw [show (ptS q).2 = q.2 from rfl, j] at this
        exact absurd (Nat.ble_eq.mp this) (by simp)
      have hk' : k ∈ steps (q.2.headD 0) q.2.tail := hk
      refine ⟨ev_even.mpr ⟨steps_lt ?_ (fun b hb => a b (List.mem_of_mem_tail hb)) hk', steps_key hk'⟩, .inl o2⟩
      cases i : q.2 with
      | nil => exact absurd i ne
      | cons b l => exact a b (by rw [i]; exact List.mem_cons_self)
    · obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      obtain ⟨c, hc, rfl⟩ := star_key hk
      have cl : c < 4096 := by
        rw [← sc] at hc
        obtain ⟨e, he', rfl⟩ := List.mem_map.mp hc
        exact (sl e he').1
      exact ⟨ev_even.mpr ⟨key_lt cl, key_even⟩, .inr (seen_key (.inl (mask_bit.mpr hc)))⟩
  generalize (pathN np Wp).flatMap ptL ++ (starN ns Ws).flatMap (srL p.faces (dgr p.degs)) = LL at *
  have hS (k : ℕ) : dg (num 40 Prod.fst Prod.snd LL) k = at_ Prod.fst Prod.snd LL k := by
    rw [show (1099511627775 : ℕ) = 2 ^ 40 - 1 by norm_num]
    refine dig_num 40 _ _ _ (fun k => lt_of_le_of_lt (at_le _ _ _ _) ((blt_iff.mp hZ).trans ?_)) k
    norm_num
  have h28 : Nat.shiftLeft h0 14 = h0 * 16384 := by rw [shl]; norm_num
  rw [h28] at E1
  obtain ⟨u1, u2, u3⟩ := edT_ok hz (by omega) (fun k => by rw [hS]; exact lt_of_le_of_lt (at_le _ _ _ _) (blt_iff.mp hZ)) (sides_lt sl sn) E1
  obtain ⟨nd, lane⟩ := sides_ok fun k => by rw [← sd']; exact u1 k
  have H : Lan (zN r wf Wm) z (h0 * 16384) (codes p.faces) LL := by
    refine ⟨u1, fun k hk => ?_, fun k hk => ?_, u2, fun k hk => ?_, fun k hk => ?_⟩
    · rw [← sc] at hk
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      rw [sd', lane e he]
      have := (sl e he).2
      unfold on; omega
    · rw [← sc] at hk
      rw [sd', at_out _ _ hk]
    · rw [← sc] at hk
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      exact (sl e he).1
    · rw [← hS]; exact u3 k hk
  have ht : R.tab = (tbl (zN r wf Wm)).map (edG (zN r wf Wm) nn qq) := by rw [hR]; unfold rowT; dsimp only
  have hs (a : ℕ) (ha : a < n) : R.s.getD a 0 = (dig 16 65535 V a : ℤ) - 32768 := by rw [hR]; exact vN_get n V a ha
  -- the vertices
  obtain ⟨R0, hR0⟩ : ∃ R0 : Row, R0 = { R with cls := clsS (mds Ds) cw } := ⟨_, rfl⟩
  have r1 : R0.s = R.s := by rw [hR0]
  have r2 : R0.tab = R.tab := by rw [hR0]
  obtain ⟨V1, X', h, hX⟩ := lpVG_ok VV lh hlo (R := R0) (by rw [hR0]) hC hD (H.nb (r2.trans ht)) hN hd (fun j hj => by rw [zero_add, vN_dig hj, r1]; exact hs j hj) h
  have lm (i : ℕ) : low lo hi p R0 i ≤ low lo hi p R i :=
    low_mono (f := fun e => qf e.A c) (g := Dg.m) (l := Ds) (W := cw) (fun e he => (Fm.dg e he).2.2 c hc) (by rw [hR0]; rfl) (by rw [hR, hds]; rfl) r1 r2 i
  -- the triangles
  have F1 : ∀ c ∈ crns p.faces, c.1 / 2 ≠ c.2.1 / 2 := fun c hc e => by
    have b : c.1 < 64 ∧ c.2.1 < 64 := by
      unfold crns at hc
      obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨l1, l2, l3⟩ := lb f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      exacts [⟨l1, l2⟩, ⟨l2, l3⟩, ⟨l3, l1⟩]
    have o := H.one _ (code_mem hc)
    rw [H.same _ (code_lt b.1 b.2) (half_code _ _ b.1 b.2 e), on0] at o
    exact absurd o (by norm_num)
  have rn (c : ℕ × ℕ × ℕ) (hc : c ∈ crns p.faces) : c.1 / 2 < n := by
    have k : 2 ^ (8 * cv c) ≤ num 8 cv (fun _ => 1) (crns p.faces) := by simpa only [one_mul] using num_ge 8 cv (fun _ => 1) hc
    have hn := blt_iff.mp hn
    rw [shl, one_mul] at hn
    have k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt k hn)
    have k : 8 * (c.1 / 2) < 8 * n := k
    omega
  have fm {f : ℕ × ℕ × ℕ} (hf : f ∈ p.faces) : f ∈ crns p.faces := List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩
  have tile (t : Tr5) (h : t ∈ trN r wf Wm) : tileOK [B] (sd R t.1.1 t.1.2.1) (sd R t.1.2.1 t.1.2.2) (sd R t.1.2.2 t.1.1) ((t.2.1 : ℤ) - 17179869184) = true := by
    have q := T1 t h
    have mf : t.1 ∈ crns p.faces := fm (by rw [← tf]; exact List.mem_map_of_mem h)
    have nx := rn _ mf
    have ny := rn _ (crn_rot mf)
    have nu := rn _ (crn_rot (crn_rot mf))
    dsimp only at nx ny nu
    obtain ⟨k1, k2, k3⟩ := tlt t h
    have m (e : ℕ × ℕ) (he : e ∈ sdT5 t) : e.1 ∈ codes p.faces ∧ dg (zN r wf Wm) e.1 = 268435456 + e.2 := by
      have he : e ∈ (trN r wf Wm).flatMap sdT5 := List.mem_flatMap.mpr ⟨t, h, he⟩
      exact ⟨by rw [← sc]; exact List.mem_map_of_mem he, by rw [sd']; exact lane e he⟩
    obtain ⟨a1, b1⟩ := m (code t.1.1 t.1.2.1, t.2.2.1) (by unfold sdT5; simp)
    obtain ⟨a2, b2⟩ := m (code t.1.2.1 t.1.2.2, t.2.2.2.1) (by unfold sdT5; simp)
    obtain ⟨a3, b3⟩ := m (code t.1.2.2 t.1.1, t.2.2.2.2) (by unfold sdT5; simp)
    have w {x : ℕ} (hx : x / 2 < n) : wt R x = (dig 16 65535 V (x / 2) : ℤ) - 32768 := hs _ hx
    rw [H.side ht k1 a1 b1 (w nx) (w ny), H.side ht k2 a2 b2 (w ny) (w nu), H.side ht k3 a3 b3 (w nu) (w nx)]
    exact q
  have lk : ((loads p R).all fun e => R.tab.any fun t => Nat.beq t.k e.1) = true := by
    rw [hl, List.all_eq_true]
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    have := H.any hq (seenl q hq).1 (seenl q hq).2
    rw [ht]
    exact List.any_eq_true.mpr ⟨_, List.mem_map_of_mem this, Nat.beq_eq.mpr rfl⟩
  have z0 : R.z = z := by rw [hR]; rfl
  have cn : conv R (mask (codes p.faces)) = true := H.conv ht (by omega) rfl hh (by rw [hR]; exact hp0)
  have bl : bal R (mask (codes p.faces)) (loads p R) = true := by rw [hl]; exact H.bal ht z0
  -- the total
  have E := Fm.bit hc (fun e he => by rw [hN]; exact en e he) (start_bit Fm.one hc)
  have hA (e : Dg) (he : e ∈ Ds) := (Fm.dg e he).1
  have t := h
  rw [tot_eq] at t
  simp only [zero_add] at t E
  rw [xS_pk hA, yS_pk hA] at t
  have t := tt_ok Fm.one (fun j hj => xS_mono (fun e he => (Fm.dg e he).2.2 j hj) cw) (fun j hj => yS_mono (fun e he => (Fm.dg e he).2.2 j hj) cw) t hc E
  have c1 : R.cls = clsS (Ds.map fun e => (e.d, qf e.A c)) cw := by rw [hR, hds]; rfl
  have s0 : R.s.length = n := by rw [hR]; exact (List.length_map _).trans (vN_len n V)
  have m0 : R.m = (trN r wf Wm).map fun t => (t.2.1 : ℤ) - (17179869184 : ℕ) := by rw [hR]; rfl
  have m1 : R.m = ((trN r wf Wm).map fun t => t.2.1).map fun x : ℕ => (x : ℤ) - (17179869184 : ℕ) := by rw [m0, List.map_map]; rfl
  have g0 : gain pr p R = (((pathN np Wp).map fun q => q.1 * pr.path q.2.tail.length).sum + ((starN ns Ws).map fun q => q.1 * pr.star (dgr p.degs q.2)).sum : ℕ) := by
    unfold gain
    have p1 : R.path = (pathN np Wp).map ptS := by rw [hR]; rfl
    have p2 : R.star = (starN ns Ws).map srS := by rw [hR]; rfl
    rw [p1, p2, List.map_map, List.map_map, Nat.cast_add, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map]
    rfl
  have tp : 0 < total pr lo hi p R := by
    refine total_pos (R0 := R0) (a := 17179869184) (n := n) (r := r) (z := z) ?_ s0 z0 hX lm g0 ?_ (by norm_num) t
    · rw [c1]; exact xy_base (fun e => qf e.A c) Ds cw
    · rw [m1, sum_sub, List.length_map, tl]
  -- the assembly
  have kn : known [B] R p.faces = true := by
    unfold known
    rw [Bool.and_eq_true, m0]
    refine ⟨Nat.beq_eq.mpr (by rw [List.length_map, tl, fl]), ?_⟩
    rw [← tf, List.zip_map', List.all_eq_true]
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact tile q hq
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
  have gr : grow 0 R.tab = true := by rw [ht]; exact H.grow
  have d1 : distinct 0 (p.degs.map fun q => Nat.div q.1 2) = true := distinct_of G2 fun _ _ => Nat.zero_testBit _
  have d2 : distinct 0 (codes p.faces) = true := distinct_of (by rw [← sc]; exact nd) fun _ _ => Nat.zero_testBit _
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
end Lines.Forbid.G
end
#print axioms Lines.Forbid.G.rG3_ok
