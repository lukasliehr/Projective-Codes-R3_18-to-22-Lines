import Lines.ForbidRimP2
import Lines.RimVert

/-! # The packed rows with rim layer are sound

`rowR_ok`: the packed test `rR3` of `Lines/ForbidRimGK.lean` gives the readable test `rimOK` of `Lines/ForbidRimK.lean`. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Forbid.G.Rr
open Tammes Hull27 Hull27.Atlas
open Lines.Gen (anti distinct)
open Lines.Forbid.G.Pe (tr5 trE tr5_faces trE_faces tr5_len tr5_lt trE_lt sd_lt edJ nE qE LanQ grow' edQ_ok side_ok edQ lpJ_ok trJ trJ_lt slp TileJ)
open Tammes.CertK.Blk (Bk Sd)
local notation "dg" => dig 40 1099511627775

/-- the lanes of the darts of a row, and of their slopes and curvatures -/
def zR (r wf Wm m Wi : ℕ) : ℕ := num 40 Prod.fst lnV ((tr5 r wf Wm).flatMap sdT5 ++ (riN m Wi).map sZ)
def qR (r wf Wm m Wi : ℕ) : ℕ := num 40 Prod.fst lnV ((trE r wf Wm).flatMap sdT5 ++ (riN m Wi).map sQ)
/-- the row with these packed parts -/
def rwR (ds : List (ℕ × ℕ)) (r n np ns m z p0 cw Wm V Wp Ws Wr Wi wf : ℕ) : Rim.Rw :=
  { cls := clsS ds cw, p0 := polN p0, z := z, tab := (tbl (zR r wf Wm m Wi)).map (edJ (zR r wf Wm m Wi) (qR r wf Wm m Wi)), s := (vN n V).map fun x : ℕ => (x : ℤ) - 32768, m := (tr5 r wf Wm).map fun t => (t.2.1 : ℤ) - 17179869184,
    path := (pathN np Wp).map ptS, star := (starN ns Ws).map srS, pay := (riN m Wi).map fun e => (key (rcd e), (e.2.2.2 : ℤ) - 17179869184), rv := (List.range n).map fun v => (dig 40 1099511627775 Wr v : ℤ) - 549755813888 }
theorem rwR_tab (ds : List (ℕ × ℕ)) (r n np ns m z p0 cw Wm V Wp Ws Wr Wi wf : ℕ) : (rwR ds r n np ns m z p0 cw Wm V Wp Ws Wr Wi wf).tab = (tbl (zR r wf Wm m Wi)).map (edJ (zR r wf Wm m Wi) (qR r wf Wm m Wi)) := by
  unfold rwR; dsimp only
theorem nbJ {Z z h Q : ℕ} {Cs : List ℕ} {LL : List (ℕ × ℕ)} (H : Lan Z z h Cs LL) {R : Row} (hR : R.tab = (tbl Z).map (edJ Z Q)) {v : ℕ} (hv : v < 32) : V18.bN Z v = nb R v := by
  exact H.nbE (fun _ => rfl) hR hv
theorem at_snd : ∀ {l : List (ℕ × ℕ)}, (l.map Prod.fst).Nodup → (∀ e ∈ l, at_ Prod.fst Prod.snd l e.1 = e.2) ∧ ∀ k, k ∉ l.map Prod.fst → at_ Prod.fst Prod.snd l k = 0
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | a :: l, nd => by
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨i1, i2⟩ := at_snd nd.2
    refine ⟨fun e he => ?_, fun k hk => ?_⟩
    · rw [at_cons]
      rcases List.mem_cons.mp he with rfl | he
      · rw [if_pos rfl, i2 _ nd.1, Nat.add_zero]
      · have : a.1 ≠ e.1 := fun j => nd.1 (j ▸ List.mem_map_of_mem he)
        rw [if_neg this, i1 e he, Nat.zero_add]
    · rw [List.map_cons, List.mem_cons, not_or] at hk
      rw [at_cons, if_neg (Ne.symm hk.1), i2 k hk.2]
theorem snd_dg {l : List (ℕ × ℕ)} (nd : (l.map Prod.fst).Nodup) (h : ∀ e ∈ l, e.2 < 1099511627776) {e : ℕ × ℕ} (he : e ∈ l) : dg (num 40 Prod.fst Prod.snd l) e.1 = e.2 := by
  rw [show (1099511627775 : ℕ) = 2 ^ 40 - 1 by norm_num, dig_num 40 _ _ _ fun k => ?_]
  · exact (at_snd nd).1 e he
  · by_cases hk : k ∈ l.map Prod.fst
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hk
      rw [(at_snd nd).1 f hf]; exact (h f hf).trans_eq (by norm_num)
    · rw [(at_snd nd).2 k hk]; norm_num

set_option maxHeartbeats 1600000 in
theorem rR3_ok {B : Bk} (hB : TabS B) {fd : V18.Vl} {pr : Rows.Sparse.Prices} {lo hi : ℕ} (lh : lo ≤ hi) (hlo : lo * 10000000000 ≤ 1152921504606846976) (hhi : hi * 10000000000 ≤ 4611686018427387904) {I k : ℕ} {Ds : List Dg} (VV : V18.Vls fd Ds)
    (d16 : ∀ e ∈ Ds, e.d < 16) (Fm : Fam I k Ds) {r n np ns m z h0 nq p0 cw wd gd Wm V Wp Ws Wr wf : ℕ} (hr : r ≤ 80) (hgd : gd < 256) (hm : m < 256) (hz : z ≤ 8192) (hh : h0 < 16384) (hnq : nq < 268435456)
    (hp0 : polN p0 = ((h0 : ℤ), ((nq % 16384 : ℕ) : ℤ), ((nq / 16384 : ℕ) : ℤ)))
    (h : rR3 (blT B) fd pr (lo * 10000000000) (hi * 10000000000) I Ds r n np ns m z h0 nq cw wd gd Wm V Wp Ws Wr wf = true) {c : ℕ} (hc : c < k) (en : ∀ e ∈ Ds, ndg (degsK gd wd) e.d ≤ qf e.A c) :
    Rim.rimOK [B] pr lo hi (dsF Ds c) ⟨facesK r wf, degsK gd wd⟩ (rwR (dsF Ds c) r n np ns m z p0 cw Wm V Wp Ws Wr (Nat.shiftRight Wr (Nat.mul 40 n)) wf) = true := by
  obtain ⟨ds, hds⟩ : ∃ ds, ds = dsF Ds c := ⟨_, rfl⟩
  rw [← hds]
  unfold rR3 at h
  obtain ⟨T1, h⟩ := lpJ_ok hB h
  obtain ⟨hn, h⟩ := and2_iff.mp h
  generalize Nat.shiftRight Wr (Nat.mul 40 n) = Wi at h ⊢
  unfold rR4 at h
  rw [lpI_ok] at h
  simp only [force_eq, zero_add] at h
  obtain ⟨G1, G2, -, h⟩ := lpG_ok h
  obtain ⟨hd, h⟩ := lpC_ok h
  obtain ⟨P1, h⟩ := lpQ_ok h
  have lb := lbl (r := r) (W := wf)
  have gl := degsK_lt (r := gd) (W := wd)
  have fl := facesK_len r wf
  have dl := degsK_len gd wd
  have tf := tr5_faces r wf Wm
  have tl := tr5_len r wf Wm
  have tlt := tr5_lt (r := r) (wf := wf) (Wm := Wm)
  obtain ⟨p, hp⟩ : ∃ p : Pat, p = ⟨facesK r wf, degsK gd wd⟩ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Rim.Rw, R = rwR ds r n np ns m z p0 cw Wm V Wp Ws Wr Wi wf := ⟨_, rfl⟩
  have pf : facesK r wf = p.faces := by rw [hp]
  have pd : degsK gd wd = p.degs := by rw [hp]
  rw [← hp, ← hR]
  rw [pf] at lb fl tf
  rw [pf, pd] at h
  rw [pd] at G1 G2 gl dl
  rw [pf] at hn G1
  rw [pd] at en
  -- the digits
  rw [zero_add] at hn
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
  obtain ⟨E2, h⟩ := and2_iff.mp h
  obtain ⟨E3, h⟩ := and2_iff.mp h
  have zz : Nat.add (num 40 Prod.fst lnV (((trJ r wf Wm).map Prod.fst).flatMap sdT5)) (num 40 Prod.fst lnV ((riN m Wi).map sZ)) = zR r wf Wm m Wi := (num_append _ _ _ _ _).symm
  have zq : Nat.add (num 40 Prod.fst lnV (((trJ r wf Wm).map slp).flatMap sdT5)) (num 40 Prod.fst lnV ((riN m Wi).map sQ)) = qR r wf Wm m Wi := (num_append _ _ _ _ _).symm
  have zt : num 40 Prod.fst lnV (((trJ r wf Wm).map Prod.fst).flatMap sdT5) = num 40 Prod.fst lnV ((tr5 r wf Wm).flatMap sdT5) := rfl
  rw [zz] at h E1 E3
  rw [zq] at h E2
  rw [zt] at h E3
  -- the multipliers
  have hl : loads p R.toRow = ((pathN np Wp).flatMap ptL ++ (starN ns Ws).flatMap (srL p.faces (dgr p.degs))).map castp := by
    rw [List.map_append, List.map_flatMap, List.map_flatMap, hR]
    unfold loads rwR
    dsimp only
    rw [List.flatMap_map, List.flatMap_map]
    congr 1
    · congr 1; funext q; unfold ptL; rw [ld_cast]; rfl
    · congr 1; funext q; unfold srL; rw [ld_cast]; rfl
  rw [zero_add, ← num_append] at E1
  rw [zero_add, ← List.sum_append, ← List.map_append] at hZ
  -- the lanes
  have li_lt := riN_lt (r := m) (W := Wi)
  have li_len := riN_len m Wi
  have sl := sd_lt lb tf tlt
  have tfE : (trE r wf Wm).map (fun t => t.1) = p.faces := by rw [trE_faces, pf]
  have slE := sd_lt lb tfE (trE_lt (r := r) (wf := wf) (Wm := Wm))
  have sc : ((tr5 r wf Wm).flatMap sdT5).map Prod.fst = codes p.faces := by rw [trN_codes, tf]
  have scE : ((trE r wf Wm).flatMap sdT5).map Prod.fst = codes p.faces := by rw [trN_codes, tfE]
  have cl3 : (codes p.faces).length ≤ 240 := by unfold codes; rw [List.length_map, crns_len, fl]; omega
  have n5 : ((tr5 r wf Wm).flatMap sdT5).length ≤ 240 := by rw [← List.length_map (f := Prod.fst), sc]; exact cl3
  have nE' : ((trE r wf Wm).flatMap sdT5).length ≤ 240 := by rw [← List.length_map (f := Prod.fst), scE]; exact cl3
  have rZ : ∀ e ∈ (riN m Wi).map sZ, e.1 < 4096 ∧ e.2 < 268435456 := fun e he => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨a, b⟩, c, -⟩ := li_lt f hf
    exact ⟨code_lt a b, c⟩
  have rQ : ∀ e ∈ (riN m Wi).map sQ, e.1 < 4096 ∧ e.2 < 268435456 := fun e he => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨a, b⟩, -, c, -⟩ := li_lt f hf
    exact ⟨code_lt a b, c⟩
  have bZ : ∀ e ∈ (tr5 r wf Wm).flatMap sdT5 ++ (riN m Wi).map sZ, e.1 < 4096 ∧ e.2 < 268435456 := fun e he => (List.mem_append.mp he).elim (sl e) (rZ e)
  have bQ : ∀ e ∈ (trE r wf Wm).flatMap sdT5 ++ (riN m Wi).map sQ, e.1 < 4096 ∧ e.2 < 268435456 := fun e he => (List.mem_append.mp he).elim (slE e) (rQ e)
  have nZ : ((tr5 r wf Wm).flatMap sdT5 ++ (riN m Wi).map sZ).length ≤ 1000 := by rw [List.length_append, List.length_map, li_len]; omega
  have nQ' : ((trE r wf Wm).flatMap sdT5 ++ (riN m Wi).map sQ).length ≤ 1000 := by rw [List.length_append, List.length_map, li_len]; omega
  have cZ : ((tr5 r wf Wm).flatMap sdT5 ++ (riN m Wi).map sZ).map Prod.fst = codes p.faces ++ (riN m Wi).map rcd := by rw [List.map_append, sc, List.map_map]; rfl
  have cQ : ((trE r wf Wm).flatMap sdT5 ++ (riN m Wi).map sQ).map Prod.fst = codes p.faces ++ (riN m Wi).map rcd := by rw [List.map_append, scE, List.map_map]; rfl
  have seenl (e : ℕ × ℕ) (he : e ∈ (pathN np Wp).flatMap ptL ++ (starN ns Ws).flatMap (srL p.faces (dgr p.degs))) : ev e.1 = true ∧ (0 < e.2 ∨ Seen (mask (codes p.faces ++ (riN m Wi).map rcd)) e.1) := by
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
      exact ⟨ev_even.mpr ⟨key_lt cl, key_even⟩, .inr (seen_key (.inl (mask_bit.mpr (List.mem_append_left _ hc))))⟩
  generalize (pathN np Wp).flatMap ptL ++ (starN ns Ws).flatMap (srL p.faces (dgr p.degs)) = LL at *
  have hS (k : ℕ) : dg (num 40 Prod.fst Prod.snd LL) k = at_ Prod.fst Prod.snd LL k := by
    rw [show (1099511627775 : ℕ) = 2 ^ 40 - 1 by norm_num]
    refine dig_num 40 _ _ _ (fun k => lt_of_le_of_lt (at_le _ _ _ _) ((blt_iff.mp hZ).trans ?_)) k
    norm_num
  have h28 : Nat.shiftLeft h0 14 = h0 * 16384 := by rw [shl]; norm_num
  rw [h28] at E1 h
  obtain ⟨u1, u2, u3⟩ := edT_ok hz (by omega) (fun k => by rw [hS]; exact lt_of_le_of_lt (at_le _ _ _ _) (blt_iff.mp hZ)) (long_lt bZ nZ) E1
  obtain ⟨nd, -⟩ := sides_ok fun k => by rw [← long_dg (fun e he => (bZ e he).2) nZ]; exact u1 k
  have lnZ : Ln (zR r wf Wm m Wi) ((tr5 r wf Wm).flatMap sdT5 ++ (riN m Wi).map sZ) := ln_of bZ nZ nd
  rw [cZ] at nd
  have lnQ : Ln (qR r wf Wm m Wi) ((trE r wf Wm).flatMap sdT5 ++ (riN m Wi).map sQ) := ln_of bQ nQ' (by rw [cQ]; exact nd)
  obtain ⟨nd1, nd2, nd3⟩ := List.nodup_append.mp nd
  have lnT : Ln (num 40 Prod.fst lnV ((tr5 r wf Wm).flatMap sdT5)) ((tr5 r wf Wm).flatMap sdT5) := ln_of sl (by omega) (by rw [sc]; exact nd1)
  have rcZ : ((riN m Wi).map sZ).map Prod.fst = (riN m Wi).map rcd := by rw [List.map_map]; rfl
  have lnR : Ln (num 40 Prod.fst lnV ((riN m Wi).map sZ)) ((riN m Wi).map sZ) := ln_of rZ (by rw [List.length_map, li_len]; omega) (by rw [rcZ]; exact nd2)
  obtain ⟨op, opT⟩ := rimT_ok lnZ lnT lnR E3
  rw [cZ] at op
  rw [rcZ, sc] at opT
  have H : Lan (zR r wf Wm m Wi) z (h0 * 16384) (codes p.faces ++ (riN m Wi).map rcd) LL :=
    ⟨u1, fun k hk => (lnZ.on k).mpr (by rw [cZ]; exact hk), fun k hk => lnZ.out (by rw [cZ]; exact hk), u2, fun k hk => lnZ.lt' (by rw [cZ]; exact hk), fun k hk => by rw [← hS]; exact u3 k hk⟩
  have HQ : LanQ (qR r wf Wm m Wi) nq (codes p.faces ++ (riN m Wi).map rcd) :=
    ⟨fun k hk => (lnQ.on k).mpr (by rw [cQ]; exact hk), fun k hk => lnQ.out (by rw [cQ]; exact hk), fun k hk => edQ_ok hnq lnQ.up E2 hk⟩
  -- the corners
  have rn (c : ℕ × ℕ × ℕ) (hc : c ∈ crns p.faces) : c.1 / 2 < n := by
    have k : 2 ^ (8 * cv c) ≤ num 8 cv (fun _ => 1) (crns p.faces) := by simpa only [one_mul] using num_ge 8 cv (fun _ => 1) hc
    have hn := blt_iff.mp hn
    rw [shl, one_mul] at hn
    have k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt k hn)
    have k : 8 * (c.1 / 2) < 8 * n := k
    omega
  have F1 : ∀ c ∈ crns p.faces, (c.1 < 64 ∧ c.2.1 < 64) ∧ c.1 / 2 ≠ c.2.1 / 2 ∧ c.1 / 2 < n ∧ c.2.1 / 2 < n := fun c hc => by
    have b : c.1 < 64 ∧ c.2.1 < 64 := by
      have hc := hc
      unfold crns at hc
      obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨l1, l2, l3⟩ := lb f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      exacts [⟨l1, l2⟩, ⟨l2, l3⟩, ⟨l3, l1⟩]
    refine ⟨b, fun e => ?_, rn _ hc, rn _ (crn_rot hc)⟩
    have o := H.one _ (List.mem_append_left _ (code_mem hc))
    rw [H.same _ (code_lt b.1 b.2) (half_code _ _ b.1 b.2 e), on0] at o
    exact absurd o (by norm_num)
  have ht : R.tab = (tbl (zR r wf Wm m Wi)).map (edJ (zR r wf Wm m Wi) (qR r wf Wm m Wi)) := by rw [hR]; exact rwR_tab ..
  have hs (a : ℕ) (ha : a < n) : R.s.getD a 0 = (dig 16 65535 V a : ℤ) - 32768 := by rw [hR]; exact vN_get n V a ha
  have hv (a : ℕ) (ha : a < n) : R.rv.getD a 0 = (dig 40 1099511627775 Wr a : ℤ) - 549755813888 := by
    rw [hR]
    show ((List.range n).map fun v => (dig 40 1099511627775 Wr v : ℤ) - 549755813888).getD a 0 = _
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact ha), List.getElem_map, List.getElem_range]
  have z0 : R.z = z := by rw [hR]; rfl
  have li40 : ∀ e ∈ (riN m Wi).map sP, e.2 < 1099511627776 := fun e he => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact (li_lt f hf).2.2.2
  have rcP : ((riN m Wi).map sP).map Prod.fst = (riN m Wi).map rcd := by rw [List.map_map]; rfl
  have X : Rm (zR r wf Wm m Wi) (qR r wf Wm m Wi) (num 40 Prod.fst Prod.snd ((riN m Wi).map sP)) (num 40 Prod.fst lnV ((tr5 r wf Wm).flatMap sdT5)) z h0 nq p.faces ((tr5 r wf Wm).flatMap sdT5)
      ((trE r wf Wm).flatMap sdT5) (riN m Wi) LL R V Wr n :=
    { F1 := F1, c5 := sc, cE := scE, lnT := lnT, lnZ := lnZ, lnQ := lnQ, lnP := fun e he => snd_dg (by rw [rcP]; exact nd2) li40 (e := sP e) (List.mem_map_of_mem he), li_lt := li_lt, op := op,
      opT := fun e he => opT _ (List.mem_map_of_mem he), H := H, HQ := HQ, tab := ht, p0 := by rw [hR]; exact hp0, z0 := z0, z8 := hz, hs := hs, hv := hv, pay := by rw [hR]; rfl }
  -- the vertices
  obtain ⟨R0, hR0⟩ : ∃ R0 : Rim.Rw, R0 = { R with cls := clsS (mds Ds) cw } := ⟨_, rfl⟩
  have r1 : R0.s = R.s := by rw [hR0]
  have r2 : R0.tab = R.tab := by rw [hR0]
  have r3 : R0.rv = R.rv := by rw [hR0]
  have r4 : R0.cls = clsS (Ds.map fun e => (e.d, e.m)) cw := by rw [hR0]; rfl
  have c1 : R.cls = clsS (Ds.map fun e => (e.d, qf e.A c)) cw := by rw [hR, hds]; rfl
  have mo : ∀ e ∈ Ds, qf e.A c ≤ e.m := fun e he => (Fm.dg e he).2.2 c hc
  have n32 : n ≤ 32 := (vR_unf h).1
  obtain ⟨V1, c', w', X', h, hX, cl, wd'⟩ := vR_ok (cw := cw) (V := V) (Rv := Wr) (n := n) (Z := zR r wf Wm m Wi) VV d16 lh hlo hhi (r := R0) (pt := p) r4 hC hD (fun v hv => nbJ H (r2.trans ht) (lt_of_lt_of_le hv n32)) hN hd (fun a ha => by rw [r1]; exact hs a ha) (fun a ha => by rw [r3]; exact hv a ha) h
  have cl (a : ℕ) (j : bit c' (a / 2) = true) : Rim.closes R p a = true := closes_mono mo r4 c1 r2 (cl a j)
  have wd' (a : ℕ) (j : bit w' (a / 2) = true) : Rim.wide R p a = true := wide_mono mo r4 c1 r2 (wd' a j)
  obtain ⟨t, h⟩ := and2_iff.mp h
  obtain ⟨L1, L2⟩ := and2_iff.mp h
  have l1 : Rim.layer1 [B] R p = true := X.layer1 rfl (cw := cw) (c := c') (Ds := Ds) (fun e he => lp1_ok hB hnq L1 e he) cl fun f hf => by
    rw [c1] at hf
    obtain ⟨f', hf', -, -, hw, hP⟩ := cls_mono mo f hf
    obtain ⟨i, hi, rfl⟩ := cls_get hf'
    exact ⟨i, hi, hw.symm, hP.symm⟩
  have l2 : Rim.layer2 [B] R p = true := X.layer2 rfl (w := w') (fun e he => lp2_ok hB hnq L2 e he) wd'
  -- the known triangles
  have fm {f : ℕ × ℕ × ℕ} (hf : f ∈ p.faces) : f ∈ crns p.faces := List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩
  have tile (t5 : Tr5) (h5 : t5 ∈ tr5 r wf Wm) : tileOK [B] (sd R.toRow t5.1.1 t5.1.2.1) (sd R.toRow t5.1.2.1 t5.1.2.2) (sd R.toRow t5.1.2.2 t5.1.1) ((t5.2.1 : ℤ) - 17179869184) = true := by
    obtain ⟨t, h, rfl⟩ := List.mem_map.mp h5
    have q := T1 t h
    have mf : t.1.1 ∈ crns p.faces := fm (by rw [← tf]; exact List.mem_map_of_mem h5)
    have nx := rn _ mf
    have ny := rn _ (crn_rot mf)
    have nu := rn _ (crn_rot (crn_rot mf))
    dsimp only at nx ny nu
    obtain ⟨⟨k1, k2, k3⟩, j1, j2, j3⟩ := trJ_lt t h
    have m' (e : ℕ × ℕ) (he : e ∈ sdT5 t.1) : e.1 ∈ codes p.faces ++ (riN m Wi).map rcd ∧ dg (zR r wf Wm m Wi) e.1 = 268435456 + e.2 := by
      have he : e ∈ (tr5 r wf Wm).flatMap sdT5 := List.mem_flatMap.mpr ⟨t.1, h5, he⟩
      exact ⟨List.mem_append_left _ (by rw [← sc]; exact List.mem_map_of_mem he), lnZ.val (List.mem_append_left _ he)⟩
    have mq (e : ℕ × ℕ) (he : e ∈ sdT5 (slp t)) : dg (qR r wf Wm m Wi) e.1 = 268435456 + e.2 := by
      have he : e ∈ (trE r wf Wm).flatMap sdT5 := List.mem_flatMap.mpr ⟨slp t, List.mem_map_of_mem h, he⟩
      exact lnQ.val (List.mem_append_left _ he)
    obtain ⟨a1, b1⟩ := m' (code t.1.1.1 t.1.1.2.1, t.1.2.2.1) (by unfold sdT5; simp)
    obtain ⟨a2, b2⟩ := m' (code t.1.1.2.1 t.1.1.2.2, t.1.2.2.2.1) (by unfold sdT5; simp)
    obtain ⟨a3, b3⟩ := m' (code t.1.1.2.2 t.1.1.1, t.1.2.2.2.2) (by unfold sdT5; simp)
    have c1 := mq (code t.1.1.1 t.1.1.2.1, t.2.1) (by unfold sdT5 slp; simp)
    have c2 := mq (code t.1.1.2.1 t.1.1.2.2, t.2.2.1) (by unfold sdT5 slp; simp)
    have c3 := mq (code t.1.1.2.2 t.1.1.1, t.2.2.2) (by unfold sdT5 slp; simp)
    have w {x : ℕ} (hx : x / 2 < n) : Forbid.wt R.toRow x = (dig 16 65535 V (x / 2) : ℤ) - 32768 := hs _ hx
    rw [side_ok H HQ ht k1 j1 a1 b1 c1 (w nx) (w ny), side_ok H HQ ht k2 j2 a2 b2 c2 (w ny) (w nu), side_ok H HQ ht k3 j3 a3 b3 c3 (w nu) (w nx)]
    exact q
  have m0 : R.m = (tr5 r wf Wm).map fun t => (t.2.1 : ℤ) - (17179869184 : ℕ) := by rw [hR]; rfl
  have kn : known [B] R.toRow p.faces = true := by
    unfold known
    rw [Bool.and_eq_true, m0]
    refine ⟨Nat.beq_eq.mpr (by rw [List.length_map, tl, fl]), ?_⟩
    rw [← tf, List.zip_map', List.all_eq_true]
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact tile q hq
  have lk : ((loads p R.toRow).all fun e => R.tab.any fun t => Nat.beq t.k e.1) = true := by
    rw [hl, List.all_eq_true]
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    have := H.any hq (seenl q hq).1 (seenl q hq).2
    rw [ht]
    exact List.any_eq_true.mpr ⟨_, List.mem_map_of_mem this, Nat.beq_eq.mpr rfl⟩
  -- the total
  have E := Fm.bit hc (fun e he => by rw [hN]; exact en e he) (start_bit Fm.one hc)
  have hA (e : Dg) (he : e ∈ Ds) := (Fm.dg e he).1
  rw [tot_eq] at t
  simp only [zero_add] at t E
  rw [xS_pk hA, yS_pk hA] at t
  have t := tt_ok Fm.one (fun j hj => xS_mono (fun e he => (Fm.dg e he).2.2 j hj) cw) (fun j hj => yS_mono (fun e he => (Fm.dg e he).2.2 j hj) cw) t hc E
  have s0 : R.s.length = n := by rw [hR]; exact (List.length_map _).trans (vN_len n V)
  have m1 : R.m = ((tr5 r wf Wm).map fun t => t.2.1).map fun x : ℕ => (x : ℤ) - (17179869184 : ℕ) := by rw [m0, List.map_map]; rfl
  have g0 : gain pr p R.toRow = (((pathN np Wp).map fun q => q.1 * pr.path q.2.tail.length).sum + ((starN ns Ws).map fun q => q.1 * pr.star (dgr p.degs q.2)).sum : ℕ) := by
    unfold gain
    have p1 : R.path = (pathN np Wp).map ptS := by rw [hR]; rfl
    have p2 : R.star = (starN ns Ws).map srS := by rw [hR]; rfl
    rw [p1, p2, List.map_map, List.map_map, Nat.cast_add, Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map]
    rfl
  have e5 : ((trJ r wf Wm).map fun t => t.1.2.1).sum = ((tr5 r wf Wm).map fun t => t.2.1).sum := by unfold tr5; rw [List.map_map]; rfl
  have pay : Rim.paid R p.faces = ((((riN m Wi).map fun e => e.2.2.2).map fun x : ℕ => (x : ℤ) - (17179869184 : ℕ)).sum) := by
    rw [paid_ok X.pay X.nk nd1 (fun k => ?_) fun c hc => ⟨(F1 c hc).1.1, (F1 c hc).1.2, (F1 c hc).2.1⟩, List.map_map]
    · rfl
    · constructor
      · intro j
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp j
        refine ⟨X.opT e he, ?_⟩
        rw [xor_xor65]; exact X.dis (List.mem_map_of_mem he)
      · rintro ⟨a, b⟩
        obtain ⟨e, he, j⟩ := List.mem_map.mp ((List.mem_append.mp (op k (List.mem_append_left _ a))).resolve_left b)
        exact List.mem_map.mpr ⟨e, he, by rw [j, xor_xor65]⟩
  have tp : 0 < Rim.total2 pr lo hi p R := by
    refine total2_pos (R0 := R0) (a := 17179869184) (n := n) (r := r + m) (z := z) ?_ s0 z0 hX (low2_mono mo r4 c1 r1 r3 r2) g0 ?_ (by norm_num) t
    · rw [c1]; exact xy_base (fun e => qf e.A c) Ds cw
    · rw [m1, pay, sum_sub, sum_sub, List.length_map, List.length_map, tl, li_len, ← e5]; push_cast; ring
  -- the edges
  have both {k : ℕ} (hk : k ∈ tbl (zR r wf Wm m Wi)) : k ∈ codes p.faces ++ (riN m Wi).map rcd ∧ k ^^^ 65 ∈ codes p.faces ++ (riN m Wi).map rcd := by
    rcases (H.mem.mp hk).2 with j | j
    · exact ⟨j, op _ j⟩
    · exact ⟨by have := op _ j; rwa [xor_xor65] at this, j⟩
  have ta : (R.tab.all fun e => nonneg e.p && ((codes p.faces).contains e.k || (codes p.faces).contains (Nat.xor e.k 65))) = true := by
    rw [ht, List.all_eq_true]
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    rw [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨?_, ?_⟩
    · unfold nonneg edJ
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨decide_eq_true (Nat.cast_nonneg _), decide_eq_true (Nat.cast_nonneg _), decide_eq_true (Nat.cast_nonneg _)⟩
    · rcases List.mem_append.mp (both hk).1 with j | j
      · exact .inl (List.contains_iff_mem.mpr j)
      · obtain ⟨e, he, i⟩ := List.mem_map.mp j
        exact .inr (List.contains_iff_mem.mpr (by have := X.opT e he; rwa [i] at this))
  have ca : ((codes p.faces).all fun c => R.tab.any fun t => Nat.beq t.k (key c)) = true := by
    rw [ht, List.all_eq_true]
    intro c hc
    have m : key c ∈ tbl (zR r wf Wm m Wi) := by
      refine H.mem.mpr ⟨ev_even.mpr ⟨key_lt (H.lt _ (List.mem_append_left _ hc)), key_even⟩, ?_⟩
      rw [key_eq]
      split_ifs
      · exact .inl (List.mem_append_left _ hc)
      · exact .inr (by rw [xor_xor65]; exact List.mem_append_left _ hc)
    exact List.any_eq_true.mpr ⟨_, List.mem_map_of_mem m, Nat.beq_eq.mpr rfl⟩
  have bl : Rim.bal2 R (loads p R.toRow) = true := by
    unfold Rim.bal2
    rw [hl, ht, List.all_eq_true]
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have ld := (H.ed k (H.mem.mp hk).1).ld
    rw [H.one _ (both hk).1, H.one _ (both hk).2] at ld
    rw [load_cast, decide_eq_true_eq, z0]
    show (at_ Prod.fst Prod.snd LL k : ℤ) ≤ (((dg (zR r wf Wm m Wi) k % 16384 : ℕ) : ℤ) - 8192 + z) + (((dg (zR r wf Wm m Wi) (k ^^^ 65) % 16384 : ℕ) : ℤ) - 8192 + z)
    omega
  -- the assembly
  have cl' : R.cls.map (fun e => (e.d, e.q)) = ds := by rw [hR]; exact clsS_map _ _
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
  have gr : grow 0 R.tab = true := by rw [ht]; exact grow' H
  have d1 : distinct 0 (p.degs.map fun q => Nat.div q.1 2) = true := distinct_of G2 fun _ _ => Nat.zero_testBit _
  have d2 : distinct 0 (codes p.faces) = true := distinct_of nd1 fun _ _ => Nat.zero_testBit _
  unfold Rim.rimOK Rim.shape2
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨cl', ?_, ?_, ?_, d1, d2, ?_, q0, gr, pa, sa⟩, ta, ca, lk, bl⟩, tp, kn, l1, l2⟩
  · rw [List.all_eq_true]
    intro e he
    obtain ⟨⟨b, -⟩, hx, hv, -⟩ := F1 e he
    rw [s0, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, Bool.not_eq_true', Bool.eq_false_iff]
    exact ⟨b, hv, fun j => hx (Nat.beq_eq.mp j)⟩
  · rw [s0, List.all_eq_true]
    intro i hi
    exact Nat.ble_eq.mpr (V1 i (List.mem_range.mp hi))
  · rw [List.all_eq_true]
    intro q hq
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
    have := G1 q hq
    rw [hC] at this
    exact this
  · rw [z0]; exact Nat.cast_nonneg _
end Lines.Forbid.G.Rr
end
#print axioms Lines.Forbid.G.Rr.rR3_ok
