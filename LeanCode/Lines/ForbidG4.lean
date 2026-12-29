import Lines.ForbidG3

/-! # The cheaper rows: the vertices -/

noncomputable section
open Finset
namespace Lines.Forbid.G

/-! ### One degree -/
theorem cV_cor {lo hi cw k s j d : ℕ} (k8 : k < 256) : cV lo hi cw k s j d = cor lo hi k (Nat.sub d k) (wV cw j) (pV cw j) s := by
  have e : cV lo hi cw k s j d = (1237940039285380274899124224 + k * pV cw j - k * c39 + (s - wV cw j) * e1V lo hi k d) - (wV cw j - s) * e2V lo hi k d := rfl
  have f : cor lo hi k (Nat.sub d k) (wV cw j) (pV cw j) s = if Nat.ble (wV cw j) s = true then (1237940039285380274899124224 + (k * pV cw j + (s - wV cw j) * e1V lo hi k d)) - k * c39
      else (1237940039285380274899124224 + k * pV cw j) - (k * c39 + (wV cw j - s) * e2V lo hi k d) := by unfold cor; rw [brec]; rfl
  have h : k * c39 ≤ 1237940039285380274899124224 := (Nat.mul_le_mul_right c39 (by omega : k ≤ 255)).trans (by decide)
  rw [e, f]
  generalize k * c39 = c at *
  generalize k * pV cw j = P at *
  split_ifs with t
  · have t := ble_iff.mp t
    rw [Nat.sub_eq_zero_of_le t, zero_mul]
    generalize (s - wV cw j) * e1V lo hi k d = x
    omega
  · have t : s ≤ wV cw j := by rw [ble_iff] at t; omega
    rw [Nat.sub_eq_zero_of_le t, zero_mul]
    generalize (wV cw j - s) * e2V lo hi k d = x
    omega
theorem cV_big {lo hi cw k s j d : ℕ} (k8 : k < 256) (hs : s < 65536) (hl : lo ≤ 1152921504606846976) : cV lo hi cw k s j d ≤ big := by
  have e : cV lo hi cw k s j d = (1237940039285380274899124224 + k * pV cw j - k * c39 + (s - wV cw j) * e1V lo hi k d) - (wV cw j - s) * e2V lo hi k d := rfl
  have p : pV cw j ≤ 1099511627775 * 10000000000 := Nat.mul_le_mul_right _ (Nat.and_le_right)
  have p : k * pV cw j ≤ 255 * (1099511627775 * 10000000000) := Nat.mul_le_mul (by omega) p
  have a : e1V lo hi k d ≤ 255 * 1152921504606846976 := by
    have : e1V lo hi k d = mx (k * lo) (4117748322795520 - (d - k) * hi) := rfl
    rw [this, mx_eq]
    exact max_le (Nat.mul_le_mul (by omega) hl) ((Nat.sub_le _ _).trans (by decide))
  have a : (s - wV cw j) * e1V lo hi k d ≤ 65535 * (255 * 1152921504606846976) := Nat.mul_le_mul (by omega) a
  rw [e]
  unfold big
  omega

/-! ### All degrees -/
theorem lowT_ge {lo hi s x : ℤ} {k : ℕ} {t : Cl → Bool} {B : ℤ} (h0 : x ≤ 10 ^ 60 + B) : ∀ {l : List Cl}, (∀ c ∈ l, t c = true → x ≤ corr lo hi s c k + B) → x ≤ lowT lo hi t s k l + B
  | [], _ => h0
  | c :: l, h => by
    have i := lowT_ge h0 (l := l) fun q hq => h q (List.mem_cons_of_mem _ hq)
    unfold lowT at *
    rw [List.foldr_cons]
    cases b : t c with
    | false => exact i
    | true =>
      rw [cond_true, ← sub_le_iff_le_add]
      exact le_min (by linarith [h c List.mem_cons_self b]) (by linarith)
/-- the class number `i` -/
theorem cls_get {ds : List Dg} {cw : ℕ} {c : Cl} (h : c ∈ clsS (mds ds) cw) : ∃ i < ds.length, c = ⟨(ds.getD i d0).d, (ds.getD i d0).m, (wV cw i : ℤ) - 32768, (Nat.land (Nat.shiftRight cw (56 * i + 16)) 1099511627775 : ℕ) - 549755813888⟩ := by
  rw [← coS_map] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have l : i < ds.length := by rwa [coS_len] at hi
  refine ⟨i, l, ?_⟩
  have g := coS_get (ds := ds) (e := cw) (o := 0) l
  rw [show Nat.shiftRight cw 0 = cw from rfl, List.getD_eq_getElem _ _ hi, Nat.zero_add, Nat.zero_add, Nat.add_comm 16] at g
  rw [g]; rfl
theorem mnL_le {f : ℕ → ℕ → ℕ → ℕ} : ∀ {l : List (ℕ × ℕ × ℕ)}, mnL l f ≤ big ∧ ∀ t ∈ l, mnL l f ≤ f t.1 t.2.1 t.2.2
  | [] => ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l => by
    have e : mnL (a :: l) f = min (f a.1 a.2.1 a.2.2) (mnL l f) := mn_eq _ _
    obtain ⟨h1, h2⟩ := mnL_le (f := f) (l := l)
    rw [e]
    refine ⟨(min_le_right _ _).trans h1, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h2 t ht)
theorem vrL_mem : ∀ {ds : List Dg} {o i : ℕ}, i < ds.length → (o + i, (ds.getD i d0).d, (ds.getD i d0).m) ∈ vrL ds o
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, o, 0, _ => List.mem_cons_self
  | a :: l, o, i + 1, h => by
    have k := vrL_mem (ds := l) (o := o + 1) (i := i) (Nat.lt_of_succ_lt_succ h)
    rw [show o + 1 + i = o + (i + 1) by ring] at k
    exact List.mem_cons_of_mem _ k
/-- what the family says about its degrees: `mnF` is the smallest value over all degrees, the degrees are `bs`, `bs + 1`, … -/
structure Vrs (mnF : Vr) (bs : ℕ) (ds : List Dg) : Prop where
  mn : ∀ f, mnF f = mnL (vrL ds 0) f
  bs : ∀ i < ds.length, (ds.getD i d0).d = bs + i

variable {lo hi C D Z N cw bs : ℕ} {mnF : Vr} {Ds : List Dg} {p : Pat} {R : Row}
theorem corr_cV (lh : lo ≤ hi) (hd : ∀ e ∈ mds Ds, e.1 * (lo * 10000000000) ≤ 4117748322926592 ∧ 4117748322795520 ≤ e.1 * (hi * 10000000000)) {i k s : ℕ} (hi' : i < Ds.length) (k8 : k < 256) (hk : k ≤ (Ds.getD i d0).d) :
    (cV (lo * 10000000000) (hi * 10000000000) cw k s i (Ds.getD i d0).d : ℤ) =
      corr lo hi ((s : ℤ) - 32768) ⟨(Ds.getD i d0).d, (Ds.getD i d0).m, (wV cw i : ℤ) - 32768, (Nat.land (Nat.shiftRight cw (56 * i + 16)) 1099511627775 : ℕ) - 549755813888⟩ k + 1237940039285380274899124224 := by
  have m : ((Ds.getD i d0).d, (Ds.getD i d0).m) ∈ mds Ds := List.mem_map.mpr ⟨Ds.getD i d0, by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _, rfl⟩
  obtain ⟨d1, d2⟩ := hd _ m
  rw [cV_cor k8]
  exact cor_ok (q := (Ds.getD i d0).m) hk k8 lh d1 d2 (by unfold wV; rw [mask16]; exact Nat.mod_lt _ (by decide))
theorem uV_eq (lo hi cw N b k s j d m : ℕ) : uV lo hi cw N b k s j d m = cV lo hi cw k s j d + (b200 * (b - d) + b200 * (1 - (m - dig 8 255 N d))) := rfl
theorem lVG_eq (mnF : Vr) (bs lo hi cw N b d0 : ℕ) (K : ℕ → Bool) (k s : ℕ) : lVG mnF bs lo hi cw N b d0 K k s = Tammes.FaceK.and2 (Nat.ble 1 k)
    (if Nat.beq d0 0 = true then Tammes.FaceK.and2 (Nat.ble k b) (K (mnF (uV lo hi cw N b k s))) else Tammes.FaceK.and2 (Nat.ble k d0) (K (cV lo hi cw k s (d0 - bs) d0))) := by
  unfold lVG; rw [brec, force_eq]; rfl
/-- one vertex -/
theorem lVG_ok (V : Vrs mnF bs Ds) (lh : lo ≤ hi) (hl : lo * 10000000000 ≤ 1152921504606846976) (hR : R.cls = clsS (mds Ds) cw) (hN : ∀ d, dig 8 255 N d = ndg p.degs d)
    (hd : ∀ e ∈ mds Ds, e.1 * (lo * 10000000000) ≤ 4117748322926592 ∧ 4117748322795520 ≤ e.1 * (hi * 10000000000)) {i b s : ℕ} {K : ℕ → Bool} (hB : b ≤ nb R i) (hs : s < 65536) (es : R.s.getD i 0 = (s : ℤ) - 32768) (k8 : nc p.faces i < 256)
    (h : lVG mnF bs (lo * 10000000000) (hi * 10000000000) cw N b (dgr p.degs i) K (nc p.faces i) s = true) : 1 ≤ nc p.faces i ∧ ∃ v, K v = true ∧ (v : ℤ) ≤ low lo hi p R i + 1237940039285380274899124224 := by
  rw [lVG_eq] at h
  obtain ⟨h1, h⟩ := and2_iff.mp h
  refine ⟨ble_iff.mp h1, ?_⟩
  have l : low lo hi p R i = lowT lo hi (may p R i) ((s : ℤ) - 32768) (nc p.faces i) (clsS (mds Ds) cw) := by rw [← es, ← hR]; rfl
  have bg {x : ℕ} (h : x ≤ big) : (x : ℤ) ≤ 10 ^ 60 + 1237940039285380274899124224 := by
    have : ((big : ℕ) : ℤ) = 10 ^ 60 + 1237940039285380274899124224 := by unfold big; norm_num
    rw [← this]; exact_mod_cast h
  rw [l]
  split_ifs at h with c
  · rw [V.mn] at h
    obtain ⟨h2, h⟩ := and2_iff.mp h
    have h2 := ble_iff.mp h2
    obtain ⟨m1, m2⟩ := mnL_le (f := uV (lo * 10000000000) (hi * 10000000000) cw N b (nc p.faces i) s) (l := vrL Ds 0)
    refine ⟨_, h, lowT_ge (bg m1) fun e he hm => ?_⟩
    obtain ⟨j, hj, rfl⟩ := cls_get he
    unfold may at hm
    rw [c, cond_true, Bool.and_eq_true, ble_iff, blt_iff] at hm
    dsimp only at hm
    have k := m2 _ (vrL_mem (o := 0) hj)
    dsimp only at k
    rw [zero_add] at k
    have u : uV (lo * 10000000000) (hi * 10000000000) cw N b (nc p.faces i) s j (Ds.getD j d0).d (Ds.getD j d0).m = cV (lo * 10000000000) (hi * 10000000000) cw (nc p.faces i) s j (Ds.getD j d0).d := by
      rw [uV_eq, hN, Nat.sub_eq_zero_of_le (hB.trans hm.1), Nat.sub_eq_zero_of_le (by omega : 1 ≤ (Ds.getD j d0).m - ndg p.degs (Ds.getD j d0).d), Nat.mul_zero, Nat.add_zero]
    rw [u] at k
    rw [← corr_cV lh hd hj k8 (h2.trans (hB.trans hm.1))]
    exact_mod_cast k
  · obtain ⟨h2, h⟩ := and2_iff.mp h
    have h2 := ble_iff.mp h2
    refine ⟨_, h, lowT_ge (bg (cV_big k8 hs hl)) fun e he hm => ?_⟩
    obtain ⟨j, hj, rfl⟩ := cls_get he
    unfold may at hm
    rw [Bool.eq_false_iff.mpr c, cond_false, beq_iff] at hm
    dsimp only at hm
    have j' : dgr p.degs i - bs = j := by rw [hm, V.bs j hj]; omega
    rw [j', hm, corr_cV lh hd hj k8 (hm ▸ h2)]
theorem lpVG_ok (V : Vrs mnF bs Ds) (lh : lo ≤ hi) (hl : lo * 10000000000 ≤ 1152921504606846976) (hR : R.cls = clsS (mds Ds) cw)
    (hC : ∀ v, dig 8 255 C v = nc p.faces v) (hD : ∀ v, dig 8 255 D v = dgr p.degs v) (hB : ∀ v, edN Z v ≤ nb R v) (hN : ∀ d, dig 8 255 N d = ndg p.degs d)
    (hd : ∀ e ∈ mds Ds, e.1 * (lo * 10000000000) ≤ 4117748322926592 ∧ 4117748322795520 ≤ e.1 * (hi * 10000000000)) {K : ℕ → Bool} : ∀ {r W i X : ℕ},
    (∀ j < r, R.s.getD (i + j) 0 = ((vN r W).getD j 0 : ℤ) - 32768) → lpVG mnF bs (lo * 10000000000) (hi * 10000000000) cw N C D Z K r W i X = true →
    (∀ j < r, 1 ≤ nc p.faces (i + j)) ∧ ∃ X', K X' = true ∧ (X' : ℤ) ≤ X + ∑ j ∈ range r, (low lo hi p R (i + j) + 1237940039285380274899124224)
  | 0, W, i, X, _, h => ⟨fun _ h => absurd h (Nat.not_lt_zero _), X, h, by rw [sum_range_zero, add_zero]⟩
  | r + 1, W, i, X, hs, h => by
    have h : lVG mnF bs (lo * 10000000000) (hi * 10000000000) cw N (edN Z i) (dig 8 255 D i) (fun v => lpVG mnF bs (lo * 10000000000) (hi * 10000000000) cw N C D Z K r (Nat.shiftRight W 16) (i + 1) (X + v))
      (dig 8 255 C i) (Nat.land W 65535) = true := h
    have s0 := hs 0 (Nat.succ_pos r)
    have s0 : R.s.getD i 0 = (Nat.land W 65535 : ℕ) - 32768 := s0
    rw [hC, hD] at h
    obtain ⟨n1, v, j1, j2⟩ := lVG_ok V lh hl hR hN hd (hB i) (by rw [mask16]; exact Nat.mod_lt _ (by decide)) s0 (by rw [← hC]; exact dig8_lt C i) h
    obtain ⟨i1, X', i2, i3⟩ := lpVG_ok V lh hl hR hC hD hB hN hd (fun j hj => by
      have k := hs (j + 1) (by omega)
      rw [show i + 1 + j = i + (j + 1) by ring, k]; rfl) j1
    refine ⟨fun j hj => ?_, X', i2, i3.trans ?_⟩
    · cases j with
      | zero => exact n1
      | succ j => rw [show i + (j + 1) = i + 1 + j by ring]; exact i1 j (by omega)
    · rw [sum_range_succ' _ r]
      have e (j : ℕ) : i + 1 + j = i + (j + 1) := by ring
      simp only [e]
      push_cast
      rw [add_zero]
      linarith
end Lines.Forbid.G
end
#print axioms Lines.Forbid.G.lpVG_ok
