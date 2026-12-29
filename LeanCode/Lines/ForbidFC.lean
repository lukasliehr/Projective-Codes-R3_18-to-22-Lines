import Lines.ForbidF

/-! # The shared numbers of a family: the triangles outside the pattern

`comF_ok`: the test `comF` for the largest numbers of a family proves `miss` for every class. -/

noncomputable section
open Finset
namespace Lines.Forbid
open Tammes.CertK.Blk (Bk Sd)
open Tammes.CertK

/-! ### Fewer points have fewer triangles -/
/-- the same degree with the same prices, not more points -/
def Le (a b : Cl) : Prop := a.d = b.d ∧ a.q ≤ b.q ∧ a.w = b.w ∧ a.P = b.P
theorem fits_mono {x y z x' y' z' : Cl} (hx : Le x' x) (hy : Le y' y) (hz : Le z' z) (h : fits x' y' z' = true) : fits x y z = true := by
  unfold fits at h ⊢
  dsimp only at h ⊢
  obtain ⟨x1, x2, -⟩ := hx
  obtain ⟨y1, y2, -⟩ := hy
  obtain ⟨z1, z2, -⟩ := hz
  rw [x1, y1, z1] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h ⊢
  exact ⟨h.1.trans x2, h.2.1.trans y2, h.2.2.trans z2⟩
variable {L : List Bk} {p0 : Poly} {z0 : ℤ}
theorem side0_mono {x y x' y' : Cl} (hx : Le x' x) (hy : Le y' y) : side0 p0 z0 x' y' = side0 p0 z0 x y := by unfold side0; rw [hx.2.2.1, hy.2.2.1]
theorem miss3_mono {x y x' y' : Cl} (hx : Le x' x) (hy : Le y' y) {l l' : List Cl} (hl : List.Forall₂ Le l' l) (h : miss3 L p0 z0 x y l = true) : miss3 L p0 z0 x' y' l' = true := by
  unfold miss3 at h ⊢
  induction hl with
  | nil => rfl
  | cons hz hl ih =>
    rw [List.all_cons, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih h.2⟩
    have k := h.1
    rw [Bool.or_eq_true, Bool.not_eq_true'] at k ⊢
    rcases k with k | k
    · left
      rw [Bool.eq_false_iff] at k ⊢
      exact fun j => k (fits_mono hx hy hz j)
    · right
      rw [side0_mono hx hy, side0_mono hy hz, side0_mono hz hx, hx.2.2.2, hy.2.2.2, hz.2.2.2]; exact k
theorem miss2_mono {x x' : Cl} (hx : Le x' x) {l l' : List Cl} (hl : List.Forall₂ Le l' l) (h : miss2 L p0 z0 x l = true) : miss2 L p0 z0 x' l' = true := by
  induction hl with
  | nil => rfl
  | cons hz hl ih =>
    unfold miss2 at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨miss3_mono hx hz (.cons hz hl) h.1, ih h.2⟩
theorem miss_mono {l l' : List Cl} (hl : List.Forall₂ Le l' l) (h : miss L p0 z0 l = true) : miss L p0 z0 l' = true := by
  induction hl with
  | nil => rfl
  | cons hz hl ih =>
    unfold miss at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨miss2_mono hz (.cons hz hl) h.1, ih h.2⟩
theorem cls_le {f g : Dg → ℕ} : ∀ {l : List Dg} {W : ℕ}, (∀ e ∈ l, f e ≤ g e) → List.Forall₂ Le (clsS (l.map fun e => (e.d, f e)) W) (clsS (l.map fun e => (e.d, g e)) W)
  | [], _, _ => .nil
  | e :: _, _, h => .cons ⟨rfl, h e List.mem_cons_self, rfl, rfl⟩ (cls_le fun q hq => h q (List.mem_cons_of_mem _ hq))

/-! ### The packed test -/
def coN (x : CO) : Cl := ⟨x.d, x.q, (x.w : ℤ) - 32768, (x.P : ℤ) - 549755813888⟩
def coS : List Dg → ℕ → List CO
  | [], _ => []
  | e :: l, W => ⟨e.d, e.m, Nat.land W 65535, Nat.land (Nat.shiftRight W 16) 1099511627775⟩ :: coS l (Nat.shiftRight W 56)
theorem coS_map : ∀ (ds : List Dg) (W : ℕ), (coS ds W).map coN = clsS (mds ds) W
  | [], _ => rfl
  | e :: l, W => congrArg (List.cons _) (coS_map l (Nat.shiftRight W 56))
theorem coS_len : ∀ (ds : List Dg) (W : ℕ), (coS ds W).length = ds.length
  | [], _ => rfl
  | _ :: l, W => congrArg Nat.succ (coS_len l (Nat.shiftRight W 56))
def d0 : Dg := ⟨0, 0, 0⟩
/-- the degree number `i` -/
def coG (ds : List Dg) (e i : ℕ) : CO := ⟨(ds.getD i d0).d, (ds.getD i d0).m, wO e i, pO e i⟩
theorem coS_get : ∀ {ds : List Dg} {e o i : ℕ}, i < ds.length → (coS ds (Nat.shiftRight e o)).getD i ⟨0, 0, 0, 0⟩ =
    ⟨(ds.getD i d0).d, (ds.getD i d0).m, Nat.land (Nat.shiftRight e (o + 56 * i)) 65535, Nat.land (Nat.shiftRight e (o + 16 + 56 * i)) 1099511627775⟩
  | [], _, _, i, h => absurd h (Nat.not_lt_zero i)
  | a :: l, e, o, 0, _ => by
    show (CO.mk a.d a.m (Nat.land (Nat.shiftRight e o) 65535) (Nat.land (Nat.shiftRight (Nat.shiftRight e o) 16) 1099511627775)) = _
    rw [show Nat.shiftRight (Nat.shiftRight e o) 16 = Nat.shiftRight e (o + 16) from (Nat.shiftRight_add e o 16).symm]; rfl
  | a :: l, e, o, i + 1, h => by
    have k := coS_get (ds := l) (e := e) (o := o + 56) (i := i) (Nat.lt_of_succ_lt_succ h)
    rw [show Nat.shiftRight e (o + 56) = Nat.shiftRight (Nat.shiftRight e o) 56 from Nat.shiftRight_add e o 56] at k
    show (coS l (Nat.shiftRight (Nat.shiftRight e o) 56)).getD i _ = _
    rw [k, show o + 56 + 56 * i = o + 56 * (i + 1) by ring, show o + 56 + 16 + 56 * i = o + 16 + 56 * (i + 1) by ring]; rfl

/-! ### All triples -/
/-- the triangle `x y z` -/
def Tri (L : List Bk) (p0 : Poly) (z0 : ℤ) (x y z : Cl) : Prop := fits x y z = true → tileOK L (side0 p0 z0 x y) (side0 p0 z0 y z) (side0 p0 z0 z x) (x.P + y.P + z.P) = true
theorem miss3_of {x y d : Cl} {l : List Cl} (h : ∀ k < l.length, Tri L p0 z0 x y (l.getD k d)) : miss3 L p0 z0 x y l = true := by
  unfold miss3
  rw [List.all_eq_true]
  intro z hz
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  have := h k hk
  rw [List.getD_eq_getElem _ _ hk] at this
  rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  by_cases f : fits x y l[k] = true
  · exact .inr (this f)
  · exact .inl f
theorem miss2_of {x d : Cl} : ∀ {l : List Cl}, (∀ j k, j ≤ k → k < l.length → Tri L p0 z0 x (l.getD j d) (l.getD k d)) → miss2 L p0 z0 x l = true
  | [], _ => rfl
  | y :: l, h => by
    show (miss3 L p0 z0 x y (y :: l) && miss2 L p0 z0 x l) = true
    rw [miss3_of (y := y) (d := d) fun k hk => h 0 k (Nat.zero_le _) hk, miss2_of (d := d) fun j k jk hk => h (j + 1) (k + 1) (Nat.succ_le_succ jk) (Nat.succ_lt_succ hk)]; rfl
theorem miss_of {d : Cl} : ∀ {l : List Cl}, (∀ i j k, i ≤ j → j ≤ k → k < l.length → Tri L p0 z0 (l.getD i d) (l.getD j d) (l.getD k d)) → miss L p0 z0 l = true
  | [], _ => rfl
  | x :: l, h => by
    show (miss2 L p0 z0 x (x :: l) && miss L p0 z0 l) = true
    rw [miss2_of (x := x) (d := d) fun j k jk hk => h 0 j k (Nat.zero_le _) jk hk, miss_of (d := d) fun i j k ij jk hk => h (i + 1) (j + 1) (k + 1) (Nat.succ_le_succ ij) (Nat.succ_le_succ jk) (Nat.succ_lt_succ hk)]; rfl
/-- the formula `tr` tests all triples that fit -/
def Trs (tr : Tr) (ds : List Dg) : Prop := ∃ l, trOK ds l = true ∧ ∀ f, tr f = trL l f
theorem trL_ok {f : ℕ → ℕ → ℕ → Bool} : ∀ {l : List (ℕ × ℕ × ℕ)}, trL l f = true → ∀ t ∈ l, f t.1 t.2.1 t.2.2 = true
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, h, t, ht => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h1
    · exact trL_ok h2 t ht
theorem Trs.all {tr : Tr} {ds : List Dg} (h : Trs tr ds) {f : ℕ → ℕ → ℕ → Bool} (k : tr f = true) {i j l : ℕ} (ij : i ≤ j) (jl : j ≤ l) (hl : l < ds.length) (ft : fit ds i j l = true) : f i j l = true := by
  obtain ⟨L, h1, h2⟩ := h
  rw [h2] at k
  refine trL_ok k (i, j, l) ?_
  unfold trOK at h1
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h1 i (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega))) l (List.mem_range.mpr hl)
  rw [ft, Nat.ble_eq.mpr ij, Nat.ble_eq.mpr jl] at t
  exact List.contains_iff_mem.mp (by simpa using t)
theorem two34 (m A : ℕ) (hA : A ≤ 65535) (c d : ℕ) (hc : c = 262144) (hd : d = 17179869184) (h : d ≤ m + c * A) : 0 < m := by subst hc; subst hd; omega
theorem fin_big {m A : ℕ} {f g h : Sd → ℕ} (k : fin1 L m A f g h = true) : 0 < m := by
  unfold fin1 fin2 at k
  obtain ⟨h1, k⟩ := and2_iff.mp k
  have h1 := ble_iff.mp h1
  exact two34 m A h1 _ _ rfl rfl (ble_iff.mp (and2_iff.mp k).1)
theorem side_sN {z h n q w v : ℕ} (hz : z ≤ 16383) : sN (w + v + h) (16384 - z) n q = mk (((w : ℤ) - 32768) + ((v : ℤ) - 32768)) ((h : ℤ), (n : ℤ), (q : ℤ)) (-(z : ℤ)) := by
  have e1 : ((w + v + h : ℕ) : ℤ) - 65536 = ((w : ℤ) - 32768) + ((v : ℤ) - 32768) + h := by push_cast; ring
  have e2 : ((16384 - z : ℕ) : ℤ) - 16384 = -(z : ℤ) := by rw [Nat.cast_sub (hz.trans (by norm_num))]; push_cast; ring
  unfold sN mk
  rw [e1, e2]
theorem cT_ok {z h n q : ℕ} (hz : z ≤ 16383) (hn : n < 16384) (hq : q < 16384) {x y e : CO} (k : cT L (16384 - z) h n q x y e = true) :
    tileOK L (side0 (h, n, q) (z : ℕ) (coN x) (coN y)) (side0 (h, n, q) (z : ℕ) (coN y) (coN e)) (side0 (h, n, q) (z : ℕ) (coN e) (coN x)) ((coN x).P + (coN y).P + (coN e).P) = true := by
  unfold cT at k
  rw [sF_eq, sF_eq, sF_eq] at k
  have k : fin1 L (x.P + (y.P + e.P) - 1632087572480) (nab (sN (x.w + y.w + h) (16384 - z) n q) + (nab (sN (y.w + e.w + h) (16384 - z) n q) + nab (sN (e.w + x.w + h) (16384 - z) n q))) (gs (sN (x.w + y.w + h) (16384 - z) n q))
    (gs (sN (y.w + e.w + h) (16384 - z) n q)) (gs (sN (e.w + x.w + h) (16384 - z) n q)) = true := k
  have b := fin_big k
  have e1 (x y : CO) : side0 ((h : ℤ), (n : ℤ), (q : ℤ)) (z : ℕ) (coN x) (coN y) = sN (x.w + y.w + h) (16384 - z) n q := (side_sN hz).symm
  rw [e1, e1, e1]
  have sm (w : ℕ) : small (sN w (16384 - z) n q) = true := small_sN (by omega) (by omega) hn hq
  refine fin_ok (sm _) (sm _) (sm _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) k ?_
  unfold coN
  dsimp only
  omega

theorem vO_comm (e i j : ℕ) : vO e i j = vO e j i := by
  show wO e i + wO e j + _ = wO e j + wO e i + _
  rw [Nat.add_comm (wO e i)]
theorem tO_ok {B : Bk} {ds : List Dg} {e i j k : ℕ} (h : tO B e i j k = true) :
    cT [B] (16384 - Nat.land e 65535) (Nat.land (Nat.shiftRight e 16) 16383) (Nat.land (Nat.shiftRight e 30) 16383) (Nat.land (Nat.shiftRight e 44) 16383) (coG ds e i) (coG ds e j) (coG ds e k) = true := by
  unfold cT
  rw [sF_new, sF_new, sF_new]
  refine tR1_ok ?_
  have h : tR1 B (pO e i + (pO e j + pO e k) - 1632087572480) (aO e i j + (aO e j k + aO e i k)) (sO e i j B.a + (sO e j k B.b + sO e i k B.c)) = true := h
  have e1 : aO e i k = aO e k i := by unfold aO; rw [vO_comm]
  have e2 : sO e i k = sO e k i := by funext q; unfold sO; rw [vO_comm]
  rw [e1, e2] at h
  exact h
/-- **The shared numbers of a family** -/
theorem comF_ok {B : Bk} {I k : ℕ} {Ds : List Dg} (Fm : Fam I k Ds) {tr : Tr} (ht : Trs tr Ds) {e : ℕ} (h : comF B tr e = true) {c : ℕ} (hc : c < k) :
    miss [B] (polN (Nat.land (Nat.shiftRight e 16) 4398046511103)) (Nat.land e 65535 : ℕ) (clsS (dsF Ds c) (Nat.shiftRight e 58)) = true := by
  unfold comF at h
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  have h1 := ble_iff.mp h1
  have p : polN (Nat.land (Nat.shiftRight e 16) 4398046511103) = (((Nat.land (Nat.shiftRight e 16) 16383 : ℕ) : ℤ), ((Nat.land (Nat.shiftRight e 30) 16383 : ℕ) : ℤ), ((Nat.land (Nat.shiftRight e 44) 16383 : ℕ) : ℤ)) := by
    unfold polN
    rw [mask42, mask14, mask14, mask14, shr, shr, shr]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> norm_num <;> omega
  rw [p]
  refine miss_mono (cls_le fun e he => (Fm.dg e he).2.2 c hc) ?_
  show miss [B] _ _ (clsS (mds Ds) (Nat.shiftRight e 58)) = true
  rw [← coS_map]
  refine miss_of (d := coN ⟨0, 0, 0, 0⟩) fun i j l ij jl hl => ?_
  rw [List.length_map, coS_len] at hl
  have g (i : ℕ) (hi : i < Ds.length) : ((coS Ds (Nat.shiftRight e 58)).map coN).getD i (coN ⟨0, 0, 0, 0⟩) = coN (coG Ds e i) := by
    rw [List.getD_map, coS_get hi]; rfl
  rw [g i (by omega), g j (by omega), g l hl]
  intro ft
  exact cT_ok h1 (by rw [mask14]; exact Nat.mod_lt _ (by decide)) (by rw [mask14]; exact Nat.mod_lt _ (by decide)) (tO_ok (ht.all h2 ij jl hl ft))
end Lines.Forbid
end
