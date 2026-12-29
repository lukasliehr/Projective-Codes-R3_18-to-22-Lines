import Lines.TriStT

/-! # The whole step in the lanes

`run_data`: from `Stp.run = true`: the data `TD` of every triangle with `TriOk` for every row, and the sums `Pf`, `Nf` that the last test and the new ends use. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set
open Tammes.Loc.K.Ps (fc nd ones col mm mn2 HB B pk wo pk_add pk_mul pk_one pk_sub pk_cons pk_nil pk_congr nadd nmul nsub mm_eq mn2_eq ones_eq col_eq wo_lt HB_eq B_eq B_two HB_pos)

variable {l : List ℕ}

/-! ## the columns -/

theorem wo14 (v W : ℕ) : wo 14 v W < 16384 := Nat.mod_lt _ (by norm_num)
theorem col14 (v : ℕ) (l : List ℕ) : col 14 v l = pk l (wo 14 v) := col_eq 14 v l
theorem zero_pk (l : List ℕ) : (0:ℕ) = pk l fun _ => 0 := by simpa using pk_mul 0 l fun _ => 0

theorem absW_eq {f : ℕ → ℕ} (hf : ∀ W ∈ l, f W < 16384) (k : ℕ → Bool) : absW (HB * ones l) (8192 * ones l) (pk l f) k = k (pk l fun W => abs1 (f W)) := by
  unfold absW
  rw [mn2_eq, pk_one 8192, mm_eq (fun W hW => small_HB ((hf W hW).le.trans (by norm_num))) (fun _ _ => small_HB (by norm_num)), fcE, nsub, pk_sub fun W _ => min_le_max]
  rfl

theorem cols_eq : ∀ (vs : List ℕ) (k : List ℕ → List ℕ → ℕ → Bool), cols (HB * ones l) (8192 * ones l) 14 l vs k =
    k (vs.map fun v => pk l (wo 14 v)) (vs.map fun v => pk l fun W => abs1 (wo 14 v W)) (pk l fun W => (vs.map fun v => wo 14 v W).sum)
  | [], k => by
    show k [] [] 0 = _
    rw [zero_pk l]; rfl
  | v :: vs, k => by
    unfold cols
    rw [fcE, col14, absW_eq fun W _ => wo14 v W, cols_eq vs, fcE, nadd, pk_add]
    simp only [List.map_cons, List.sum_cons, add_comm]

theorem colsL_eq (s : ℕ) : ∀ (vs : List ℕ) (k : List ℕ → Bool), colsL 14 s l vs k = k (vs.map fun v => pk l fun W => s * wo 14 v W)
  | [], _ => rfl
  | v :: vs, k => by
    unfold colsL
    rw [fcE, col14, nmul, pk_mul, colsL_eq s vs]; rfl

theorem getI_eq (st : List Iv) (i : ℕ) (k : ℕ → ℕ → Bool) : getI st i k = k (st.getD i ⟨0, 0⟩).lo (st.getD i ⟨0, 0⟩).hi := by
  unfold getI; rcases st.getD i ⟨0, 0⟩ with ⟨a, b⟩; simp only [fcE]
theorem getR_eq (tab : List Rf) (i : ℕ) (k : Rf → Bool) : getR tab i k = k (tab.getD i ⟨0, 0, 0, 0, 0, false⟩) := by
  unfold getR; rcases tab.getD i ⟨0, 0, 0, 0, 0, false⟩ with ⟨a, b, c, d, e, o⟩; rfl

theorem okI_sound {a b : ℕ} (h : okI ⟨a, b⟩ = true) : IvOk a b := by
  unfold okI at h
  simp only [ndE, Nat.ble_eq] at h
  exact h

/-- the number of a side plus `q`, with the sign of the triangle -/
def sl (f : Bool) (q L : ℕ) : ℕ := cond f L (2 * q - L)
theorem side_eq {o : Cst} {q : ℕ} (e : o.H1 = pk l fun _ => q) (f : Bool) {L : ℕ → ℕ} (hL : ∀ W ∈ l, L W ≤ 2 * q) (k : ℕ → Bool) : side o f (pk l L) k = k (pk l fun W => sl f q (L W)) := by
  cases f
  · show k (Nat.sub (Nat.mul 2 o.H1) (pk l L)) = _
    rw [e, nsub, nmul, pk_mul, pk_sub hL]; rfl
  · rfl

/-- the table of the fixed directions -/
def tabOk (tab : List Rf) : Bool := (List.range 16).all fun i => rfOk i (tab.getD i ⟨0, 0, 0, 0, 0, false⟩)
theorem tabOk_sound {tab : List Rf} (h : tabOk tab = true) (i : ℕ) : RfOk (tab.getD (Nat.mod i 16) ⟨0, 0, 0, 0, 0, false⟩) (Nat.mod i 16) :=
  rfOk_sound (List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.mod_lt _ (by norm_num))))

/-! ## a triangle -/
def loN (st : List Iv) (e : ℕ) : ℕ := (st.getD e ⟨0, 0⟩).lo
def hiN (st : List Iv) (e : ℕ) : ℕ := (st.getD e ⟨0, 0⟩).hi

/-- the numbers of a triangle; the last ones for every row -/
structure TD where
  t : Tr
  C : Bool → Bool → Bool → Corn
  sm : ℕ
  tx : ℕ
  ty : ℕ
  tz : ℕ
  V : ℕ → Vals
  ma : ℕ → ℕ
  mb : ℕ → ℕ
  mc : ℕ → ℕ

def TD.cor (st : List Iv) (D : TD) (W : ℕ) : ℕ :=
  corrT (loN st D.t.x) (hiN st D.t.x) (loN st D.t.y) (hiN st D.t.y) (loN st D.t.z) (hiN st D.t.z) (wo 14 D.t.a W) (wo 14 D.t.b W) (wo 14 D.t.c W) D.sm D.tx D.ty D.tz (D.ma W) (D.mb W) (D.mc W)
def TD.co (st : List Iv) (D : TD) (W : ℕ) : ℕ := D.cor st W + 85899345920 * (abs1 (wo 14 D.t.a W) + abs1 (wo 14 D.t.b W) + abs1 (wo 14 D.t.c W))
def TD.recs (l : List ℕ) (D : TD) : List Rec :=
  [⟨pk l fun W => (D.V W).x0, pk l fun W => (D.V W).x1⟩, ⟨pk l fun W => (D.V W).y0, pk l fun W => (D.V W).y1⟩, ⟨pk l fun W => (D.V W).z0, pk l fun W => (D.V W).z1⟩]

/-- what is known of a triangle in the row `W`; `s2`: the unit of the numbers of the edges -/
structure TriOk (n s2 : ℕ) (st : List Iv) (D : TD) (W : ℕ) : Prop where
  num : TriNum (loN st D.t.x) (hiN st D.t.x) (loN st D.t.y) (hiN st D.t.y) (loN st D.t.z) (hiN st D.t.z) (wo 14 D.t.a W) (wo 14 D.t.b W) (wo 14 D.t.c W) D.C D.sm D.tx D.ty D.tz (D.ma W) (D.mb W) (D.mc W)
  ends : EndsOk (vl D.C (s2 * 8192) (wo 14 D.t.a W) (wo 14 D.t.b W) (wo 14 D.t.c W) (sl D.t.f (s2 * 8192) (s2 * wo 14 (n + D.t.x) W)) (sl D.t.g (s2 * 8192) (s2 * wo 14 (n + D.t.y) W))
    (sl D.t.h (s2 * 8192) (s2 * wo 14 (n + D.t.z) W))) (D.V W)
  cor : D.cor st W ≤ 2 ^ 125

/-- the numbers of the lines and edges are in range -/
def TrIn (n E : ℕ) (t : Tr) : Prop := t.a < n ∧ t.b < n ∧ t.c < n ∧ t.x < E ∧ t.y < E ∧ t.z < E

section
variable {tab : List Rf} (tb : tabOk tab = true) {n E s2 g0 : ℕ} (hs : s2 ≤ 2 ^ 40) {cw ca cl : List ℕ} (hw : ∀ v < n, cw.getD v 0 = pk l (wo 14 v)) (ha : ∀ v < n, ca.getD v 0 = pk l fun W => abs1 (wo 14 v W))
  (hl : ∀ e < E, cl.getD e 0 = pk l fun W => s2 * wo 14 (n + e) W) {st : List Iv}
include tb hs hw ha hl

theorem tri_sound {t : Tr} (ht : TrIn n E t) {j s : ℕ} {pf nf : ℕ → ℕ} {k : Rec → Rec → Rec → ℕ → ℕ → ℕ → Bool}
    (h : tri tri2 ⟨HB * ones l, ones l, 8192, pk l fun _ => s2 * 8192, pk l fun _ => 1152815951490580480, g0⟩ tab cw ca cl st t j s (pk l pf) (pk l nf) k = true) :
    ∃ (D : TD) (s' : ℕ), D.t = t ∧ (∀ W ∈ l, TriOk n s2 st D W) ∧
      k ⟨pk l fun W => (D.V W).x0, pk l fun W => (D.V W).x1⟩ ⟨pk l fun W => (D.V W).y0, pk l fun W => (D.V W).y1⟩ ⟨pk l fun W => (D.V W).z0, pk l fun W => (D.V W).z1⟩ s'
        (pk l fun W => pf W + (D.V W).m) (pk l fun W => nf W + D.co st W) = true := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
  have L2 (v W : ℕ) : s2 * wo 14 v W ≤ 2 * (s2 * 8192) := by
    have := Nat.mul_le_mul_left s2 (wo14 v W).le
    omega
  have S2 (f : Bool) (v W : ℕ) : sl f (s2 * 8192) (s2 * wo 14 v W) ≤ 2 ^ 55 := by
    have := L2 v W
    cases f <;> simp only [sl, cond] <;> omega
  unfold tri at h
  simp only [getI_eq, ndE, fcE, getR_eq] at h
  obtain ⟨i1, i2, i3, h⟩ := h
  rw [hw _ t1, hw _ t2, hw _ t3, ha _ t1, ha _ t2, ha _ t3, hl _ t4, hl _ t5, hl _ t6] at h
  rw [side_eq rfl _ (fun W _ => L2 _ W)] at h
  rw [side_eq rfl _ (fun W _ => L2 _ W)] at h
  rw [side_eq rfl _ (fun W _ => L2 _ W)] at h
  obtain ⟨C, sm, tx, ty, tz, s', V, ma, mb, mc, ok, h⟩ := tri2_sound (tabOk_sound tb _) (tabOk_sound tb _) (tabOk_sound tb _) (tabOk_sound tb _) (tabOk_sound tb _) (tabOk_sound tb _)
    (okI_sound i1) (okI_sound i2) (okI_sound i3) (by omega : s2 * 8192 ≤ 2 ^ 55) (fun W _ => wo14 _ W) (fun W _ => wo14 _ W) (fun W _ => wo14 _ W) (fun W _ => S2 _ _ W) (fun W _ => S2 _ _ W) (fun W _ => S2 _ _ W) h
  exact ⟨⟨t, C, sm, tx, ty, tz, V, ma, mb, mc⟩, s', rfl, fun W hW => ⟨(ok W hW).1, (ok W hW).2.1, (ok W hW).2.2⟩, h⟩

theorem tris_sound : ∀ (T : List Tr) (_ : ∀ t ∈ T, TrIn n E t) {j s : ℕ} {pf nf : ℕ → ℕ} {k : List Rec → ℕ → ℕ → Bool}
    (_ : tris tri2 ⟨HB * ones l, ones l, 8192, pk l fun _ => s2 * 8192, pk l fun _ => 1152815951490580480, g0⟩ tab cw ca cl st T j s (pk l pf) (pk l nf) k = true),
    ∃ Ds : List TD, Ds.map TD.t = T ∧ (∀ D ∈ Ds, ∀ W ∈ l, TriOk n s2 st D W) ∧
      k (Ds.flatMap (TD.recs l)) (pk l fun W => pf W + (Ds.map fun D => (D.V W).m).sum) (pk l fun W => nf W + (Ds.map fun D => D.co st W).sum) = true
  | [], _, _, _, _, _, _, h => ⟨[], rfl, by simp, by simp only [List.map_nil, List.sum_nil, Nat.add_zero, List.flatMap_nil]; exact h⟩
  | t :: T, hT, j, s, pf, nf, k, h => by
    change tri tri2 _ tab cw ca cl st t (Nat.mod j 16777216) s (pk l pf) (pk l nf) (fun ex ey ez s P N => fc (Nat.shiftRight j 24) fun j => tris tri2 _ tab cw ca cl st T j s P N fun R P N => k (ex :: ey :: ez :: R) P N) = true at h
    obtain ⟨D, s', e, ok, h⟩ := tri_sound tb hs hw ha hl (hT t List.mem_cons_self) h
    rw [fcE] at h
    obtain ⟨Ds, e', ok', h⟩ := tris_sound T (fun t ht => hT t (List.mem_cons_of_mem _ ht)) h
    refine ⟨D :: Ds, by rw [List.map_cons, e, e'], fun D' hD => ?_, ?_⟩
    · rcases List.mem_cons.mp hD with rfl | hD
      · exact ok
      · exact ok' D' hD
    · simpa only [List.flatMap_cons, List.map_cons, List.sum_cons, TD.recs, List.cons_append, List.nil_append, add_assoc] using h
end

/-! ## the sums -/
/-- what the program subtracts from: `2^30` times the least values, plus `8192 n 2 π` from below -/
def Pf (n : ℕ) (Ds : List TD) (W : ℕ) : ℕ := 1073741824 * (Ds.map fun D => (D.V W).m).sum + n * 8192 * 28976077832308491369
/-- what is subtracted -/
def Nf (n s2 : ℕ) (st : List Iv) (Ds : List TD) (W : ℕ) : ℕ :=
  (Ds.map fun D => D.co st W).sum + 28976077832308491370 * ((List.range n).map fun v => wo 14 v W).sum + Ds.length * 1073741824 * (1152921504606846976 + 24576 * s2)

theorem isSide_sound {i : ℕ} : ∀ {Ds : List TD} {p : ℕ}, isSide (Ds.map TD.t) i p = true → ∃ (D1 : List TD) (D : TD) (D2 : List TD), Ds = D1 ++ D :: D2 ∧
      ((i = D.t.x ∧ (Ds.flatMap (TD.recs l)).getD p ⟨0, 0⟩ = ⟨pk l fun W => (D.V W).x0, pk l fun W => (D.V W).x1⟩) ∨
       (i = D.t.y ∧ (Ds.flatMap (TD.recs l)).getD p ⟨0, 0⟩ = ⟨pk l fun W => (D.V W).y0, pk l fun W => (D.V W).y1⟩) ∨
       (i = D.t.z ∧ (Ds.flatMap (TD.recs l)).getD p ⟨0, 0⟩ = ⟨pk l fun W => (D.V W).z0, pk l fun W => (D.V W).z1⟩))
  | [], p, h => by simp [isSide] at h
  | D :: Ds, p, h => by
    change Bool.rec (motive := fun _ => Bool) (Nat.beq i (Nat.rec D.t.x (fun q _ => Nat.rec D.t.y (fun _ _ => D.t.z) q) p)) (isSide (Ds.map TD.t) i (Nat.sub p 3)) (Nat.ble 3 p) = true at h
    by_cases q : 3 ≤ p
    · rw [Nat.ble_eq.mpr q] at h
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 3 := ⟨p - 3, by omega⟩
      obtain ⟨D1, D', D2, e, r⟩ := isSide_sound (p := p') h
      refine ⟨D :: D1, D', D2, by rw [e]; rfl, ?_⟩
      have : ((D :: Ds).flatMap (TD.recs l)).getD (p' + 3) ⟨0, 0⟩ = (Ds.flatMap (TD.recs l)).getD p' ⟨0, 0⟩ := by simp [TD.recs]
      rw [this]; exact r
    · have b : Nat.ble 3 p = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact q
      rw [b] at h
      refine ⟨[], D, Ds, rfl, ?_⟩
      have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact .inl ⟨Nat.eq_of_beq_eq_true h, by simp [TD.recs]⟩
      · exact .inr (.inl ⟨Nat.eq_of_beq_eq_true h, by simp [TD.recs]⟩)
      · exact .inr (.inr ⟨Nat.eq_of_beq_eq_true h, by simp [TD.recs]⟩)

theorem upsOk_sound {T : List Tr} : ∀ {L : List Up}, upsOk T L = true → ∀ u ∈ L, isSide T u.i u.p = true
  | [], _ => by simp
  | u :: L, h => by
    change nd (fc u.p fun p => isSide T u.i p) (upsOk T L) = true at h
    rw [ndE, fcE] at h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact upsOk_sound h.2 v hv

theorem getD_range {α : Type} (f : ℕ → α) (d : α) {n v : ℕ} (h : v < n) : ((List.range n).map f).getD v d = f v := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]
theorem getD_range' {α : Type} (f : ℕ → α) (d : α) {n m v : ℕ} (h : v < m) : ((List.range' n m).map f).getD v d = f (n + v) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range', Nat.one_mul]

/-- **What a step shows, all rows** -/
theorem run_data {G : Geo} (inn : ∀ t ∈ G.T, TrIn G.n G.E t) {tab : List Rf} (tb : tabOk tab = true) {p : Stp} {st : List Iv} {k : List Iv → Bool} (h : Stp.run G tab p st k = true) :
    ∃ Ds : List TD, Ds.map TD.t = G.T ∧ (∀ D ∈ Ds, ∀ W ∈ p.rows, TriOk G.n (2 ^ p.s) st D W) ∧ p.s ≤ 40 ∧ p.ups.length ≤ p.rows.length ∧ G.n ≤ 32 ∧ Ds.length ≤ 64 ∧ (∀ u ∈ p.ups, isSide G.T u.i u.p = true) ∧
      (match p.dead with
        | true => Nat.blt (gt (Nat.sub p.rows.length 1) (pk p.rows (Nf G.n (2 ^ p.s) st Ds))) (gt (Nat.sub p.rows.length 1) (pk p.rows (Pf G.n Ds)))
        | false => newEnds (Ds.flatMap (TD.recs p.rows)) (pk p.rows (Pf G.n Ds)) (pk p.rows (Nf G.n (2 ^ p.s) st Ds)) st p.ups 0 st fun st => stC st k) = true := by
  unfold Stp.run Stp.runW at h
  simp only [ndE, fcE, Nat.ble_eq] at h
  obtain ⟨h1, -, h3, h4, h5, h6, h⟩ := h
  have hs : 2 ^ p.s ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) h1
  simp only [nadd, nmul] at h
  change cols (HB * ones p.rows) (8192 * ones p.rows) 14 p.rows (List.range G.n) _ = true at h
  rw [cols_eq, colsL_eq] at h
  have e1 : Nat.pow 2 p.s * (8192 * ones p.rows) = pk p.rows fun _ => 2 ^ p.s * 8192 := by rw [pk_one, pk_mul]; rfl
  rw [e1, pk_one 1152815951490580480] at h
  rw [show tris tri2 _ tab _ _ _ st G.T p.j 288230376151711744 0 0 _ = tris tri2 _ tab _ _ _ st G.T p.j 288230376151711744 (pk p.rows fun _ => 0) (pk p.rows fun _ => 0) _ by rw [← zero_pk]] at h
  obtain ⟨Ds, e, ok, h⟩ := tris_sound (l := p.rows) tb hs (fun v hv => getD_range _ 0 hv) (fun v hv => getD_range _ 0 hv) (fun e he => getD_range' _ 0 he) G.T inn h
  have len : G.T.length = Ds.length := by rw [← e, List.length_map]
  have eP : (1073741824 * pk p.rows fun W => 0 + (Ds.map fun D => (D.V W).m).sum) + G.n * 8192 * 28976077832308491369 * ones p.rows = pk p.rows (Pf G.n Ds) := by
    rw [pk_one, pk_mul, pk_add]; exact pk_congr fun W _ => by unfold Pf; rw [zero_add]
  have eN : (pk p.rows fun W => 0 + (Ds.map fun D => D.co st W).sum) + (28976077832308491370 * pk p.rows fun W => ((List.range G.n).map fun v => wo 14 v W).sum) +
      G.T.length * 1073741824 * (1152921504606846976 + 24576 * Nat.pow 2 p.s) * ones p.rows = pk p.rows (Nf G.n (2 ^ p.s) st Ds) := by
    rw [pk_one, pk_mul, pk_add, pk_add, len]; exact pk_congr fun W _ => by unfold Nf; rw [zero_add]; rfl
  rw [eP, eN] at h
  exact ⟨Ds, e, ok, h1, h3, h4, len ▸ h5, upsOk_sound h6, h⟩

/-! ## the lanes at the end -/
theorem sum_le {α : Type} {f : α → ℕ} {b : ℕ} : ∀ {L : List α}, (∀ a ∈ L, f a ≤ b) → (L.map f).sum ≤ L.length * b
  | [], _ => by simp
  | a :: L, h => by
    have := sum_le (L := L) fun a ha => h a (List.mem_cons_of_mem _ ha)
    have := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul]; omega

theorem Pf_lt {n s2 : ℕ} {st : List Iv} {Ds : List TD} {W : ℕ} (hn : n ≤ 32) (len : Ds.length ≤ 64) (ok : ∀ D ∈ Ds, TriOk n s2 st D W) : Pf n Ds W < B := by
  have a := sum_le (f := fun D : TD => (D.V W).m) (L := Ds) (b := 2 ^ 62) fun D hD => (ok D hD).ends.m.1.trans (ok D hD).ends.big.1
  have := Nat.mul_le_mul_right (2 ^ 62) len
  unfold Pf
  rw [B_eq]; norm_num at *; omega

theorem Nf_lt {n s2 : ℕ} {st : List Iv} {Ds : List TD} {W : ℕ} (hn : n ≤ 32) (hs : s2 ≤ 2 ^ 40) (len : Ds.length ≤ 64) (ok : ∀ D ∈ Ds, TriOk n s2 st D W) : Nf n s2 st Ds W < B := by
  have a := sum_le (f := fun D : TD => D.co st W) (L := Ds) (b := 2 ^ 126) fun D hD => by
    have := (ok D hD).cor
    have := abs1_le (wo14 D.t.a W); have := abs1_le (wo14 D.t.b W); have := abs1_le (wo14 D.t.c W)
    unfold TD.co; omega
  have a2 := Nat.mul_le_mul_right (2 ^ 126) len
  have b := sum_le (f := fun v => wo 14 v W) (L := List.range n) (b := 16384) fun v _ => (wo14 v W).le
  rw [List.length_range] at b
  have c := Nat.mul_le_mul (Nat.mul_le_mul_right 1073741824 len) (show 1152921504606846976 + 24576 * s2 ≤ 2 ^ 61 by omega)
  unfold Nf
  rw [B_eq]; norm_num at *; omega

theorem gt_lane {f : ℕ → ℕ} (hf : ∀ W ∈ l, f W < B) {r : ℕ} (h : r < l.length) : gt r (pk l f) = f l[r] := Tammes.Loc.K.Ps.gt_eq hf h

end Lines.TriS
