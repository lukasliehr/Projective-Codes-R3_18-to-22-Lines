import Lines.TriCellE

/-! # End boxes in which a product can fall below `1/2`

The program for the cells of a triangle works for products between `1/2` and `7/8`. If the product `p` of an edge can be smaller, it is replaced by `max p (1/2)`. In the two triangles at the edge the angle opposite to it gets smaller, the angles at its ends get
larger, as long as the other two products `q`, `r` satisfy `q ≤ 2 r`, `r ≤ 2 q`. So for weights that are `≥ 0` at the two opposite vertices and `≤ 0` at the ends the sum of the angles does not grow (`gT_raise`, `sum_raise`), and a row with a positive lower bound still excludes the box.
`step_le` is the proof of `Cell.step_ok` with `≤` for the angle sums; `shut_low`: the walk of a tree in which every row has these signs. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set
open Tammes.Loc.K.Ps (fc nd ones col mm mn2 HB B pk wo pk_add pk_mul pk_one pk_sub pk_cons pk_nil pk_congr nadd nmul nsub ones_eq col_eq HB_eq B_eq B_two HB_pos)

/-- the weighted sum of the angles of all triangles -/
def sumG (G : Geo) (w x : ℕ → ℝ) : ℝ := (G.T.map fun t => gT (w t.a) (w t.b) (w t.c) (x t.x) (x t.y) (x t.z)).sum

namespace Cell
/-- `Cell.step_ok`, when the angle sums of the rows are only at most those of the full angles -/
theorem step_le {G : Geo} (geo : geoOk G = true) {tab : List Rf} (tb : TabOk tab) {x : ℕ → ℝ} {p : Stp} (sys : ∀ W ∈ p.rows, sumG G (wR W) x ≤ 2 * π * ((List.range G.n).map (wR W)).sum) {st : List Iv} {k : List Iv → Bool}
    (len : st.length = G.E) (inb : InB st x) (h : Cell.run tri2 G tab p st k = true) : ∃ st', st'.length = G.E ∧ InB st' x ∧ k st' = true := by
  obtain ⟨s, j, rows, ups, dead⟩ := p
  replace sys : ∀ W ∈ rows, sumG G (wR W) x ≤ 2 * π * ((List.range G.n).map (wR W)).sum := sys
  change (nd (Nat.ble s 30) <| fc rows.length fun R => nd (Nat.ble R 256) <| nd (Nat.ble ups.length R) <| fc G.n fun n => nd (Nat.ble n 32) <| fc G.T.length fun tl => nd (Nat.ble tl 64) <|
    fc (Nat.pow 2 s) fun s2 => okA s2 st <| fc (cnt rows) fun one => fc (Nat.mul 730750818665451459101842416358141509827966271488 one) fun H => fc (Nat.mul 8192 one) fun h1 => fc (Nat.mul 16383 one) fun ms =>
    fc (Nat.mul 18014398509481984 one) fun H1 => fc (Nat.mul 1152815951490580480 one) fun Q0 => fc (zLo st) fun ZL => fc (zHi st) fun ZH =>
    tris tri2 tab one H H1 Q0 s2 (clm rows ms) (fun v => absC H h1 (clm rows ms v)) n ZL ZH G.T 0 j ups 0 [] 0 (fin n tl s2 R one (sumA (clm rows ms) n) ZL dead st k)) = true at h
  simp only [fcE, ndE, Nat.ble_eq] at h
  obtain ⟨-, -, hU, hn, hT, h⟩ := h
  obtain ⟨sok, h⟩ := okA_sound h
  generalize Nat.pow 2 s = s2 at h sok
  set l := List.range rows.length with hl
  have hC (v : ℕ) : clm rows (Nat.mul 16383 (cnt rows)) v = pk l fun i => wo 14 v (rows.getD i 0) := clm_eq rows v
  have hA (v : ℕ) : absC (Nat.mul 730750818665451459101842416358141509827966271488 (cnt rows)) (Nat.mul 8192 (cnt rows)) (clm rows (Nat.mul 16383 (cnt rows)) v) = pk l fun i => abs1 (wo 14 v (rows.getD i 0)) := by
    rw [hC, cnt_eq]; exact absC_eq fun i _ => wo14 _ _
  have mem {e : ℕ} (he : e < st.length) : st.getD e ⟨0, 0⟩ ∈ st := by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
  have lo := fun e => zLo_at st e fun d hd => by have := (sok d hd).1.2; omega
  have hi := fun e => zHi_at st e fun d hd => by have := (sok d hd).1.2.2; omega
  have sd : ∀ e < st.length, Side s2 (loN st e) (loN st e) (hiN st e) := fun e he => ⟨(sok _ (mem he)).1, le_rfl, (sok _ (mem he)).2⟩
  have hsum : sumA (clm rows (Nat.mul 16383 (cnt rows))) G.n = pk l fun i => ((List.range G.n).map fun v => wo 14 v (rows.getD i 0)).sum := sumA_eq (f := fun v i => wo 14 v (rows.getD i 0)) hC G.n
  rw [hsum] at h
  have h' : tris tri2 tab (ones l) (HB * ones l) (pk l fun _ => 18014398509481984) (pk l fun _ => 1152815951490580480) s2 (clm rows (Nat.mul 16383 (cnt rows)))
      (fun v => absC (Nat.mul 730750818665451459101842416358141509827966271488 (cnt rows)) (Nat.mul 8192 (cnt rows)) (clm rows (Nat.mul 16383 (cnt rows)) v)) G.n (zLo st) (zHi st) G.T 0 j ups 0 [] (pk l fun _ => 0)
      (fin G.n G.T.length s2 rows.length (ones l) (pk l fun i => ((List.range G.n).map fun v => wo 14 v (rows.getD i 0)).sum) (zLo st) dead st k) = true := by
    have z : (pk l fun _ => 0) = 0 := by simpa using (pk_mul 0 l fun _ => 0).symm
    rw [z, ← pk_one, ← pk_one]
    have e : ones l = cnt rows := (cnt_eq rows).symm
    rw [e]; exact h
  obtain ⟨U', D', P', a1, a2, h⟩ := tris_sound (n := G.n) tb hC hA sd lo hi inb G.T (by have := geo_in geo; rwa [← len] at this) (U := ups) (D := []) (r := 0) (by rw [Nat.zero_add]; exact hU) rfl h'
  rcases U' with _ | ⟨u, U'⟩
  swap; · exact absurd h (by simp [fin])
  change (fc (Nat.add (pk l P') (Nat.mul (Nat.mul (Nat.mul G.n 8192) 28976077832308491369) (ones l))) fun P =>
    fc (Nat.add (Nat.mul 28976077832308491370 (pk l fun i => ((List.range G.n).map fun v => wo 14 v (rows.getD i 0)).sum)) (Nat.mul (Nat.mul G.T.length 170141183460469231731687303715884105728) (ones l))) fun N =>
      Bool.rec (motive := fun _ => Bool) (fc (Nat.mul s2 1073741824) fun s2' => news P N s2' (zLo st) D' D'.length st fun st => stC st k)
        (nd (Nat.ble (Nat.add D'.length 1) rows.length) (Nat.ble (Nat.add (lan (Nat.pred rows.length) N) 1) (lan (Nat.pred rows.length) P))) dead) = true at h
  simp only [fcE, nadd, nmul, pk_one, pk_mul, pk_add] at h
  set Pf : ℕ → ℕ := fun i => P' i + G.n * 8192 * 28976077832308491369 with hPf
  set Nf : ℕ → ℕ := fun i => 28976077832308491370 * ((List.range G.n).map fun v => wo 14 v (rows.getD i 0)).sum + G.T.length * 170141183460469231731687303715884105728 with hNf
  have bP : ∀ i < rows.length, Pf i < B := fun i hi => by
    have := (a2 i hi).1
    have := Nat.mul_le_mul_right (2 ^ 129) hT
    rw [hPf, B_eq]; norm_num at *; omega
  have bN : ∀ i < rows.length, Nf i < B := fun i hi => by
    have b := sum_le (f := fun v => wo 14 v (rows.getD i 0)) (L := List.range G.n) (b := 16384) fun v _ => (wo14 v _).le
    rw [List.length_range] at b
    rw [hNf, B_eq]; norm_num at *; omega
  have main : ∀ i < rows.length, (Pf i : ℝ) - Nf i ≤ 1073741824 * s2 * tv (up st x) D' i := fun i hi => by
    have q := (a2 i hi).2
    have sum1 : (G.T.map (triR rows G.n s2 st x i)).sum ≤ 4611686018427387904 * (2 * π * ((List.range G.n).map (wR (rows.getD i 0))).sum) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sys (rows.getD i 0) (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)) (by norm_num))
      unfold sumG
      have z := lin0 geo fun e => wR (rows.getD i 0) (G.n + e) * up st x e
      have split : ∀ T : List Tr, (T.map (triR rows G.n s2 st x i)).sum = 4611686018427387904 * (T.map fun t => gT (wR (rows.getD i 0) t.a) (wR (rows.getD i 0) t.b) (wR (rows.getD i 0) t.c) (x t.x) (x t.y) (x t.z)).sum +
          1073741824 * s2 * (64 * (T.map fun t => (sgn t.f : ℝ) * (wR (rows.getD i 0) (G.n + t.x) * up st x t.x) + sgn t.g * (wR (rows.getD i 0) (G.n + t.y) * up st x t.y) + sgn t.h * (wR (rows.getD i 0) (G.n + t.z) * up st x t.z)).sum) := by
        intro T
        induction T with
        | nil => simp
        | cons t T ih => simp only [List.map_cons, List.sum_cons, ih, triR]; ring
      rw [split, z]; ring
    replace q := q.trans (add_le_add (add_le_add le_rfl sum1) le_rfl)
    rw [sum_wR] at q
    simp only [Nat.cast_zero, zero_add, tv, sub_zero, List.length_range] at q
    have pi2 := two_pi
    have s0 : (0 : ℝ) ≤ (((List.range G.n).map fun v => wo 14 v (rows.getD i 0)).sum : ℕ) := Nat.cast_nonneg _
    have n0 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    have m1 := mul_le_mul_of_nonneg_left pi2.2 s0
    have m2 := mul_le_mul_of_nonneg_left pi2.1 n0
    rw [hPf, hNf]
    push_cast at *
    nlinarith
  cases dead with
  | true =>
    exfalso
    simp only [ndE, Nat.ble_eq] at h
    obtain ⟨g1, g2⟩ := h
    have hr : Nat.pred rows.length < rows.length := Nat.pred_lt (by omega)
    rw [lan_eq bP hr, lan_eq bN hr] at g2
    have q := main _ hr
    rw [tv_ge (by show D'.length ≤ rows.length - 1; omega), mul_zero] at q
    have : ((Nf (Nat.pred rows.length) : ℕ) : ℝ) + 1 ≤ Pf (Nat.pred rows.length) := by exact_mod_cast g2
    linarith
  | false =>
    have hD : D'.length ≤ rows.length := by simpa using a1
    obtain ⟨st'', b1, b2, h⟩ := news_sound (s2 := s2) (st := st) bP bN lo D' rfl (by simpa using a1) (fun i hi => main i (hi.trans_le hD)) inb h
    exact ⟨st'', b1.trans len, b2, by rw [stC_eq] at h; exact h⟩
end Cell

/-! ## a larger product -/
theorem angle_anti {p p' v w : ℝ} (h : p ≤ p') : angle p' v w ≤ angle p v w := by
  unfold angle
  exact Real.arccos_le_arccos (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

/-- the angle at an end of the edge `p` -/
theorem angle_mono {p p' q r : ℝ} (p0 : 0 ≤ p) (h : p ≤ p') (p1 : p' < 1) (q0 : 0 ≤ q) (r0 : 0 ≤ r) (r1 : r < 1) (k : p' * q ≤ r) : angle q p r ≤ angle q p' r := by
  unfold angle
  refine Real.arccos_le_arccos ?_
  have a0 : 0 < 1 - p ^ 2 := by nlinarith
  have b0 : 0 < 1 - p' ^ 2 := by nlinarith
  have c0 : 0 < 1 - r ^ 2 := by nlinarith
  rw [Real.sqrt_mul a0.le, Real.sqrt_mul b0.le, ← div_div, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have a := Real.sqrt_pos.mpr a0
  have b := Real.sqrt_pos.mpr b0
  have sa := Real.sq_sqrt a0.le
  have sb := Real.sq_sqrt b0.le
  rw [div_le_div_iff₀ b a]
  generalize √(1 - p ^ 2) = A at *
  generalize √(1 - p' ^ 2) = C at *
  have cs : A * C + p * p' ≤ 1 := by nlinarith [sq_nonneg (A - C), sq_nonneg (p - p'), sq_nonneg (A * p' - C * p)]
  have m : 0 ≤ p' * A - p * C := by
    have : C ≤ A := by nlinarith
    nlinarith
  have e1 : p' * q * (p' * A - p * C) ≤ r * (p' * A - p * C) := mul_le_mul_of_nonneg_right k m
  have e2 : 0 ≤ q * C * (1 - (A * C + p * p')) := mul_nonneg (mul_nonneg q0 b.le) (by linarith)
  have e3 : q * C * (1 - (A * C + p * p')) = p' * q * (p' * A - p * C) - q * (A - C) + q * A * (1 - p' ^ 2 - C ^ 2) := by ring
  rw [sb] at e3
  nlinarith

theorem gT_raise {wa wb wc p p' q r : ℝ} (p0 : 0 ≤ p) (h : p ≤ p') (p1 : p' < 1) (q0 : 0 ≤ q) (q1 : q < 1) (r0 : 0 ≤ r) (r1 : r < 1) (k1 : p' * q ≤ r) (k2 : p' * r ≤ q) (ha : 0 ≤ wa) (hb : wb ≤ 0) (hc : wc ≤ 0) :
    gT wa wb wc p' q r ≤ gT wa wb wc p q r := by
  unfold gT
  have a := mul_le_mul_of_nonneg_left (angle_anti (v := r) (w := q) h) ha
  have b := mul_le_mul_of_nonpos_left (angle_mono p0 h p1 q0 r0 r1 k1) hb
  have c := mul_le_mul_of_nonpos_left (angle_mono p0 h p1 r0 q0 q1 k2) hc
  have sw (u v w : ℝ) : angle u v w = angle u w v := by unfold angle; rw [mul_comm v w, mul_comm (1 - v ^ 2)]
  rw [sw r q p', sw r q p]
  linarith

/-! ## the products with raised edges -/
/-- the edge `e` gets at least the product `1/2` -/
def rais (e : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun i => if i = e then max (x e) (1 / 2) else x i
def ivB (st : List Iv) (e : ℕ) : Iv := ⟨max (st.getD e ⟨0, 0⟩).lo 536870912, max (st.getD e ⟨0, 0⟩).hi 536870912⟩
def raisB (st : List Iv) (e : ℕ) : List Iv := st.set e (ivB st e)
/-- the other two sides `i`, `j` of a triangle at the edge -/
def sidQ (st : List Iv) (i j : ℕ) : Bool := Nat.blt i st.length && Nat.blt j st.length && Nat.blt (st.getD i ⟨0, 0⟩).hi 1073741824 && Nat.blt (st.getD j ⟨0, 0⟩).hi 1073741824 &&
  Nat.ble (st.getD i ⟨0, 0⟩).hi (2 * (st.getD j ⟨0, 0⟩).lo) && Nat.ble (st.getD j ⟨0, 0⟩).hi (2 * (st.getD i ⟨0, 0⟩).lo)
/-- opposite vertex in `P`, ends in `Q` -/
def triQ (P Q : List ℕ) (st : List Iv) (e a b c x y z : ℕ) : Bool := !(Nat.beq x e) || (!(Nat.beq y e) && !(Nat.beq z e) && P.elem a && Q.elem b && Q.elem c && sidQ st y z)
def raisQ (G : Geo) (P Q : List ℕ) (st : List Iv) (e : ℕ) : Bool := Nat.blt e st.length && G.T.all fun t => triQ P Q st e t.a t.b t.c t.x t.y t.z && triQ P Q st e t.b t.c t.a t.y t.z t.x && triQ P Q st e t.c t.a t.b t.z t.x t.y

/-- the signs of the weights `w` -/
def Sgn (P Q : List ℕ) (w : ℕ → ℝ) : Prop := (∀ v ∈ P, 0 ≤ w v) ∧ ∀ v ∈ Q, w v ≤ 0

theorem InB.at {st : List Iv} {x : ℕ → ℝ} (b : InB st x) {i : ℕ} (h : i < st.length) : 0 ≤ x i ∧ ((st.getD i ⟨0, 0⟩).lo : ℝ) ≤ x i * 1073741824 ∧ x i * 1073741824 ≤ ((st.getD i ⟨0, 0⟩).hi : ℝ) := by
  have := b i h
  have : (0:ℝ) ≤ ((st.getD i ⟨0, 0⟩).lo : ℝ) := Nat.cast_nonneg _
  exact ⟨by linarith [b i h], b i h⟩

/-- one triangle, the raised edge is its first side -/
theorem tri_raise {P Q : List ℕ} {st : List Iv} {e a b c x y z : ℕ} (ok : triQ P Q st e a b c x y z = true) {w X : ℕ → ℝ} (s : Sgn P Q w) (inb : InB st X) (he : e < st.length) (ex : x = e) :
    gT (w a) (w b) (w c) (rais e X x) (rais e X y) (rais e X z) ≤ gT (w a) (w b) (w c) (X x) (X y) (X z) := by
  subst ex
  simp only [triQ, sidQ, Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.ble_eq, List.elem_eq_mem, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨ny, nz⟩, pa⟩, qb⟩, qc⟩, ⟨⟨⟨⟨ly, lz⟩, h1⟩, h2⟩, h3⟩, h4⟩ := ok
  have ny : y ≠ x := Nat.ne_of_beq_eq_false ny
  have nz : z ≠ x := Nat.ne_of_beq_eq_false nz
  have ry : rais x X y = X y := if_neg ny
  have rz : rais x X z = X z := if_neg nz
  have rx : rais x X x = max (X x) (1 / 2) := if_pos rfl
  rw [ry, rz, rx]
  rcases le_total (1 / 2) (X x) with g | g
  · rw [max_eq_left g]
  rw [max_eq_right g]
  obtain ⟨x0, -, -⟩ := inb.at he
  obtain ⟨y0, y1, y2⟩ := inb.at ly
  obtain ⟨z0, z1, z2⟩ := inb.at lz
  have h1 : ((st.getD y ⟨0, 0⟩).hi : ℝ) < 1073741824 := by exact_mod_cast h1
  have h2 : ((st.getD z ⟨0, 0⟩).hi : ℝ) < 1073741824 := by exact_mod_cast h2
  have h3 : ((st.getD y ⟨0, 0⟩).hi : ℝ) ≤ 2 * (st.getD z ⟨0, 0⟩).lo := by exact_mod_cast h3
  have h4 : ((st.getD z ⟨0, 0⟩).hi : ℝ) ≤ 2 * (st.getD y ⟨0, 0⟩).lo := by exact_mod_cast h4
  exact gT_raise x0 g (by norm_num) y0 (by linarith) z0 (by linarith) (by linarith) (by linarith) (s.1 a pa) (s.2 b qb) (s.2 c qc)

theorem sum_raise {G : Geo} {P Q : List ℕ} {st : List Iv} {e : ℕ} (ok : raisQ G P Q st e = true) {w X : ℕ → ℝ} (s : Sgn P Q w) (inb : InB st X) : sumG G w (rais e X) ≤ sumG G w X := by
  simp only [raisQ, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at ok
  obtain ⟨he, ok⟩ := ok
  unfold sumG
  refine List.sum_le_sum fun t ht => ?_
  obtain ⟨⟨k1, k2⟩, k3⟩ := ok t ht
  by_cases ex : t.x = e
  · exact tri_raise k1 s inb he ex
  by_cases ey : t.y = e
  · rw [gT_rot, gT_rot _ _ _ (X t.x)]; exact tri_raise k2 s inb he ey
  by_cases ez : t.z = e
  · rw [gT_rot, gT_rot, gT_rot _ _ _ (X t.x), gT_rot _ _ _ (X t.y)]; exact tri_raise k3 s inb he ez
  have r {i : ℕ} (h : i ≠ e) : rais e X i = X i := if_neg h
  rw [r ex, r ey, r ez]

theorem InB.raise {st : List Iv} {X : ℕ → ℝ} (inb : InB st X) (e : ℕ) : InB (raisB st e) (rais e X) := fun i hi => by
  have hi' : i < st.length := by simpa [raisB] using hi
  obtain ⟨-, b1, b2⟩ := inb.at hi'
  rw [List.getD_eq_getElem _ _ hi]
  simp only [raisB, List.getElem_set]
  by_cases h : e = i
  · subst h
    rw [if_pos rfl]
    have : rais e X e = max (X e) (1 / 2) := if_pos rfl
    rw [this]
    simp only [ivB]
    push_cast
    rcases le_total (1 / 2) (X e) with g | g
    · rw [max_eq_left g]
      exact ⟨max_le b1 (by linarith), b2.trans (le_max_left _ _)⟩
    · rw [max_eq_right g]
      exact ⟨max_le (by linarith) (by norm_num), le_trans (by norm_num) (le_max_right _ _)⟩
  · rw [if_neg h, ← List.getD_eq_getElem _ ⟨0, 0⟩ hi']
    have : rais e X i = X i := if_neg (Ne.symm h)
    rw [this]; exact ⟨b1, b2⟩

/-- the box after all raises, and the tests -/
def raisL (st : List Iv) (L : List ℕ) : List Iv := L.foldl raisB st
def raisQL (G : Geo) (P Q : List ℕ) : List ℕ → List Iv → Bool
  | [], _ => true
  | e :: L, st => raisQ G P Q st e && raisQL G P Q L (raisB st e)
theorem raise_all {G : Geo} {P Q : List ℕ} : ∀ (L : List ℕ) {st : List Iv} {X : ℕ → ℝ}, raisQL G P Q L st = true → InB st X →
    ∃ X', InB (raisL st L) X' ∧ (raisL st L).length = st.length ∧ ∀ w, Sgn P Q w → sumG G w X' ≤ sumG G w X
  | [], _, X, _, b => ⟨X, b, rfl, fun _ _ => le_rfl⟩
  | e :: L, st, X, ok, b => by
    simp only [raisQL, Bool.and_eq_true] at ok
    obtain ⟨X', b', l, s⟩ := raise_all L ok.2 (b.raise e)
    exact ⟨X', b', l.trans (by simp [raisB]), fun w hw => (s w hw).trans (sum_raise ok.1 hw b)⟩

/-! ## the walk -/
/-- weights `≥ 0` at `P`, `≤ 0` at `Q` in the row `W` -/
def sgnQ (P Q : List ℕ) (W : ℕ) : Bool := (P.all fun v => Nat.ble 8192 (wo 14 v W)) && Q.all fun v => Nat.ble (wo 14 v W) 8192
theorem sgnQ_sound {P Q : List ℕ} {W : ℕ} (k : sgnQ P Q W = true) : Sgn P Q (wR W) := by
  simp only [sgnQ, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at k
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have : (8192 : ℝ) ≤ (wo 14 v W : ℕ) := by exact_mod_cast k.1 v hv
    unfold wR; linarith
  · have : ((wo 14 v W : ℕ) : ℝ) ≤ 8192 := by exact_mod_cast k.2 v hv
    unfold wR; linarith
/-- a step of `walkCF` whose rows have the signs -/
def runS (G : Geo) (tab : List Rf) (P Q : List ℕ) (p : Stp) (st : List Iv) (k : List Iv → Bool) : Bool := (p.rows.all (sgnQ P Q)) && Cell.run Flat1.tri2VF G tab p st k
def walkS (G : Geo) (tab : List Rf) (P Q : List ℕ) (t : Nd) (st : List Iv) : Bool := walkW (runS G tab P Q) [] [] t st

variable {N n : ℕ} {h : N = n + n} {c : ℝ} {M : List (Triple N)} {G : Geo} {Eh : List (Fin N × Fin N)} {C : (Fin n → V) → Prop}

/-- **Boxes with products below `1/2`**: the edges `L` are raised; every row has weights `≥ 0` at `P` and `≤ 0` at `Q`; the tree excludes the raised box -/
theorem shut_low {QQ : (Fin n → V) → Prop} {j0 : ℕ} {tab : List Rf} {t : Nd} {B : List Iv} {P Q L : List ℕ} (geo : geoOk G = true) (tb : Cell.tabOk j0 rfOk tab = true) (len : Nat.beq B.length G.E = true)
    (low : raisQL G P Q L B = true) (ok : walkS G tab P Q t (raisL B L) = true) : Shut h c QQ M G Eh B C := fun Z _ _ _ y b => by
  obtain ⟨X', b', l, s⟩ := raise_all L low b
  refine (walkW_sound (m := G.E) (x := X') (C := False) (qs := []) (regs := []) (fun p st k ln ib hk => ?_) rfl (fun _ hq => by cases hq) (fun _ hq => by cases hq) t ok (l.trans (Nat.eq_of_beq_eq_true len)) b').elim
  simp only [runS, Bool.and_eq_true, List.all_eq_true] at hk
  have hk2 : Cell.run tri2 G tab p st k = true := by rw [← Flat1.tri2V_eq, ← Flat1.tri2VF_eq]; exact hk.2
  exact Cell.step_le geo (fun i => ⟨_, Cell.tabOk_sound tb i⟩) (fun W hW => (s _ (sgnQ_sound (hk.1 W hW))).trans (le_of_eq (y _))) ln ib hk2
end Lines.TriS
#print axioms Lines.TriS.shut_low
