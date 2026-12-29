import Lines.TriCellP

/-! # A step with cells: one triangle  -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set
open Tammes.Loc.K.Ps (fc nd ones col mm mn2 HB B pk wo pk_add pk_mul pk_one pk_sub pk_cons pk_nil pk_congr nadd nmul nsub ones_eq col_eq HB_eq B_eq B_two HB_pos)
namespace Cell

/-- the function of a triangle in a row, units `2^-62`: weights times angles, slopes `k` times the products above the lower ends `x y z` -/
def val (s2 : ℕ) (wa wb wc k1 k2 k3 : ℝ) (x y z : ℕ) (p q r : ℝ) : ℝ :=
  4611686018427387904 * gT wa wb wc p q r + 1073741824 * s2 * (k1 * (p * 1073741824 - x) + k2 * (q * 1073741824 - y) + k3 * (r * 1073741824 - z))

theorem enL {o L u0 u1 : ℕ} {k : ℝ} (e : (L : ℝ) = o + k * (u1 - u0)) (i : Bool) : ((en i o L : ℕ) : ℝ) = o + k * ((en i u0 u1 : ℕ) - u0) := by
  cases i <;> simp [en, e]
theorem pickE {u0 u1 : ℕ} {p : ℝ} (h : p = (u0 : ℝ) / 1073741824 ∨ p = (u1 : ℝ) / 1073741824) : ∃ i : Bool, p = (en i u0 u1 : ℕ) / 1073741824 := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩
theorem abs1_real (W : ℕ) : (abs1 W : ℝ) = |(W : ℝ) - 8192| := by
  unfold abs1
  rcases le_total W 8192 with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_of_nonpos (by have : (W : ℝ) ≤ 8192 := by exact_mod_cast h
                                                                         linarith)]
    push_cast; ring
  · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h, abs_of_nonneg (by have : (8192 : ℝ) ≤ W := by exact_mod_cast h
                                                                         linarith)]
    push_cast; ring

/-- the product `p` lies between the ends `u0`, `u1` -/
def In (p : ℝ) (u0 u1 : ℕ) : Prop := (u0 : ℝ) ≤ p * 1073741824 ∧ p * 1073741824 ≤ u1

/-- **a cell in one row**, from the numbers of `tri2` -/
theorem cell_num {x0 x1 y0 y1 z0 z1 Wa Wb Wc : ℕ} {C : Bool → Bool → Bool → Corn} {sm tx ty tz ma mb mc : ℕ} (t : TriNum x0 x1 y0 y1 z0 z1 Wa Wb Wc C sm tx ty tz ma mb mc) {Lx Ly Lz : ℕ} {V : Vals}
    (en' : EndsOk (vl C 18014398509481984 Wa Wb Wc Lx Ly Lz) V) {k1 k2 k3 : ℝ} (e1 : (Lx : ℝ) = (18014398509481984 : ℕ) + k1 * (x1 - x0)) (e2 : (Ly : ℝ) = (18014398509481984 : ℕ) + k2 * (y1 - y0))
    (e3 : (Lz : ℝ) = (18014398509481984 : ℕ) + k3 * (z1 - z0)) {p q r : ℝ} (hp : In p x0 x1) (hq : In q y0 y1) (hr : In r z0 z1) :
    1073741824 * ((V.m : ℝ) - 1206964700135292928) - corrT x0 x1 y0 y1 z0 z1 Wa Wb Wc sm tx ty tz ma mb mc - 85899345920 * ((abs1 Wa + abs1 Wb + abs1 Wc : ℕ) : ℝ)
      ≤ 4611686018427387904 * gT ((Wa : ℝ) - 8192) ((Wb : ℝ) - 8192) ((Wc : ℝ) - 8192) p q r + 1073741824 * (k1 * (p * 1073741824 - x0) + k2 * (q * 1073741824 - y0) + k3 * (r * 1073741824 - z0)) := by
  let w : ℕ → ℝ := fun i => if i = 0 then (Wa : ℝ) - 8192 else if i = 1 then (Wb : ℝ) - 8192 else (Wc : ℝ) - 8192
  let lo : ℕ → ℝ := fun i => if i = 0 then (x0 : ℝ) / 1073741824 else if i = 1 then (y0 : ℝ) / 1073741824 else (z0 : ℝ) / 1073741824
  let hi : ℕ → ℝ := fun i => if i = 0 then (x1 : ℝ) / 1073741824 else if i = 1 then (y1 : ℝ) / 1073741824 else (z1 : ℝ) / 1073741824
  let X : ℕ → ℝ := fun i => if i = 0 then p else if i = 1 then q else r
  obtain ⟨M1, M2, M3, hc, hf⟩ := t.face ⟨0, 1, 2, 0, 1, 2⟩ w lo hi (fun i => (hi i - lo i) / 2) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  set m : ℝ := ((V.m : ℝ) - 1206964700135292928) / 4294967296 - 80 * ((abs1 Wa + abs1 Wb + abs1 Wc : ℕ) : ℝ) / 4294967296 + (k1 * x0 + k2 * y0 + k3 * z0) / 4294967296 with hm
  have F := hf (k1 / 4) (k2 / 4) (k3 / 4) m fun p' hp' q' hq' r' hr' => by
    obtain ⟨i, rfl⟩ := pickE hp'
    obtain ⟨j, rfl⟩ := pickE hq'
    obtain ⟨k, rfl⟩ := pickE hr'
    have hV : V.m ≤ vl C 18014398509481984 Wa Wb Wc Lx Ly Lz i j k := by
      cases i
      · exact en'.m.1.trans (en'.x0 j k)
      · exact en'.m.2.1.trans (en'.x1 j k)
    have c := t.corn i j k
    obtain ⟨⟨a1, a2, a3⟩, -⟩ := c.le (half_of (en_ok t.ix i)) (half_of (en_ok t.iy j)) (half_of (en_ok t.iz k))
    have hV' : (V.m : ℝ) ≤ _ := Nat.cast_le.mpr hV
    unfold vl at hV'
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, lin1_cast a1 a2 a3, enL e1, enL e2, enL e3] at hV'
    have t1 := ang_term (w := (Wa : ℝ) - 8192) c.a
    have t2 := ang_term (w := (Wb : ℝ) - 8192) c.b
    have t3 := ang_term (w := (Wc : ℝ) - 8192) c.c
    have s : ((abs1 Wa + abs1 Wb + abs1 Wc : ℕ) : ℝ) = |(Wa : ℝ) - 8192| + |(Wb : ℝ) - 8192| + |(Wc : ℝ) - 8192| := by push_cast; rw [abs1_real, abs1_real, abs1_real]
    show m ≤ gF w ⟨0, 1, 2, 0, 1, 2⟩ ⟨k1 / 4, k2 / 4, k3 / 4, M1, M2, M3, m⟩ _ _ _
    have eg : gF w ⟨0, 1, 2, 0, 1, 2⟩ ⟨k1 / 4, k2 / 4, k3 / 4, M1, M2, M3, m⟩ ((en i x0 x1 : ℕ) / 1073741824) ((en j y0 y1 : ℕ) / 1073741824) ((en k z0 z1 : ℕ) / 1073741824) =
      gT ((Wa : ℝ) - 8192) ((Wb : ℝ) - 8192) ((Wc : ℝ) - 8192) ((en i x0 x1 : ℕ) / 1073741824) ((en j y0 y1 : ℕ) / 1073741824) ((en k z0 z1 : ℕ) / 1073741824) +
        (k1 * (en i x0 x1 : ℕ) + k2 * (en j y0 y1 : ℕ) + k3 * (en k z0 z1 : ℕ)) / 4294967296 := by
      have : gF w ⟨0, 1, 2, 0, 1, 2⟩ ⟨k1 / 4, k2 / 4, k3 / 4, M1, M2, M3, m⟩ ((en i x0 x1 : ℕ) / 1073741824) ((en j y0 y1 : ℕ) / 1073741824) ((en k z0 z1 : ℕ) / 1073741824) =
        gT ((Wa : ℝ) - 8192) ((Wb : ℝ) - 8192) ((Wc : ℝ) - 8192) ((en i x0 x1 : ℕ) / 1073741824) ((en j y0 y1 : ℕ) / 1073741824) ((en k z0 z1 : ℕ) / 1073741824) +
          (k1 / 4 * ((en i x0 x1 : ℕ) / 1073741824) + k2 / 4 * ((en j y0 y1 : ℕ) / 1073741824) + k3 / 4 * ((en k z0 z1 : ℕ) / 1073741824)) := rfl
      rw [this]; ring
    rw [eg, hm, s]
    unfold gT
    rw [angle_comm (((en i x0 x1 : ℕ) : ℝ) / 1073741824), angle_comm (((en k z0 z1 : ℕ) : ℝ) / 1073741824)]
    generalize (((en i x0 x1 : ℕ) : ℝ)) = p at *
    generalize (((en j y0 y1 : ℕ) : ℝ)) = q at *
    generalize (((en k z0 z1 : ℕ) : ℝ)) = r at *
    generalize angle (p / 1073741824) (q / 1073741824) (r / 1073741824) = A at *
    generalize angle (q / 1073741824) (p / 1073741824) (r / 1073741824) = B' at *
    generalize angle (r / 1073741824) (p / 1073741824) (q / 1073741824) = C' at *
    push_cast at hV'
    rw [← sub_div, ← add_div, div_le_iff₀ (by norm_num)]
    rw [add_mul, div_mul_cancel₀ _ (by norm_num : (4294967296 : ℝ) ≠ 0)]
    linarith
  have box {u0 u1 : ℕ} {p : ℝ} (h : In p u0 u1) : p ∈ Icc ((u0 : ℝ) / 1073741824) ((u1 : ℝ) / 1073741824) := ⟨by rw [div_le_iff₀ (by norm_num)]; exact h.1, by rw [le_div_iff₀ (by norm_num)]; exact h.2⟩
  have G := F.le (x := X) (box hp) (box hq) (box hr)
  have eg : gF w ⟨0, 1, 2, 0, 1, 2⟩ ⟨k1 / 4, k2 / 4, k3 / 4, M1, M2, M3, m⟩ (X 0) (X 1) (X 2) = gT ((Wa : ℝ) - 8192) ((Wb : ℝ) - 8192) ((Wc : ℝ) - 8192) p q r + (k1 / 4 * p + k2 / 4 * q + k3 / 4 * r) := rfl
  change m - corrB (fun i => (hi i - lo i) / 2) ⟨0, 1, 2, 0, 1, 2⟩ ⟨k1 / 4, k2 / 4, k3 / 4, M1, M2, M3, m⟩ ≤ gF w ⟨0, 1, 2, 0, 1, 2⟩ ⟨k1 / 4, k2 / 4, k3 / 4, M1, M2, M3, m⟩ (X 0) (X 1) (X 2) at G
  rw [eg] at G
  change corrB (fun i => (hi i - lo i) / 2) ⟨0, 1, 2, 0, 1, 2⟩ ⟨k1 / 4, k2 / 4, k3 / 4, M1, M2, M3, m⟩ * 4611686018427387904 ≤ _ at hc
  generalize corrB (fun i => (hi i - lo i) / 2) ⟨0, 1, 2, 0, 1, 2⟩ ⟨k1 / 4, k2 / 4, k3 / 4, M1, M2, M3, m⟩ = c at *
  rw [hm] at G
  linarith

/-! ## the lanes of a cell -/
variable {l : List ℕ}

theorem lx_eq (s2 d : ℕ) (κ : ℕ → ℕ) : lx (ones l) s2 (pk l κ) d = pk l fun i => s2 * d * κ i + (18014398509481984 - s2 * d * 1048576) := by
  unfold lx; simp only [nadd, nmul, nsub]; rw [pk_mul, pk_one, pk_add]
theorem lx_cast {s2 u0 u1 κ : ℕ} (h : u0 ≤ u1) (hw : s2 * (u1 - u0) ≤ 17179869184) :
    ((s2 * (u1 - u0) * κ + (18014398509481984 - s2 * (u1 - u0) * 1048576) : ℕ) : ℝ) = (18014398509481984 : ℕ) + s2 * ((κ : ℝ) - 1048576) * (u1 - u0) := by
  rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rw [Nat.cast_sub h]; ring
theorem lx_le {s2 d κ : ℕ} (hw : s2 * d ≤ 17179869184) (hκ : κ ≤ 2097152) : s2 * d * κ + (18014398509481984 - s2 * d * 1048576) ≤ 2 ^ 55 := by
  have := Nat.mul_le_mul_left (s2 * d) hκ
  norm_num; omega

/-- the value of a cell in one lane -/
def valN (s2 κ1 κ2 κ3 a b c m N : ℕ) : ℕ :=
  1073741824 * m + s2 * 1073741824 * (a * κ1 + b * κ2 + c * κ3) + (170141183460469231731687303715884105728 - (1295968478626882475285020672 + s2 * 1125899906842624 * (a + b + c))) - N
theorem cst_ge {s2 a b c : ℕ} (ha : s2 * a ≤ 17179869184) (hb : s2 * b ≤ 17179869184) (hc : s2 * c ≤ 17179869184) :
    1295968478626882475285020672 + s2 * 1125899906842624 * (a + b + c) ≤ 2 ^ 92 := by
  have : s2 * 1125899906842624 * (a + b + c) = 1125899906842624 * (s2 * a + s2 * b + s2 * c) := by ring
  rw [this]; norm_num; omega
theorem valC_eq {s2 a b c : ℕ} {κ1 κ2 κ3 m N : ℕ → ℕ} (ha : s2 * a ≤ 17179869184) (hb : s2 * b ≤ 17179869184) (hc : s2 * c ≤ 17179869184) (hN : ∀ i ∈ l, N i ≤ 2 ^ 126) :
    valC (ones l) s2 (pk l κ1) (pk l κ2) (pk l κ3) a b c (pk l m) (pk l N) = pk l fun i => valN s2 (κ1 i) (κ2 i) (κ3 i) a b c (m i) (N i) := by
  unfold valC valN
  simp only [nadd, nmul, nsub]
  rw [pk_mul, pk_mul, pk_mul, pk_mul, pk_one, pk_add, pk_add, pk_mul, pk_add, pk_add, pk_sub]
  intro i hi
  have := hN i hi
  have := cst_ge ha hb hc
  norm_num at *; omega
theorem valN_cast {s2 κ1 κ2 κ3 a b c m N : ℕ} (ha : s2 * a ≤ 17179869184) (hb : s2 * b ≤ 17179869184) (hc : s2 * c ≤ 17179869184) (hN : N ≤ 2 ^ 126) :
    (valN s2 κ1 κ2 κ3 a b c m N : ℝ) = 170141183460469231731687303715884105728 + (1073741824 * ((m : ℝ) - 1206964700135292928) - N) +
      1073741824 * s2 * (((κ1 : ℝ) - 1048576) * a + ((κ2 : ℝ) - 1048576) * b + ((κ3 : ℝ) - 1048576) * c) := by
  have h := cst_ge ha hb hc
  unfold valN
  rw [Nat.cast_sub (by norm_num at *; omega), Nat.cast_add, Nat.cast_sub (by norm_num at *; omega)]
  push_cast; ring
theorem valN_le {s2 κ1 κ2 κ3 a b c m N : ℕ} (ha : s2 * a ≤ 17179869184) (hb : s2 * b ≤ 17179869184) (hc : s2 * c ≤ 17179869184) (k1 : κ1 ≤ 2097152) (k2 : κ2 ≤ 2097152) (k3 : κ3 ≤ 2097152) (hm : m ≤ 2 ^ 62) :
    valN s2 κ1 κ2 κ3 a b c m N ≤ 2 ^ 129 := by
  have e : s2 * 1073741824 * (a * κ1 + b * κ2 + c * κ3) = 1073741824 * (s2 * a * κ1 + s2 * b * κ2 + s2 * c * κ3) := by ring
  have := Nat.mul_le_mul ha k1
  have := Nat.mul_le_mul hb k2
  have := Nat.mul_le_mul hc k3
  unfold valN
  rw [e]
  refine (Nat.sub_le _ _).trans ?_
  have : 170141183460469231731687303715884105728 - (1295968478626882475285020672 + s2 * 1125899906842624 * (a + b + c)) ≤ 170141183460469231731687303715884105728 := Nat.sub_le _ _
  norm_num at *; omega

/-- a side of a cell: `b`: the lower end of the box -/
structure Side (s2 b u0 u1 : ℕ) : Prop where
  ok : IvOk u0 u1
  le : b ≤ u0
  w : s2 * (u1 - b) ≤ 17179869184
theorem Side.lo {s2 b u0 u1 : ℕ} (h : Side s2 b u0 u1) : Side s2 b u0 ((u0 + u1) / 2) := by
  obtain ⟨⟨a, b', c⟩, d, e⟩ := h
  exact ⟨⟨a, by omega, by omega⟩, d, (Nat.mul_le_mul_left _ (by omega)).trans e⟩
theorem Side.hi {s2 b u0 u1 : ℕ} (h : Side s2 b u0 u1) : Side s2 b ((u0 + u1) / 2) u1 := by
  obtain ⟨⟨a, b', c⟩, d, e⟩ := h
  exact ⟨⟨by omega, by omega, c⟩, by omega, e⟩
theorem Side.wid {s2 b u0 u1 : ℕ} (h : Side s2 b u0 u1) : s2 * (u1 - u0) ≤ 17179869184 := (Nat.mul_le_mul_left _ (by have := h.le; omega)).trans h.w
theorem Side.off {s2 b u0 u1 : ℕ} (h : Side s2 b u0 u1) : s2 * (u0 - b) ≤ 17179869184 := (Nat.mul_le_mul_left _ (by have := h.ok.2.1; omega)).trans h.w

/-- every entry of the table is some direction -/
def TabOk (tab : List Rf) : Prop := ∀ i, ∃ j, RfOk (nthR tab (Nat.mod i 16)) j

variable {tab : List Rf} (tb : TabOk tab) {s2 : ℕ} {fa fb fc' κ1 κ2 κ3 : ℕ → ℕ} (la : ∀ i ∈ l, fa i < 16384) (lb : ∀ i ∈ l, fb i < 16384) (lc : ∀ i ∈ l, fc' i < 16384)
  (b1 : ∀ i ∈ l, κ1 i ≤ 2097152) (b2 : ∀ i ∈ l, κ2 i ≤ 2097152) (b3 : ∀ i ∈ l, κ3 i ≤ 2097152) {x y z : ℕ}

/-- the program `cells` after reading a node of the tree; `ih`: the program one level lower -/
def nodeC (F : TriF) (tab : List Rf) (one H H1 Q0 s2 : ℕ) (t : Tri) (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (j' x0 x1 y0 y1 z0 z1 M : ℕ) (k : ℕ → ℕ → Bool) (q : ℕ) : Bool :=
      Nat.rec (motive := fun _ => Bool) (leaf F tab one H H1 Q0 s2 t (Nat.mod j' 16777216) x0 x1 y0 y1 z0 z1 M fun M => fc (Nat.shiftRight j' 24) fun j => k j M) (fun q _ =>
      Nat.rec (motive := fun _ => Bool) (fc (Nat.div (Nat.add x0 x1) 2) fun m => ih j' x0 m y0 y1 z0 z1 M fun j M => ih j m x1 y0 y1 z0 z1 M k) (fun q _ =>
      Nat.rec (motive := fun _ => Bool) (fc (Nat.div (Nat.add y0 y1) 2) fun m => ih j' x0 x1 y0 m z0 z1 M fun j M => ih j x0 x1 m y1 z0 z1 M k) (fun _ _ =>
        fc (Nat.div (Nat.add z0 z1) 2) fun m => ih j' x0 x1 y0 y1 z0 m M fun j M => ih j x0 x1 y0 y1 m z1 M k) q) q) q
theorem cells_succ' (F : TriF) (tab : List Rf) (one H H1 Q0 s2 : ℕ) (t : Tri) (n : ℕ) : cells F tab one H H1 Q0 s2 t (n + 1) = fun j x0 x1 y0 y1 z0 z1 M k => fc (Nat.shiftRight j 2) fun j' => fc (Nat.mod j 4) fun q => nodeC F tab one H H1 Q0 s2 t (cells F tab one H H1 Q0 s2 t n) j' x0 x1 y0 y1 z0 z1 M k q := rfl
theorem cells_succ (F : TriF) (tab : List Rf) (one H H1 Q0 s2 : ℕ) (t : Tri) (n j x0 x1 y0 y1 z0 z1 M : ℕ) (k : ℕ → ℕ → Bool) :
    cells F tab one H H1 Q0 s2 t (n + 1) j x0 x1 y0 y1 z0 z1 M k = nodeC F tab one H H1 Q0 s2 t (cells F tab one H H1 Q0 s2 t n) (Nat.shiftRight j 2) x0 x1 y0 y1 z0 z1 M k (Nat.mod j 4) := by
  rw [cells_succ']
  show (fc (Nat.shiftRight j 2) fun j' => fc (Nat.mod j 4) fun q => nodeC F tab one H H1 Q0 s2 t (cells F tab one H H1 Q0 s2 t n) j' x0 x1 y0 y1 z0 z1 M k q) = _
  rw [fcE, fcE]
section
variable (F : TriF) (tab : List Rf) (one H H1 Q0 s2 : ℕ) (t : Tri) (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool) (j x0 x1 y0 y1 z0 z1 M : ℕ) (k : ℕ → ℕ → Bool)
theorem node0 : nodeC F tab one H H1 Q0 s2 t ih j x0 x1 y0 y1 z0 z1 M k 0 = leaf F tab one H H1 Q0 s2 t (Nat.mod j 16777216) x0 x1 y0 y1 z0 z1 M fun M => fc (Nat.shiftRight j 24) fun j => k j M := rfl
theorem node1 : nodeC F tab one H H1 Q0 s2 t ih j x0 x1 y0 y1 z0 z1 M k (0 + 1) = ih j x0 (Nat.div (Nat.add x0 x1) 2) y0 y1 z0 z1 M fun j M => ih j (Nat.div (Nat.add x0 x1) 2) x1 y0 y1 z0 z1 M k := by
  show (fc (Nat.div (Nat.add x0 x1) 2) fun m => ih j x0 m y0 y1 z0 z1 M fun j M => ih j m x1 y0 y1 z0 z1 M k) = _
  rw [fcE]
theorem node2 : nodeC F tab one H H1 Q0 s2 t ih j x0 x1 y0 y1 z0 z1 M k (0 + 1 + 1) = ih j x0 x1 y0 (Nat.div (Nat.add y0 y1) 2) z0 z1 M fun j M => ih j x0 x1 (Nat.div (Nat.add y0 y1) 2) y1 z0 z1 M k := by
  show (fc (Nat.div (Nat.add y0 y1) 2) fun m => ih j x0 x1 y0 m z0 z1 M fun j M => ih j x0 x1 m y1 z0 z1 M k) = _
  rw [fcE]
theorem node3 (q : ℕ) : nodeC F tab one H H1 Q0 s2 t ih j x0 x1 y0 y1 z0 z1 M k (q + 1 + 1 + 1) = ih j x0 x1 y0 y1 z0 (Nat.div (Nat.add z0 z1) 2) M fun j M => ih j x0 x1 y0 y1 (Nat.div (Nat.add z0 z1) 2) z1 M k := by
  show (fc (Nat.div (Nat.add z0 z1) 2) fun m => ih j x0 x1 y0 y1 z0 m M fun j M => ih j x0 x1 y0 y1 m z1 M k) = _
  rw [fcE]
end

/-- the function of the triangle in the row `i` -/
def fun1 (s2 : ℕ) (fa fb fc' κ1 κ2 κ3 : ℕ → ℕ) (x y z i : ℕ) : ℝ → ℝ → ℝ → ℝ :=
  val s2 ((fa i : ℝ) - 8192) ((fb i : ℝ) - 8192) ((fc' i : ℝ) - 8192) ((κ1 i : ℝ) - 1048576) ((κ2 i : ℝ) - 1048576) ((κ3 i : ℝ) - 1048576) x y z

include tb la lb lc b1 b2 b3
theorem leaf_sound {x0 x1 y0 y1 z0 z1 j : ℕ} (hx : Side s2 x x0 x1) (hy : Side s2 y y0 y1) (hz : Side s2 z z0 z1) {M : ℕ → ℕ} (hM : ∀ i ∈ l, M i ≤ 2 ^ 129) {k : ℕ → Bool}
    (h : leaf tri2 tab (ones l) (HB * ones l) (pk l fun _ => 18014398509481984) (pk l fun _ => 1152815951490580480) s2
      ⟨pk l fa, pk l fb, pk l fc', pk l fun i => abs1 (fa i), pk l fun i => abs1 (fb i), pk l fun i => abs1 (fc' i), pk l κ1, pk l κ2, pk l κ3, x, y, z⟩ j x0 x1 y0 y1 z0 z1 (pk l M) k = true) :
    ∃ M' : ℕ → ℕ, (∀ i ∈ l, M' i ≤ M i ∧ ∀ p q r, In p x0 x1 → In q y0 y1 → In r z0 z1 → (M' i : ℝ) ≤ 170141183460469231731687303715884105728 + fun1 s2 fa fb fc' κ1 κ2 κ3 x y z i p q r) ∧ k (pk l M') = true := by
  unfold leaf at h
  simp only [fcE, dir_eq] at h
  obtain ⟨s, hs⟩ : ∃ s, ∀ k, warm (Nat.mul 1073741824 (detN x0 y0 z0)) k = k s := ⟨_, fun _ => rfl⟩
  rw [hs, nsub x1, nsub y1, nsub z1, lx_eq, lx_eq, lx_eq] at h
  obtain ⟨j1, k1⟩ := tb j
  obtain ⟨j2, k2⟩ := tb (Nat.div j 16)
  obtain ⟨j3, k3⟩ := tb (Nat.div j 256)
  obtain ⟨j4, k4⟩ := tb (Nat.div j 4096)
  obtain ⟨j5, k5⟩ := tb (Nat.div j 65536)
  obtain ⟨j6, k6⟩ := tb (Nat.div j 1048576)
  rw [show (0:ℕ) = pk l fun _ => 0 by simpa using pk_mul 0 l fun _ => 0] at h
  obtain ⟨C, sm, tx, ty, tz, s', V, ma, mb, mc, ok, h⟩ := tri2_sound k1 k2 k3 k4 k5 k6 hx.ok hy.ok hz.ok (by norm_num : 18014398509481984 ≤ 2 ^ 55) la lb lc
    (fun i hi => lx_le hx.wid (b1 i hi)) (fun i hi => lx_le hy.wid (b2 i hi)) (fun i hi => lx_le hz.wid (b3 i hi)) h
  have bN (i) (hi : i ∈ l) : 0 + (corrT x0 x1 y0 y1 z0 z1 (fa i) (fb i) (fc' i) sm tx ty tz (ma i) (mb i) (mc i) + 85899345920 * (abs1 (fa i) + abs1 (fb i) + abs1 (fc' i))) ≤ 2 ^ 126 := by
    have := (ok i hi).2.2
    have := abs1_le (la i hi)
    have := abs1_le (lb i hi)
    have := abs1_le (lc i hi)
    norm_num at *; omega
  have bm (i) (hi : i ∈ l) : 0 + (V i).m ≤ 2 ^ 62 := by have := (ok i hi).2.1.m.1.trans (ok i hi).2.1.big.1; omega
  rw [nsub x0, nsub y0, nsub z0, valC_eq hx.off hy.off hz.off bN, mn_lane (fun i hi => (hM i hi).trans (by norm_num)) fun i hi =>
    (valN_le hx.off hy.off hz.off (b1 i hi) (b2 i hi) (b3 i hi) (bm i hi)).trans (by norm_num)] at h
  refine ⟨_, fun i hi => ⟨min_le_left _ _, fun p q r hp hq hr => ?_⟩, h⟩
  refine (Nat.cast_le.mpr (min_le_right _ _)).trans ?_
  rw [valN_cast hx.off hy.off hz.off (bN i hi)]
  have := cell_num (ok i hi).1 (ok i hi).2.1 (lx_cast hx.ok.2.1 hx.wid) (lx_cast hy.ok.2.1 hy.wid) (lx_cast hz.ok.2.1 hz.wid) hp hq hr
  unfold fun1 val
  rw [Nat.cast_sub hx.le, Nat.cast_sub hy.le, Nat.cast_sub hz.le]
  push_cast at this ⊢
  linarith

theorem cells_sound : ∀ (n : ℕ) {x0 x1 y0 y1 z0 z1 j : ℕ} (_ : Side s2 x x0 x1) (_ : Side s2 y y0 y1) (_ : Side s2 z z0 z1) {M : ℕ → ℕ} (_ : ∀ i ∈ l, M i ≤ 2 ^ 129) {k : ℕ → ℕ → Bool}
    (_ : cells tri2 tab (ones l) (HB * ones l) (pk l fun _ => 18014398509481984) (pk l fun _ => 1152815951490580480) s2
      ⟨pk l fa, pk l fb, pk l fc', pk l fun i => abs1 (fa i), pk l fun i => abs1 (fb i), pk l fun i => abs1 (fc' i), pk l κ1, pk l κ2, pk l κ3, x, y, z⟩ n j x0 x1 y0 y1 z0 z1 (pk l M) k = true),
    ∃ (j' : ℕ) (M' : ℕ → ℕ), (∀ i ∈ l, M' i ≤ M i ∧ ∀ p q r, In p x0 x1 → In q y0 y1 → In r z0 z1 → (M' i : ℝ) ≤ 170141183460469231731687303715884105728 + fun1 s2 fa fb fc' κ1 κ2 κ3 x y z i p q r) ∧
      k j' (pk l M') = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by exact absurd h (by simp [cells])
  | n + 1, x0, x1, y0, y1, z0, z1, j, hx, hy, hz, M, hM, k, h => by
    rw [cells_succ] at h
    generalize Nat.mod j 4 = q at h
    generalize Nat.shiftRight j 2 = j' at h
    rcases q with _ | _ | _ | q
    · rw [node0] at h
      obtain ⟨M', a, h⟩ := leaf_sound tb la lb lc b1 b2 b3 hx hy hz hM h
      exact ⟨_, M', a, h⟩
    · rw [node1] at h
      obtain ⟨j1, M1, a1, h⟩ := cells_sound n hx.lo hy hz hM h
      obtain ⟨j2, M2, a2, h⟩ := cells_sound n hx.hi hy hz (fun i hi => (a1 i hi).1.trans (hM i hi)) h
      refine ⟨j2, M2, fun i hi => ⟨(a2 i hi).1.trans (a1 i hi).1, fun p q r hp hq hr => ?_⟩, h⟩
      rcases le_total (p * 1073741824) (((x0 + x1) / 2 : ℕ) : ℝ) with g | g
      · exact (Nat.cast_le.mpr (a2 i hi).1).trans ((a1 i hi).2 p q r ⟨hp.1, g⟩ hq hr)
      · exact (a2 i hi).2 p q r ⟨g, hp.2⟩ hq hr
    · rw [node2] at h
      obtain ⟨j1, M1, a1, h⟩ := cells_sound n hx hy.lo hz hM h
      obtain ⟨j2, M2, a2, h⟩ := cells_sound n hx hy.hi hz (fun i hi => (a1 i hi).1.trans (hM i hi)) h
      refine ⟨j2, M2, fun i hi => ⟨(a2 i hi).1.trans (a1 i hi).1, fun p q r hp hq hr => ?_⟩, h⟩
      rcases le_total (q * 1073741824) (((y0 + y1) / 2 : ℕ) : ℝ) with g | g
      · exact (Nat.cast_le.mpr (a2 i hi).1).trans ((a1 i hi).2 p q r hp ⟨hq.1, g⟩ hr)
      · exact (a2 i hi).2 p q r hp ⟨g, hq.2⟩ hr
    · rw [node3] at h
      obtain ⟨j1, M1, a1, h⟩ := cells_sound n hx hy hz.lo hM h
      obtain ⟨j2, M2, a2, h⟩ := cells_sound n hx hy hz.hi (fun i hi => (a1 i hi).1.trans (hM i hi)) h
      refine ⟨j2, M2, fun i hi => ⟨(a2 i hi).1.trans (a1 i hi).1, fun p q r hp hq hr => ?_⟩, h⟩
      rcases le_total (r * 1073741824) (((z0 + z1) / 2 : ℕ) : ℝ) with g | g
      · exact (Nat.cast_le.mpr (a2 i hi).1).trans ((a1 i hi).2 p q r hp hq ⟨hr.1, g⟩)
      · exact (a2 i hi).2 p q r hp hq ⟨g, hr.2⟩

end Cell
end Lines.TriS
