import Tammes.CertLane
import Tammes.Cert

/-! # Soundness of the packed check: from the lanes to the grid nodes, from the nodes to the triangulation -/

namespace Tammes.CertK
open FaceK (force and2 nd)
open Hull27

/-! ### The packed tables are the tables -/

/-- the entry of a packed table: side `s` of the node `p` -/
def PkOk (n : ℕ) (l : List ℕ) (s : ℕ × ℕ → ℕ) (P : Pk) : Prop :=
  P.AL = ofL ((lan n l).map fun x => lw 1 x.1 (s x.2)) ∧ P.XU = ofL ((lan n l).map fun x => up 2 x.1 (s x.2)) ∧ P.XL = ofL ((lan n l).map fun x => lw 3 x.1 (s x.2)) ∧
  P.NU = ofL ((lan n l).map fun x => up 4 x.1 (s x.2)) ∧ P.QU = ofL ((lan n l).map fun x => up 6 x.1 (s x.2))

structure TbOk (n : ℕ) (l : List ℕ) (T : Tb) : Prop where
  a : PkOk n l (fun p => p.1) T.a
  b : PkOk n l (fun p => p.2) T.b
  c : PkOk n l (fun p => n - 1 - p.1 - p.2) T.c
  one : T.one = ofL ((lan n l).map fun _ => 1)

/-- all entries are small -/
def Small (n : ℕ) (l : List ℕ) : Prop := ∀ r ∈ l, ∀ i < n, ∀ c < 8, (nd r i (5 + c)).natAbs ≤ 262143

theorem all_iff {n : ℕ} {f : ℕ → Bool} : FaceK.all n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [FaceK.all]
  | succ n ih =>
    have : FaceK.all (n + 1) f = and2 (f n) (FaceK.all n f) := rfl
    rw [this, and2_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h2 i h
      · exact h1
    · exact fun h => ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem small_sound {n : ℕ} {l : List ℕ} (h : small n l = true) : Small n l := by
  induction l with
  | nil => intro r hr; simp at hr
  | cons a l ih =>
    have h' : and2 (FaceK.all n fun i => FaceK.all 8 fun c => Nat.ble (nd a i (5 + c)).natAbs 262143) (small n l) = true := h
    obtain ⟨h1, h2⟩ := and2_iff.mp h'
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fun i hi c hc => Nat.le_of_ble_eq_true (all_iff.mp (all_iff.mp h1 i hi) c hc)
    · exact ih h2 r hr

theorem up_eq {n : ℕ} {l : List ℕ} (h : Small n l) {r i c : ℕ} (hr : r ∈ l) (hi : i < n) (hc : c < 8) : ((up c r i : ℕ) : ℤ) = 262144 + nd r i (5 + c) ∧ up c r i ≤ 524287 := by
  have := h r hr i hi c hc
  have e : up c r i = (262144 + nd r i (5 + c)).toNat := rfl
  omega
theorem lw_eq {n : ℕ} {l : List ℕ} (h : Small n l) {r i c : ℕ} (hr : r ∈ l) (hi : i < n) (hc : c < 8) : ((lw c r i : ℕ) : ℤ) = 262144 - nd r i (5 + c) ∧ lw c r i ≤ 524287 := by
  have := h r hr i hi c hc
  have e : lw c r i = (262144 - nd r i (5 + c)).toNat := rfl
  omega

theorem pkOf_ok {n : ℕ} (hn : (idx n).length = lanes n) {l : List ℕ} (h : Small n l) (s : ℕ × ℕ → ℕ) (lv : (ℕ → ℕ) → ℕ)
    (hl : ∀ g : ℕ → ℕ, (∀ i < n, g i < 4294967296) → lv g = ofL ((idx n).map fun p => g (s p))) : PkOk n l s (pkOf lv (4294967296 ^ lanes n) l) := by
  have u : ∀ c < 8, levs (4294967296 ^ lanes n) (fun r => lv (up c r)) l = ofL ((lan n l).map fun x => up c x.1 (s x.2)) := fun c hc =>
    levs_eq hn (v := fun r p => up c r (s p)) l fun r hr => hl _ fun i hi => lt_of_le_of_lt (up_eq h hr hi hc).2 (by norm_num)
  have w : ∀ c < 8, levs (4294967296 ^ lanes n) (fun r => lv (lw c r)) l = ofL ((lan n l).map fun x => lw c x.1 (s x.2)) := fun c hc =>
    levs_eq hn (v := fun r p => lw c r (s p)) l fun r hr => hl _ fun i hi => lt_of_le_of_lt (lw_eq h hr hi hc).2 (by norm_num)
  exact ⟨w 1 (by norm_num), u 2 (by norm_num), w 3 (by norm_num), u 4 (by norm_num), u 6 (by norm_num)⟩

theorem eqP_sound {a b : Pk} (h : eqP a b = true) : a = b := by
  simp only [eqP, and2_iff] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases a; cases b
  simp only [Pk.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩

/-- **The packed tables**: `tbOK` and `small` are evaluated once by the kernel. -/
theorem tbOK_sound {n : ℕ} (hn : (idx n).length = lanes n) {l : List ℕ} {T : Tb} (h : Small n l) (t : tbOK n l T = true) : TbOk n l T := by
  simp only [tbOK, and2_iff] at t
  obtain ⟨h1, h2, h3, h4⟩ := t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← eqP_sound h1]; exact pkOf_ok hn h _ _ fun g _ => lev0_eq n g
  · rw [← eqP_sound h2]; exact pkOf_ok hn h _ _ fun g hg => lev1_eq n g hg
  · rw [← eqP_sound h3]; exact pkOf_ok hn h _ _ fun g hg => lev2_eq n g hg
  · rw [← Nat.eq_of_beq_eq_true h4]
    exact levs_eq hn (v := fun _ _ => 1) l fun r _ => lev0_eq n _

/-! ### One face -/

/-- the function of a side at a node: `nodeV`, `r` the row, `f = (W, n, q, b)` -/
def ndv (r i : ℕ) (f : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  (if 0 ≤ f.1 then f.1 * nd r i 5 else f.1 * nd r i 6) + f.2.1 * nd r i 9 + f.2.2.1 * nd r i 11 + (if 0 ≤ f.2.2.2 then f.2.2.2 * nd r i 7 else f.2.2.2 * nd r i 8)

/-- the coefficients in the field `e` of an edge, for the dart with the orientation `o` -/
def fn (e : ℕ) : ℕ := e % 1024
def fq (e : ℕ) : ℕ := (e >>> 10) % 1024
def fb (e : ℕ) : ℕ := (e >>> 20) % 1024
def cof (W e o : ℕ) : ℤ × ℤ × ℤ × ℤ := (-(W : ℤ), fn e, fq e, if e >>> 30 = o then (fb e : ℤ) else -(fb e : ℤ))
def cab (W e : ℕ) : ℕ := W + fn e + (fq e + fb e)

/-- the value of a lane -/
def sv (W e o r i : ℕ) : ℕ := W * lw 1 r i + fn e * up 4 r i + (fq e * up 6 r i + fb e * if e >>> 30 = o then up 2 r i else lw 3 r i)

theorem sd_eq {α : Type} (P : Pk) (W e o : ℕ) (f : ℕ → ℕ → α) :
    sd P W e o f = f (W * P.AL + fn e * P.NU + (fq e * P.QU + fb e * if e >>> 30 = o then P.XU else P.XL)) (cab W e) := by
  have h : (Bool.rec (motive := fun _ => ℕ) P.XL P.XU (Nat.beq (Nat.shiftRight e 30) o) : ℕ) = if e >>> 30 = o then P.XU else P.XL := by
    by_cases c : e >>> 30 = o
    · rw [if_pos c]; have : Nat.beq (Nat.shiftRight e 30) o = true := by subst c; exact Nat.beq_refl _
      rw [this]
    · rw [if_neg c]; have : Nat.beq (Nat.shiftRight e 30) o = false := Bool.eq_false_iff.mpr fun h => c (Nat.eq_of_beq_eq_true h)
      rw [this]
  rw [← h]; rfl

theorem sv_pack {n : ℕ} {l : List ℕ} {s : ℕ × ℕ → ℕ} {P : Pk} (h : PkOk n l s P) (W e o : ℕ) :
    W * P.AL + fn e * P.NU + (fq e * P.QU + fb e * if e >>> 30 = o then P.XU else P.XL) = ofL ((lan n l).map fun x => sv W e o x.1 (s x.2)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hb : (if e >>> 30 = o then P.XU else P.XL) = ofL ((lan n l).map fun x => if e >>> 30 = o then up 2 x.1 (s x.2) else lw 3 x.1 (s x.2)) := by
    split_ifs <;> assumption
  rw [hb, h1, h4, h5, ofL_mul, ofL_mul, ofL_mul, ofL_mul, ofL_add, ofL_add, ofL_add]
  rfl

theorem sv_ndv {n : ℕ} {l : List ℕ} (h : Small n l) (W e o : ℕ) {r i : ℕ} (hr : r ∈ l) (hi : i < n) :
    ((sv W e o r i : ℕ) : ℤ) = ndv r i (cof W e o) + 262144 * (cab W e : ℕ) ∧ sv W e o r i ≤ 524287 * cab W e := by
  obtain ⟨a1, a2⟩ := lw_eq h hr hi (c := 1) (by norm_num)
  obtain ⟨b1, b2⟩ := up_eq h hr hi (c := 2) (by norm_num)
  obtain ⟨c1, c2⟩ := lw_eq h hr hi (c := 3) (by norm_num)
  obtain ⟨d1, d2⟩ := up_eq h hr hi (c := 4) (by norm_num)
  obtain ⟨e1, e2⟩ := up_eq h hr hi (c := 6) (by norm_num)
  norm_num at a1 b1 c1 d1 e1
  have x1 : (if 0 ≤ -(W : ℤ) then -(W : ℤ) * nd r i 5 else -(W : ℤ) * nd r i 6) = -(W : ℤ) * nd r i 6 := by
    split_ifs with c
    · have : (W : ℤ) = 0 := by omega
      simp [this]
    · rfl
  have x2 : ∀ u : ℤ, ∀ b : ℕ, (if 0 ≤ (b : ℤ) then (b : ℤ) * nd r i 7 else (b : ℤ) * nd r i 8) = b * nd r i 7 := fun _ b => if_pos (by omega)
  have x3 : ∀ b : ℕ, (if 0 ≤ -(b : ℤ) then -(b : ℤ) * nd r i 7 else -(b : ℤ) * nd r i 8) = -(b : ℤ) * nd r i 8 := fun b => by
    split_ifs with c
    · have : (b : ℤ) = 0 := by omega
      simp [this]
    · rfl
  constructor
  · unfold sv ndv cof cab
    by_cases c : e >>> 30 = o
    · simp only [if_pos c]; rw [x1, x2 0]; push_cast; rw [a1, b1, d1, e1]; ring
    · simp only [if_neg c]; rw [x1, x3]; push_cast; rw [a1, c1, d1, e1]; ring
  · unfold sv cab
    have y : (if e >>> 30 = o then up 2 r i else lw 3 r i) ≤ 524287 := by split_ifs; exacts [b2, c2]
    have z1 := Nat.mul_le_mul_left W a2
    have z2 := Nat.mul_le_mul_left (fn e) d2
    have z3 := Nat.mul_le_mul_left (fq e) e2
    have z4 := Nat.mul_le_mul_left (fb e) y
    calc _ ≤ W * 524287 + fn e * 524287 + (fq e * 524287 + fb e * 524287) := by omega
      _ = _ := by ring

/-- **The check of one face.** -/
theorem face_nodes {n : ℕ} {l : List ℕ} {T : Tb} (h : Small n l) (t : TbOk n l T) {W0 W1 W2 e0 e1 e2 o0 o1 o2 M : ℕ}
    (hA : cab W0 e0 + (cab W1 e1 + cab W2 e2) ≤ 4095) (hM : M ≤ 2147483647)
    (hl : le T.one ((W0 * T.a.AL + fn e0 * T.a.NU + (fq e0 * T.a.QU + fb e0 * if e0 >>> 30 = o0 then T.a.XU else T.a.XL))
      + ((W1 * T.b.AL + fn e1 * T.b.NU + (fq e1 * T.b.QU + fb e1 * if e1 >>> 30 = o1 then T.b.XU else T.b.XL))
      + (W2 * T.c.AL + fn e2 * T.c.NU + (fq e2 * T.c.QU + fb e2 * if e2 >>> 30 = o2 then T.c.XU else T.c.XL)))) M = true)
    {r i0 i1 i2 : ℕ} (hr : r ∈ l) (hi : i0 + i1 + i2 + 1 = n) :
    ndv r i0 (cof W0 e0 o0) + ndv r i1 (cof W1 e1 o1) + ndv r i2 (cof W2 e2 o2) ≤ (M : ℤ) - 262144 * (cab W0 e0 + (cab W1 e1 + cab W2 e2) : ℕ) := by
  rw [sv_pack t.a, sv_pack t.b, sv_pack t.c, t.one, ofL_add, ofL_add] at hl
  have key := le_sound hM (fun x hx => ?_) hl (r, i0, i1) (mem_lan hr (by omega))
  · obtain ⟨a1, _⟩ := sv_ndv h W0 e0 o0 hr (i := i0) (by omega)
    obtain ⟨b1, _⟩ := sv_ndv h W1 e1 o1 hr (i := i1) (by omega)
    obtain ⟨c1, _⟩ := sv_ndv h W2 e2 o2 hr (i := i2) (by omega)
    have e : n - 1 - i0 - i1 = i2 := by omega
    simp only [e] at key
    push_cast at a1 b1 c1 ⊢
    omega
  · obtain ⟨r', hr', hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    simp only [idx, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1] at hp
    obtain ⟨i, hi', j, hj, rfl⟩ := hp
    have a := (sv_ndv h W0 e0 o0 hr' (i := i) (by omega)).2
    have b := (sv_ndv h W1 e1 o1 hr' (i := j) (by omega)).2
    have c := (sv_ndv h W2 e2 o2 hr' (i := n - 1 - i - j) (by omega)).2
    show sv W0 e0 o0 r' i + (sv W1 e1 o1 r' j + sv W2 e2 o2 r' (n - 1 - i - j)) ≤ _
    omega

/-! ### One triangulation -/

/-- What is known about the tables: a bound at all nodes is a bound for all tiles. `n = m + 1`, `l` the rows. -/
def Grid (c0 : ℝ) (n : ℕ) (l : List ℕ) : Prop := ∀ (f0 f1 f2 : ℤ × ℤ × ℤ × ℤ) (M : ℤ), 0 ≤ f0.2.1 → 0 ≤ f1.2.1 → 0 ≤ f2.2.1 → 0 ≤ f0.2.2.1 → 0 ≤ f1.2.2.1 → 0 ≤ f2.2.2.1 →
  (∀ r ∈ l, ∀ i0 i1 i2, i0 + i1 + i2 + 1 = n → ndv r i0 f0 + ndv r i1 f1 + ndv r i2 f2 ≤ M) → TileBound c0 f0 f1 f2 M

/-- the field of the edge `u v` in `E` -/
def ef (E u v : ℕ) : ℕ := if u < v then (E >>> (31 * (v * (v - 1) / 2 + u))) % 2147483648 else (E >>> (31 * (u * (u - 1) / 2 + v))) % 2147483648
def dir (u v : ℕ) : ℕ := if u < v then 1 else 0

theorem edge_eq {α : Type} (E u v : ℕ) (f : ℕ → ℕ → α) : edge E u v f = f (ef E u v) (dir u v) := by
  unfold ef dir
  by_cases c : u < v
  · have : Nat.blt u v = true := by simpa using c
    rw [if_pos c, if_pos c]; unfold edge; rw [this]; rfl
  · have : Nat.blt u v = false := Bool.eq_false_iff.mpr fun h => c (by simpa using h)
    rw [if_neg c, if_neg c]; unfold edge; rw [this]; rfl

theorem ef_comm (E u v : ℕ) : ef E u v = ef E v u := by
  unfold ef
  rcases Nat.lt_trichotomy u v with c | rfl | c
  · rw [if_pos c, if_neg (by omega)]
  · rfl
  · rw [if_neg (by omega), if_pos c]

theorem ef_bit (E u v : ℕ) : ef E u v >>> 30 = 0 ∨ ef E u v >>> 30 = 1 := by
  have : ef E u v < 2147483648 := by unfold ef; split_ifs <;> exact Nat.mod_lt _ (by norm_num)
  rw [Nat.shiftRight_eq_div_pow]; omega

/-- the function of the dart `x u` that the certificate `(C, E)` describes -/
def cf (C E x u : ℕ) : ℤ × ℤ × ℤ × ℤ := cof (wt C x + wt C u) (ef E x u) (dir x u)

theorem faces_sound {c0 : ℝ} {n : ℕ} {l : List ℕ} {T : Tb} (g : Grid c0 n l) (h : Small n l) (t : TbOk n l T) (N C E : ℕ) (f : ℕ → ℕ → Bool) :
    ∀ k F B m a : ℕ, faces T N C E f k F B m a = true → ∃ L : List ((ℕ × ℕ × ℕ) × ℤ), L.map Prod.fst = dec k F ∧
      (∀ p ∈ L, (p.1.1 < N ∧ p.1.2.1 < N ∧ p.1.2.2 < N) ∧ TileBound c0 (cf C E p.1.1 p.1.2.1) (cf C E p.1.2.1 p.1.2.2) (cf C E p.1.2.2 p.1.1) p.2) ∧
      ∃ m' a' : ℕ, f m' a' = true ∧ (m' : ℤ) - 262144 * a' = m - 262144 * a + (L.map Prod.snd).sum := by
  intro k
  induction k with
  | zero => intro F B m a hf; exact ⟨[], rfl, by simp, m, a, hf, by simp⟩
  | succ k ih =>
    intro F B m a hf
    have e : faces T N C E f (k + 1) F B m a = and2 (and2 (Nat.blt (F % 32) N) (and2 (Nat.blt ((F >>> 5) % 32) N) (Nat.blt ((F >>> 10) % 32) N)))
      (edge E (F % 32) ((F >>> 5) % 32) fun e0 o0 => sd T.a (wt C (F % 32) + wt C ((F >>> 5) % 32)) e0 o0 fun S0 A0 =>
       edge E ((F >>> 5) % 32) ((F >>> 10) % 32) fun e1 o1 => sd T.b (wt C ((F >>> 5) % 32) + wt C ((F >>> 10) % 32)) e1 o1 fun S1 A1 =>
       edge E ((F >>> 10) % 32) (F % 32) fun e2 o2 => sd T.c (wt C ((F >>> 10) % 32) + wt C (F % 32)) e2 o2 fun S2 A2 =>
       and2 (Nat.ble (A0 + (A1 + A2)) 4095) (and2 (Nat.ble (B % 4294967296) 2147483647) (and2 (le T.one (S0 + (S1 + S2)) (B % 4294967296))
         (faces T N C E f k (F >>> 15) (B >>> 32) (m + B % 4294967296) (a + (A0 + (A1 + A2))))))) := rfl
    rw [e] at hf
    clear e
    simp only [edge_eq, sd_eq, and2_iff] at hf
    obtain ⟨⟨hx, hy, hz⟩, hA, hM, hl, hr⟩ := hf
    obtain ⟨L, h1, h2, m', a', h3, h4⟩ := ih _ _ _ _ hr
    have hA := Nat.le_of_ble_eq_true hA
    refine ⟨((F % 32, (F >>> 5) % 32, (F >>> 10) % 32), ((B % 4294967296 : ℕ) : ℤ) - 262144 * (cab (wt C (F % 32) + wt C ((F >>> 5) % 32)) (ef E (F % 32) ((F >>> 5) % 32))
      + (cab (wt C ((F >>> 5) % 32) + wt C ((F >>> 10) % 32)) (ef E ((F >>> 5) % 32) ((F >>> 10) % 32))
      + cab (wt C ((F >>> 10) % 32) + wt C (F % 32)) (ef E ((F >>> 10) % 32) (F % 32))) : ℕ)) :: L, ?_, ?_, m', a', h3, ?_⟩
    · rw [List.map_cons, h1]; rfl
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨⟨by simpa using hx, by simpa using hy, by simpa using hz⟩, g _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ fun r hr i0 i1 i2 hi => ?_⟩
        iterate 6 exact Int.natCast_nonneg _
        exact face_nodes h t hA (Nat.le_of_ble_eq_true hM) hl hr hi
      · exact h2 p hp
    · rw [h4, List.map_cons, List.sum_cons]; push_cast; ring

/-- the weights of a certificate -/
def wts (N C E : ℕ) : Wts N where
  w x := -(wt C x : ℕ)
  n x u := fn (ef E x u)
  q x u := fq (ef E x u)
  b x u := if ef E x u >>> 30 = dir x u then (fb (ef E x u) : ℤ) else -(fb (ef E x u) : ℤ)

theorem wts_ok (N C E : ℕ) : (wts N C E).Ok where
  n0 _ _ := Int.natCast_nonneg _
  q0 _ _ := Int.natCast_nonneg _
  ns x u := by simp only [wts, ef_comm E u x]
  qs x u := by simp only [wts, ef_comm E u x]

theorem dir_swap {x u : ℕ} (h : x ≠ u) : (dir x u = 1 ∧ dir u x = 0) ∨ (dir x u = 0 ∧ dir u x = 1) := by
  unfold dir
  rcases Nat.lt_or_gt_of_ne h with c | c
  · exact Or.inl ⟨if_pos c, if_neg (by omega)⟩
  · exact Or.inr ⟨if_neg (by omega), if_pos c⟩

theorem wts_b (N C E : ℕ) (x u : Fin N) (h : x ≠ u) : (wts N C E).b u x = -(wts N C E).b x u := by
  have ne : (x : ℕ) ≠ u := fun e => h (Fin.ext e)
  simp only [wts, ef_comm E u x]
  rcases ef_bit E x u with e | e <;> rcases dir_swap ne with ⟨c, d⟩ | ⟨c, d⟩ <;> simp [e, c, d]

theorem wts_f (N C E : ℕ) (x u : Fin N) : (wts N C E).f x u = cf C E x u := by
  simp only [Wts.f, wts, cf, cof]; push_cast; congr 1; ring

/-- a label as an element of `Fin N` -/
def fin (N : ℕ) [NeZero N] (x : ℕ) : Fin N := Fin.ofNat N x
/-- **The triangulation with the code `F`**: `2 N - 4` triples, 15 bits each -/
def triples (N : ℕ) [NeZero N] (F : ℕ) : List (Triple N) := (dec (2 * N - 4) F).map fun t => (fin N t.1, fin N t.2.1, fin N t.2.2)

theorem sumW_eq (C N : ℕ) : sumW C N = ∑ x : Fin N, wt C x := by
  rw [Fin.sum_univ_eq_sum_range fun i => wt C i]
  induction N with
  | zero => rfl
  | succ N ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem pi_hi : Real.pi < (31415926536 / 10 ^ 10 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)

/-- **One certificate excludes one triangulation.** -/
theorem one_sound {c0 : ℝ} (h1 : c0 < 1) {n : ℕ} {l : List ℕ} {T : Tb} (g : Grid c0 n l) (h : Small n l) (t : TbOk n l T) {N : ℕ} [NeZero N] {F C : ℕ}
    (hc : one T N F C = true) : SOut c0 (triples N F) := by
  have e : one T N F C = faces T N C (C >>> (10 * N) >>> (32 * (2 * N - 4))) (fun m a => Nat.blt (m * 10000000000 + 4117748322926592 * sumW C N) (a * 2621440000000000))
    (2 * N - 4) F (C >>> (10 * N)) 0 0 := rfl
  rw [e] at hc
  obtain ⟨L, h2, h3, m', a', h4, h5⟩ := faces_sound g h t N C _ _ _ _ _ _ _ hc
  set E := C >>> (10 * N) >>> (32 * (2 * N - 4)) with hE
  have h6 : m' * 10000000000 + 4117748322926592 * sumW C N < a' * 2621440000000000 := by simpa using h4
  have v : ∀ x < N, ((fin N x : Fin N) : ℕ) = x := fun x hx => Nat.mod_eq_of_lt hx
  have key := SOut.of_cert h1 (L.map fun p => ((fin N p.1.1, fin N p.1.2.1, fin N p.1.2.2), p.2)) (wts N C E) (wts_ok N C E) (fun x u => wts_b N C E x u) (fun p hp => ?_) ?_
  · have : (L.map fun p => ((fin N p.1.1, fin N p.1.2.1, fin N p.1.2.2), p.2)).map Prod.fst = triples N F := by
      rw [triples, ← h2, List.map_map, List.map_map]; rfl
    rwa [this] at key
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h3 q hq
    simp only [wts_f, v _ a1, v _ a2, v _ a3]; exact a4
  · have s : (L.map fun p => ((fin N p.1.1, fin N p.1.2.1, fin N p.1.2.2), p.2)).map Prod.snd = L.map Prod.snd := by rw [List.map_map]; rfl
    rw [s]
    have w : ((∑ x, (wts N C E).w x : ℤ) : ℝ) = -(sumW C N : ℕ) := by
      rw [sumW_eq]; simp only [wts]; push_cast; rw [Finset.sum_neg_distrib]
    rw [w]
    have s2 : (((L.map Prod.snd).sum : ℤ) : ℝ) = m' - 262144 * a' := by
      have : (L.map Prod.snd).sum = (m' : ℤ) - 262144 * a' := by push_cast at h5; linarith
      rw [this]; push_cast; ring
    have h7 : (m' : ℝ) * 10000000000 + 4117748322926592 * (sumW C N : ℕ) < a' * 2621440000000000 := by exact_mod_cast h6
    have w0 : (0 : ℝ) ≤ (sumW C N : ℕ) := Nat.cast_nonneg _
    have p := mul_le_mul_of_nonneg_right pi_hi.le w0
    rw [s2, div_lt_iff₀ (by positivity)]
    norm_num at p ⊢
    nlinarith

/-- **A list of triangulations with their certificates.** -/
theorem alls_sound {c0 : ℝ} (h1 : c0 < 1) {n : ℕ} {l : List ℕ} {T : Tb} (g : Grid c0 n l) (h : Small n l) (t : TbOk n l T) {N : ℕ} [NeZero N] {L : List (ℕ × ℕ)}
    (hc : alls T N L = true) : ∀ p ∈ L, SOut c0 (triples N p.1) := by
  induction L with
  | nil => intro p hp; simp at hp
  | cons a L ih =>
    have e : alls T N (a :: L) = and2 (one T N a.1 a.2) (alls T N L) := rfl
    rw [e, and2_iff] at hc
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact one_sound h1 g h t hc.1
    · exact ih hc.2 p hp

end Tammes.CertK
