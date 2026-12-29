import Lines.TriCellQ

/-! # A step with cells is sound 

`step_okC`: for products `x` with the angle sums a true `Stp.runC` leads to a box that still contains `x`; `shut_treeC`: the walk. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set
open Tammes.Loc.K.Ps (fc nd ones col mm mn2 HB B pk wo pk_add pk_mul pk_one pk_sub pk_cons pk_nil pk_congr nadd nmul nsub ones_eq col_eq HB_eq B_eq B_two HB_pos)
namespace Cell

/-! ## the tilts -/
/-- the tilt of the row `i`: `D`: the entries that are done, the last one first, with the edge in the first field; `X`: products above the lower ends -/
def tv (X : ℕ → ℝ) : List Up → ℕ → ℝ
  | [], _ => 0
  | u :: A, i => (if i = A.length then (bif u.s then -(u.i : ℝ) else (u.i : ℝ)) * X u.p else 0) + tv X A i
theorem tv_ge {X : ℕ → ℝ} : ∀ {A : List Up} {i : ℕ}, A.length ≤ i → tv X A i = 0
  | [], _, _ => rfl
  | u :: A, i, h => by
    rw [List.length_cons] at h
    rw [tv, if_neg (by omega), tv_ge (by omega), add_zero]

theorem slo_eq {l : List ℕ} {L : ℕ → ℕ} (hL : ∀ i ∈ l, L i < 16384) (f : Bool) : slo (ones l) (pk l L) f = pk l fun i => bif f then 64 * L i + 524288 else 1572864 - 64 * L i := by
  cases f
  · show Nat.sub (Nat.mul 1572864 (ones l)) (Nat.mul 64 (pk l L)) = _
    rw [nsub, nmul, nmul, pk_one, pk_mul, pk_sub fun i hi => by have := hL i hi; omega]; rfl
  · show Nat.add (Nat.mul 64 (pk l L)) (Nat.mul 524288 (ones l)) = _
    rw [nadd, nmul, nmul, pk_one, pk_mul, pk_add]; rfl

theorem tlt_sound {R p e : ℕ} (X : ℕ → ℝ) : ∀ (U : List Up) {r : ℕ} {κ : ℕ → ℕ} {A : List Up} {k : List Up → ℕ → ℕ → List Up → Bool}, r + U.length ≤ R → A.length = r → (∀ i < R, r ≤ i → 16384 ≤ κ i) →
    tlt p e U r (pk (List.range R) κ) A k = true →
    ∃ (U' : List Up) (r' : ℕ) (κ' : ℕ → ℕ) (A' : List Up), r' + U'.length ≤ R ∧ A'.length = r' ∧ r ≤ r' ∧ (∀ i < R, (κ' i : ℝ) * X e + tv X A i = κ i * X e + tv X A' i) ∧
      (∀ i < R, κ' i ≤ κ i + 16384 ∧ (i < r → κ' i = κ i)) ∧ k U' r' (pk (List.range R) κ') A' = true
  | [], r, κ, A, k, h1, h2, _, h => ⟨[], r, κ, A, h1, h2, le_rfl, fun _ _ => rfl, fun _ _ => ⟨by omega, fun _ => rfl⟩, h⟩
  | ⟨q, c, s⟩ :: U, r, κ, A, k, h1, h2, h3, h => by
    change (Bool.rec (motive := fun _ => Bool) (k (⟨q, c, s⟩ :: U) r (pk (List.range R) κ) A)
      (nd (Nat.ble c 16384) (fc (Nat.shiftLeft c (Nat.mul 160 r)) fun d => fc (Bool.rec (motive := fun _ => Nat) (Nat.add (pk (List.range R) κ) d) (Nat.sub (pk (List.range R) κ) d) s) fun K => fc (Nat.add r 1) fun r =>
        tlt p e U r K (⟨e, c, s⟩ :: A) k)) (Nat.beq q p) : Bool) = true at h
    rw [List.length_cons] at h1
    rcases hb : Nat.beq q p with _ | _
    · rw [hb] at h
      exact ⟨⟨q, c, s⟩ :: U, r, κ, A, by rw [List.length_cons]; exact h1, h2, le_rfl, fun _ _ => rfl, fun _ _ => ⟨by omega, fun _ => rfl⟩, h⟩
    · rw [hb] at h
      simp only [ndE, fcE, Nat.ble_eq] at h
      obtain ⟨hc, h⟩ := h
      have hr : r < R := by omega
      rw [lane_one c hr] at h
      set κ1 : ℕ → ℕ := fun i => bif s then κ i - (if i = r then c else 0) else κ i + (if i = r then c else 0) with hκ
      have e1 : (Bool.rec (motive := fun _ => ℕ) (Nat.add (pk (List.range R) κ) (pk (List.range R) fun i => if i = r then c else 0)) (Nat.sub (pk (List.range R) κ) (pk (List.range R) fun i => if i = r then c else 0)) s) =
          pk (List.range R) κ1 := by
        cases s
        · show Nat.add _ _ = _
          rw [nadd, pk_add]; rfl
        · show Nat.sub _ _ = _
          rw [nsub, pk_sub]; · rfl
          intro i hi
          split_ifs with g
          · exact hc.trans (h3 i (List.mem_range.mp hi) g.ge)
          · exact Nat.zero_le _
      rw [e1] at h
      have ne {i : ℕ} (g : i ≠ r) : κ1 i = κ i := by rw [hκ]; cases s <;> simp [g]
      obtain ⟨U', r', κ', A', a1, a2, a3, a4, a5, h⟩ := tlt_sound X U (r := r + 1) (κ := κ1) (A := ⟨e, c, s⟩ :: A) (by omega) (by rw [List.length_cons, h2]) (fun i hi g => by rw [ne (by omega)]; exact h3 i hi (by omega)) h
      refine ⟨U', r', κ', A', a1, a2, by omega, fun i hi => ?_, fun i hi => ⟨?_, fun g => ?_⟩, h⟩
      · have := a4 i hi
        simp only [tv, h2] at this
        by_cases g : i = r
        · subst g
          have hκi : ((κ1 i : ℕ) : ℝ) = κ i + (bif s then -(c : ℝ) else c) := by
            have hck : c ≤ κ i := hc.trans (h3 i hi le_rfl)
            rw [hκ]; cases s
            · simp only [cond, if_true]; push_cast; ring
            · simp only [cond, if_true]; rw [Nat.cast_sub hck]; ring
          rw [hκi, if_pos rfl] at this
          linarith
        · rw [ne g, if_neg g, zero_add] at this
          exact this
      · by_cases g : i = r
        · rw [(a5 i hi).2 (by omega), hκ, g]; cases s <;> simp <;> omega
        · have := (a5 i hi).1; rw [ne g] at this; exact this
      · rw [(a5 i hi).2 (by omega), ne (by omega)]

/-! ## all triangles -/
theorem tris_cons (F : TriF) (tab : List Rf) (one H H1 Q0 s2 : ℕ) (C A : ℕ → ℕ) (n ZL ZH a b c x y z : ℕ) (f g h : Bool) (T : List Tr) (p j : ℕ) (U : List Up) (r : ℕ) (D : List Up) (P : ℕ) (k : List Up → List Up → ℕ → Bool) :
    tris F tab one H H1 Q0 s2 C A n ZL ZH (⟨a, b, c, x, y, z, f, g, h⟩ :: T) p j U r D P k =
      tlt p x U r (slo one (C (Nat.add n x)) f) D fun U r K1 D => tlt (Nat.add p 1) y U r (slo one (C (Nat.add n y)) g) D fun U r K2 D => tlt (Nat.add p 2) z U r (slo one (C (Nat.add n z)) h) D fun U r K3 D =>
      cells F tab one H H1 Q0 s2 ⟨C a, C b, C c, A a, A b, A c, K1, K2, K3, at32 ZL x, at32 ZL y, at32 ZL z⟩ 24 j (at32 ZL x) (at32 ZH x) (at32 ZL y) (at32 ZH y) (at32 ZL z) (at32 ZH z) (Nat.mul 680564733841876926926749214863536422912 one) fun j M =>
      tris F tab one H H1 Q0 s2 C A n ZL ZH T (Nat.add p 3) j U r D (Nat.add P M) k := by
  show (fc (slo one (C (Nat.add n x)) f) fun K1 => tlt p x U r K1 D fun U r K1 D =>
      fc (slo one (C (Nat.add n y)) g) fun K2 => tlt (Nat.add p 1) y U r K2 D fun U r K2 D =>
      fc (slo one (C (Nat.add n z)) h) fun K3 => tlt (Nat.add p 2) z U r K3 D fun U r K3 D =>
      fc (at32 ZL x) fun x0 => fc (at32 ZH x) fun x1 => fc (at32 ZL y) fun y0 => fc (at32 ZH y) fun y1 => fc (at32 ZL z) fun z0 => fc (at32 ZH z) fun z1 =>
      cells F tab one H H1 Q0 s2 ⟨C a, C b, C c, A a, A b, A c, K1, K2, K3, x0, y0, z0⟩ 24 j x0 x1 y0 y1 z0 z1 (Nat.mul 680564733841876926926749214863536422912 one) fun j M =>
      fc (Nat.add P M) fun P => fc (Nat.add p 3) fun p => tris F tab one H H1 Q0 s2 C A n ZL ZH T p j U r D P k) = _
  simp only [fcE]

section tris
variable {rows : List ℕ} {tab : List Rf} {n s2 : ℕ} {st : List Iv} {C A : ℕ → ℕ}

/-- the products above the lower ends, units `2^-30` -/
def up (st : List Iv) (x : ℕ → ℝ) (e : ℕ) : ℝ := x e * 1073741824 - loN st e
/-- a triangle in the row `i`, without tilt -/
def triR (rows : List ℕ) (n s2 : ℕ) (st : List Iv) (x : ℕ → ℝ) (i : ℕ) (t : Tr) : ℝ :=
  4611686018427387904 * gT (wR (rows.getD i 0) t.a) (wR (rows.getD i 0) t.b) (wR (rows.getD i 0) t.c) (x t.x) (x t.y) (x t.z) +
    1073741824 * s2 * (64 * (sgn t.f * (wR (rows.getD i 0) (n + t.x) * up st x t.x) + sgn t.g * (wR (rows.getD i 0) (n + t.y) * up st x t.y) + sgn t.h * (wR (rows.getD i 0) (n + t.z) * up st x t.z)))

theorem triR_eq (rows : List ℕ) (n s2 : ℕ) (st : List Iv) (x : ℕ → ℝ) (i a b c x' y' z' : ℕ) (f g h : Bool) : triR rows n s2 st x i ⟨a, b, c, x', y', z', f, g, h⟩ =
    4611686018427387904 * gT ((wo 14 a (rows.getD i 0) : ℝ) - 8192) ((wo 14 b (rows.getD i 0) : ℝ) - 8192) ((wo 14 c (rows.getD i 0) : ℝ) - 8192) (x x') (x y') (x z') +
      1073741824 * s2 * (64 * (sgn f * (((wo 14 (n + x') (rows.getD i 0) : ℝ) - 8192) * up st x x') + sgn g * (((wo 14 (n + y') (rows.getD i 0) : ℝ) - 8192) * up st x y') + sgn h * (((wo 14 (n + z') (rows.getD i 0) : ℝ) - 8192) * up st x z'))) := rfl
theorem fun1_eq (s2 : ℕ) (fa fb fc' κ1 κ2 κ3 : ℕ → ℕ) (st : List Iv) (x : ℕ → ℝ) (x' y' z' i : ℕ) : fun1 s2 fa fb fc' κ1 κ2 κ3 (loN st x') (loN st y') (loN st z') i (x x') (x y') (x z') =
    4611686018427387904 * gT ((fa i : ℝ) - 8192) ((fb i : ℝ) - 8192) ((fc' i : ℝ) - 8192) (x x') (x y') (x z') +
      1073741824 * s2 * (((κ1 i : ℝ) - 1048576) * up st x x' + ((κ2 i : ℝ) - 1048576) * up st x y' + ((κ3 i : ℝ) - 1048576) * up st x z') := rfl
/-- the numbers of one triangle put together -/
theorem tri_num {M g s K1 K2 K3 u1 u2 u3 s1 s2 s3 L1 L2 L3 t0 t1 t2 t3 t4 P Q n S Z : ℝ} (m : M ≤ Z + (4611686018427387904 * g + 1073741824 * s * ((K1 - 1048576) * u1 + (K2 - 1048576) * u2 + (K3 - 1048576) * u3)))
    (w1 : K1 * u1 + t0 = (1048576 + s1 * (64 * L1)) * u1 + t1) (w2 : K2 * u2 + t1 = (1048576 + s2 * (64 * L2)) * u2 + t2) (w3 : K3 * u3 + t2 = (1048576 + s3 * (64 * L3)) * u3 + t3)
    (q : P ≤ Q + M + n * Z + S + 1073741824 * s * (t4 - t3)) :
    P ≤ Q + (n + 1) * Z + (4611686018427387904 * g + 1073741824 * s * (64 * (s1 * (L1 * u1) + s2 * (L2 * u2) + s3 * (L3 * u3))) + S) + 1073741824 * s * (t4 - t0) := by
  have e : (K1 - 1048576) * u1 + (K2 - 1048576) * u2 + (K3 - 1048576) * u3 = 64 * (s1 * (L1 * u1) + s2 * (L2 * u2) + s3 * (L3 * u3)) + (t3 - t0) := by linarith
  rw [e] at m
  have e2 : 1073741824 * s * (64 * (s1 * (L1 * u1) + s2 * (L2 * u2) + s3 * (L3 * u3)) + (t3 - t0)) + 1073741824 * s * (t4 - t3) =
      1073741824 * s * (64 * (s1 * (L1 * u1) + s2 * (L2 * u2) + s3 * (L3 * u3))) + 1073741824 * s * (t4 - t0) := by ring
  have e3 : (n + 1) * Z = n * Z + Z := by ring
  rw [e3]; linarith

theorem slo_real {L : ℕ} (h : L < 16384) (f : Bool) : ((bif f then 64 * L + 524288 else 1572864 - 64 * L : ℕ) : ℝ) = 1048576 + sgn f * (64 * ((L : ℝ) - 8192)) := by
  cases f
  · simp only [cond, sgn, Bool.false_eq_true, if_false]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  · simp only [cond, sgn, if_true]; push_cast; ring
theorem slo_bd {L : ℕ} (h : L < 16384) (f : Bool) : 16384 ≤ (bif f then 64 * L + 524288 else 1572864 - 64 * L : ℕ) ∧ (bif f then 64 * L + 524288 else 1572864 - 64 * L : ℕ) + 16384 ≤ 2097152 := by
  cases f <;> simp only [cond] <;> omega

variable (tb : TabOk tab) (hC : ∀ v, C v = pk (List.range rows.length) fun i => wo 14 v (rows.getD i 0)) (hA : ∀ v, A v = pk (List.range rows.length) fun i => abs1 (wo 14 v (rows.getD i 0)))
  (sd : ∀ e < st.length, Side s2 (loN st e) (loN st e) (hiN st e)) (lo : ∀ e, at32 (zLo st) e = loN st e) (hi : ∀ e, at32 (zHi st) e = hiN st e) {x : ℕ → ℝ} (inb : InB st x)
include tb hC hA sd lo hi inb

theorem tris_sound : ∀ (T : List Tr) (_ : ∀ t ∈ T, TrIn n st.length t) {p j r : ℕ} {U D : List Up} {Pf : ℕ → ℕ} {k : List Up → List Up → ℕ → Bool} (_ : r + U.length ≤ rows.length) (_ : D.length = r)
    (_ : tris tri2 tab (ones (List.range rows.length)) (HB * ones (List.range rows.length)) (pk (List.range rows.length) fun _ => 18014398509481984) (pk (List.range rows.length) fun _ => 1152815951490580480) s2 C A n (zLo st) (zHi st)
      T p j U r D (pk (List.range rows.length) Pf) k = true),
    ∃ (U' D' : List Up) (P' : ℕ → ℕ), D'.length + U'.length ≤ rows.length ∧ (∀ i < rows.length, P' i ≤ Pf i + T.length * 2 ^ 129 ∧ (P' i : ℝ) ≤ Pf i + T.length * 170141183460469231731687303715884105728 + (T.map (triR rows n s2 st x i)).sum +
      1073741824 * s2 * (tv (up st x) D' i - tv (up st x) D i)) ∧ k U' D' (pk (List.range rows.length) P') = true
  | [], _, _, _, r, U, D, Pf, k, h1, h2, h => ⟨U, D, Pf, by rw [h2]; exact h1, fun i _ => ⟨by simp, by simp⟩, h⟩
  | ⟨a, b, c, x', y', z', f, g, h'⟩ :: T, hT, p, j, r, U, D, Pf, k, h1, h2, h => by
    obtain ⟨-, -, -, t4, t5, t6⟩ := hT _ List.mem_cons_self
    rw [tris_cons] at h
    have wl (v : ℕ) : ∀ i ∈ List.range rows.length, wo 14 v (rows.getD i 0) < 16384 := fun i _ => wo14 _ _
    rw [hC (Nat.add n x'), slo_eq (wl _)] at h
    obtain ⟨U1, r1, κ1, D1, u1, d1, -, c1, k1, h⟩ := tlt_sound (up st x) U h1 h2 (fun i _ _ => (slo_bd (wo14 _ _) _).1) h
    rw [hC (Nat.add n y'), slo_eq (wl _)] at h
    obtain ⟨U2, r2, κ2, D2, u2, d2, -, c2, k2, h⟩ := tlt_sound (up st x) U1 u1 d1 (fun i _ _ => (slo_bd (wo14 _ _) _).1) h
    rw [hC (Nat.add n z'), slo_eq (wl _)] at h
    obtain ⟨U3, r3, κ3, D3, u3, d3, -, c3, k3, h⟩ := tlt_sound (up st x) U2 u2 d2 (fun i _ _ => (slo_bd (wo14 _ _) _).1) h
    simp only [lo, hi] at h
    have eM : Nat.mul 680564733841876926926749214863536422912 (ones (List.range rows.length)) = pk (List.range rows.length) fun _ => 680564733841876926926749214863536422912 := by rw [nmul, pk_one]
    rw [hC a, hC b, hC c, hA a, hA b, hA c, eM] at h
    have bd {κ' κ : ℕ → ℕ} {r : ℕ} {f : Bool} {e : ℕ} (q : ∀ i < rows.length, κ' i ≤ (bif f then 64 * wo 14 e (rows.getD i 0) + 524288 else 1572864 - 64 * wo 14 e (rows.getD i 0)) + 16384 ∧ (i < r → κ' i = (bif f then 64 * wo 14 e (rows.getD i 0) + 524288 else 1572864 - 64 * wo 14 e (rows.getD i 0)))) :
        ∀ i ∈ List.range rows.length, κ' i ≤ 2097152 := fun i hi => (q i (List.mem_range.mp hi)).1.trans (slo_bd (wo14 _ _) _).2
    obtain ⟨j', M, m1, h⟩ := cells_sound tb (wl a) (wl b) (wl c) (bd (κ := κ1) k1) (bd (κ := κ1) k2) (bd (κ := κ1) k3) 24 (sd x' t4) (sd y' t5) (sd z' t6) (fun i _ => by norm_num) h
    have eA : Nat.add (pk (List.range rows.length) Pf) (pk (List.range rows.length) M) = pk (List.range rows.length) fun i => Pf i + M i := by rw [nadd, pk_add]
    rw [eA] at h
    obtain ⟨U', D', P', a1, a2, h⟩ := tris_sound T (fun t ht => hT t (List.mem_cons_of_mem _ ht)) u3 d3 h
    refine ⟨U', D', P', a1, fun i hi => ⟨?_, ?_⟩, h⟩
    · have := (a2 i hi).1
      have := (m1 i (List.mem_range.mpr hi)).1
      rw [List.length_cons, add_mul, one_mul]
      norm_num at *; omega
    · have q := (a2 i hi).2
      have m := (m1 i (List.mem_range.mpr hi)).2 (x x') (x y') (x z') (inb x' t4) (inb y' t5) (inb z' t6)
      have w1 := c1 i hi
      have w2 := c2 i hi
      have w3 := c3 i hi
      rw [slo_real (wo14 _ _)] at w1 w2 w3
      rw [fun1_eq] at m
      rw [List.map_cons, List.sum_cons, List.length_cons, triR_eq]
      push_cast at q ⊢
      exact tri_num m w1 w2 w3 q
end tris

/-! ## the new ends -/
theorem news_sound {R s2 : ℕ} {Pf Nf : ℕ → ℕ} {st : List Iv} {x : ℕ → ℝ} (bP : ∀ i < R, Pf i < B) (bN : ∀ i < R, Nf i < B) (lo : ∀ e, at32 (zLo st) e = loN st e) : ∀ (D : List Up) {r : ℕ} {st' : List Iv} {k : List Iv → Bool},
    D.length = r → r ≤ R → (∀ i < r, (Pf i : ℝ) - Nf i ≤ 1073741824 * s2 * tv (up st x) D i) → InB st' x →
    news (pk (List.range R) Pf) (pk (List.range R) Nf) (s2 * 1073741824) (zLo st) D r st' k = true → ∃ st'', st''.length = st'.length ∧ InB st'' x ∧ k st'' = true
  | [], _, st', _, _, _, _, b, h => ⟨st', rfl, b, h⟩
  | ⟨e, c, s⟩ :: D, r, st', k, h1, h2, h3, b, h => by
    rw [List.length_cons] at h1
    subst h1
    change (fc (Nat.pred (D.length + 1)) fun r => fc (lan r (pk (List.range R) Pf)) fun a => fc (lan r (pk (List.range R) Nf)) fun b => fc (Nat.mul c (s2 * 1073741824)) fun d => nd (Nat.ble 1 d) <|
      Bool.rec (motive := fun _ => Bool)
        (nd (Nat.ble b a) (fc (Nat.add (at32 (zLo st) e) (Nat.div (Nat.sub a b) d)) fun v => news (pk (List.range R) Pf) (pk (List.range R) Nf) (s2 * 1073741824) (zLo st) D r (setLo st' e v) k))
        (nd (Nat.ble a b) (fc (Nat.add (at32 (zLo st) e) (Nat.add (Nat.div (Nat.sub b a) d) 1)) fun v => news (pk (List.range R) Pf) (pk (List.range R) Nf) (s2 * 1073741824) (zLo st) D r (setHi st' e v) k)) s) = true at h
    simp only [fcE, ndE, Nat.ble_eq, Nat.pred_succ, lo] at h
    have hr : D.length < R := by omega
    rw [lan_eq bP hr, lan_eq bN hr] at h
    obtain ⟨d1, h⟩ := h
    have key := h3 D.length (by omega)
    rw [tv, if_pos rfl, tv_ge le_rfl, add_zero] at key
    have rest : ∀ i < D.length, (Pf i : ℝ) - Nf i ≤ 1073741824 * s2 * tv (up st x) D i := fun i hi => by
      have := h3 i (by omega)
      rwa [tv, if_neg (by omega), zero_add] at this
    have dp : (0 : ℝ) < ((c * (s2 * 1073741824) : ℕ) : ℝ) := by exact_mod_cast d1
    have dv (u : ℕ) : ((u / (c * (s2 * 1073741824)) : ℕ) : ℝ) * ((c * (s2 * 1073741824) : ℕ) : ℝ) ≤ u ∧ (u : ℝ) ≤ (((u / (c * (s2 * 1073741824)) : ℕ) : ℝ) + 1) * ((c * (s2 * 1073741824) : ℕ) : ℝ) := by
      constructor
      · exact_mod_cast Nat.div_mul_le_self u _
      · have := (Nat.lt_div_mul_add (a := u) d1).le
        have : u ≤ (u / (c * (s2 * 1073741824)) + 1) * (c * (s2 * 1073741824)) := by rw [add_mul, one_mul]; exact this
        exact_mod_cast this
    have dc : ((c * (s2 * 1073741824) : ℕ) : ℝ) = 1073741824 * s2 * c := by push_cast; ring
    cases s with
    | false =>
      simp only [ndE, Nat.ble_eq, fcE] at h
      obtain ⟨g, h⟩ := h
      simp only [cond] at key
      refine (news_sound bP bN lo D rfl (by omega) rest (b.setLo fun _ => ?_) h).imp fun _ q => ⟨q.1.trans (setLo_len _ _ _), q.2⟩
      show ((loN st e + (Pf D.length - Nf D.length) / (c * (s2 * 1073741824)) : ℕ) : ℝ) ≤ _
      have q := (dv (Pf D.length - Nf D.length)).1
      rw [Nat.cast_sub g] at q
      have : ((Pf D.length - Nf D.length) / (c * (s2 * 1073741824)) : ℕ) ≤ up st x e := by
        refine le_of_mul_le_mul_right (q.trans (key.trans (le_of_eq ?_))) dp
        rw [dc]; ring
      unfold up at this
      push_cast at this ⊢; linarith
    | true =>
      simp only [ndE, Nat.ble_eq, fcE] at h
      obtain ⟨g, h⟩ := h
      simp only [cond] at key
      refine (news_sound bP bN lo D rfl (by omega) rest (b.setHi fun _ => ?_) h).imp fun _ q => ⟨q.1.trans (setHi_len _ _ _), q.2⟩
      show _ ≤ ((loN st e + ((Nf D.length - Pf D.length) / (c * (s2 * 1073741824)) + 1) : ℕ) : ℝ)
      have q := (dv (Nf D.length - Pf D.length)).2
      rw [Nat.cast_sub g] at q
      have : up st x e ≤ (((Nf D.length - Pf D.length) / (c * (s2 * 1073741824)) : ℕ) : ℝ) + 1 := by
        refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) ((neg_le_neg key).trans (le_trans (le_of_eq (by ring)) q))) dp
        rw [dc]; ring
      unfold up at this
      push_cast at this ⊢; linarith

/-! ## the step -/
theorem step_ok {G : Geo} (geo : geoOk G = true) {tab : List Rf} (tb : TabOk tab) {x : ℕ → ℝ} (sys : SysG G x) : StepOk G.E (Cell.run tri2 G tab) x := fun p st k len inb h => by
  obtain ⟨s, j, rows, ups, dead⟩ := p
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
    have sum1 : (G.T.map (triR rows G.n s2 st x i)).sum = 4611686018427387904 * (2 * π * ((List.range G.n).map (wR (rows.getD i 0))).sum) := by
      rw [← sys (wR (rows.getD i 0))]
      have z := lin0 geo fun e => wR (rows.getD i 0) (G.n + e) * up st x e
      have split : ∀ T : List Tr, (T.map (triR rows G.n s2 st x i)).sum = 4611686018427387904 * (T.map fun t => gT (wR (rows.getD i 0) t.a) (wR (rows.getD i 0) t.b) (wR (rows.getD i 0) t.c) (x t.x) (x t.y) (x t.z)).sum +
          1073741824 * s2 * (64 * (T.map fun t => (sgn t.f : ℝ) * (wR (rows.getD i 0) (G.n + t.x) * up st x t.x) + sgn t.g * (wR (rows.getD i 0) (G.n + t.y) * up st x t.y) + sgn t.h * (wR (rows.getD i 0) (G.n + t.z) * up st x t.z)).sum) := by
        intro T
        induction T with
        | nil => simp
        | cons t T ih => simp only [List.map_cons, List.sum_cons, ih, triR]; ring
      rw [split, z]; ring
    rw [sum1, sum_wR] at q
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

/-! ## the walk -/
open scoped RealInnerProductSpace
theorem step_okC {G : Geo} (geo : geoOk G = true) {j0 : ℕ} {tab : List Rf} (tb : Cell.tabOk j0 rfOk tab = true) {x : ℕ → ℝ} (sys : SysG G x) : StepOk G.E (Stp.runC G tab) x :=
  Cell.step_ok geo (fun i => ⟨_, Cell.tabOk_sound tb i⟩) sys

variable {N n : ℕ} {h : N = n + n} {c : ℝ} {M : List (Triple N)} {G : Geo} {Eh : List (Fin N × Fin N)} {C : (Fin n → V) → Prop}

/-- **A tree of states with cells and convexity cuts** -/
theorem shut_treeC [NeZero N] {j0 : ℕ} {tab : List Rf} {W : List (ℕ × ℕ × ℕ × ℕ)} {qs : List Quad} {regs : List (List Iv)} {t : Nd} {B : List Iv} (geo : geoOk G = true) (tb : Cell.tabOk j0 rfOk tab = true)
    (qm : quadOk G.E qs = true) (low : lowQ n (fun e => (lb Eh).getD e (0, 0)) M W qs = true) (known : ∀ A ∈ regs, Shut h c (QC h M) M G Eh A C) (len : Nat.beq B.length G.E = true)
    (ok : walkC G tab qs regs t B = true) : Shut h c (QC h M) M G Eh B C :=
  shut_walkW (fun _ y => step_okC geo tb y) qm (fun _ _ cv _ => cuts_of low cv) known len ok

/-- **A tree of states with cells, without cuts** -/
theorem shut_treeC0 {j0 : ℕ} {tab : List Rf} {regs : List (List Iv)} {t : Nd} {B : List Iv} (geo : geoOk G = true) (tb : Cell.tabOk j0 rfOk tab = true) (known : ∀ A ∈ regs, Shut h c (fun _ => True) M G Eh A C)
    (len : Nat.beq B.length G.E = true) (ok : walkC G tab [] regs t B = true) : Shut h c (fun _ => True) M G Eh B C :=
  shut_walkW (fun _ y => step_okC geo tb y) rfl (fun _ _ _ _ q hq => by cases hq) known len ok

end Lines.TriS
#print axioms Lines.TriS.shut_treeC
#print axioms Lines.TriS.shut_treeC0
