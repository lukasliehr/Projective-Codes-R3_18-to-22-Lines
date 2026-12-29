import Lines.Gen18LenK
import Lines.GenEnd
import Lines.SparseL

/-! # Exit L of the search: soundness for up to 25 lines, 52 labels

`okLen_sound`: a real state never passes `okLen`. The bounds for complete stars, for paths and for the sum are `Rows.Sparse.demand_bound` and `Rows.Sparse.upper`. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen.W
set_option exponentiation.threshold 600
open Tammes Hull27 Rows.Sparse Tammes.FaceK
variable {H tb U a b m : ℕ} {f : Dart → ℝ} {cap x : ℝ}

/-- the number of the quotient edge -/
def ky (tb : ℕ) (e : Dart) : ℕ := (tb >>> (13 * (64 * e.1 + e.2))) % 8192
/-- the numbers in `T` begin with 4096 and are multiples of 9 from there -/
def Kbig (tb : ℕ) : Prop := ∀ a < 52, ∀ b < 52, 4096 ≤ ky tb (a, b) ∧ (ky tb (a, b) - 4096) % 9 = 0

/-- the edges that were read are the pairwise different edges `F` and repetitions; `x`: the sum of the debts -/
def Inv (H : ℕ) (f : Dart → ℝ) (cap : ℝ) (tb U : ℕ) (x : ℝ) : Prop :=
  ∃ F : List Dart, (∀ e ∈ F, kn H e.1 e.2) ∧ (F.map (ky tb)).Nodup ∧ (∀ i, 4096 ≤ i → (U.testBit i = true ↔ ∃ e ∈ F, ky tb e = i)) ∧ (U >>> 4096) % 511 = F.length % 511 ∧
    cap * F.length ≤ (F.map f).sum + x

theorem Inv.mono (I : Inv H f cap tb U x) {y : ℝ} (hy : x ≤ y) : Inv H f cap tb U y :=
  let ⟨F, a, b, c, d, e⟩ := I; ⟨F, a, b, c, d, by linarith⟩
theorem Inv.low {q : ℕ} (I : Inv H f cap tb U x) (hq : q < 4096) : Inv H f cap tb (U ||| 1 <<< q) x := by
  obtain ⟨F, a, b, c, d, e⟩ := I
  refine ⟨F, a, b, fun i hi => ?_, ?_, e⟩
  · rw [Nat.testBit_or, bit_one, show decide (i = q) = false by simpa using (show i ≠ q by omega), Bool.or_false]; exact c i hi
  · rw [Nat.shiftRight_or_distrib, show (1 <<< q) >>> 4096 = 0 by
      rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hq), Nat.or_zero]
    exact d

theorem or_add_of : ∀ V W : ℕ, V &&& W = 0 → V ||| W = V + W := by
  intro V
  induction V using Nat.strong_induction_on with
  | _ V ih =>
    intro W e
    by_cases z : V = 0
    · subst z; simp
    have h := ih (V / 2) (by omega) (W / 2) (by rw [← Nat.and_div_two, e])
    rw [← Nat.or_div_two] at h
    have a := Nat.or_mod_two_eq_one (a := V) (b := W)
    have c := Nat.and_mod_two_eq_one (a := V) (b := W)
    rw [e] at c
    omega
theorem or_pow {V m : ℕ} (h : V.testBit m = false) : V ||| 2 ^ m = V + 2 ^ m := by
  refine or_add_of _ _ (Nat.eq_of_testBit_eq fun i => ?_)
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases q : m = i
  · subst q; simp [h]
  · simp [q]
theorem pow_mod {m : ℕ} (h : m % 9 = 0) : 2 ^ m % 511 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rw [pow_mul, Nat.pow_mod]; norm_num

theorem lenE_ok (kb : Kbig tb) (a4 : a < 52) (b4 : b < 52) (I : Inv H f cap tb U x) (kab : kn H a b) (hf : f (a, b) ≤ cap) :
    Inv H f cap tb (lenE tb (64 * a + b) U) (x + (cap - f (a, b))) := by
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := I
  obtain ⟨k4, k9⟩ := kb a a4 b b4
  have ek : lenE tb (64 * a + b) U = U ||| 1 <<< ky tb (a, b) := rfl
  rw [ek]
  have bits (i : ℕ) : (U ||| 1 <<< ky tb (a, b)).testBit i = true ↔ U.testBit i = true ∨ i = ky tb (a, b) := by
    rw [Nat.testBit_or, bit_one]; simp
  by_cases old : U.testBit (ky tb (a, b)) = true
  · have same : U ||| 1 <<< ky tb (a, b) = U := Nat.eq_of_testBit_eq fun i => by
      rw [Bool.eq_iff_iff, bits]; exact ⟨fun t => t.elim id fun e => e ▸ old, Or.inl⟩
    rw [same]
    exact ⟨F, h1, h2, h3, h4, by linarith⟩
  · refine ⟨(a, b) :: F, ?_, ?_, fun i hi => ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact kab
      · exact h1 e he
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun t => old ?_, h2⟩
      obtain ⟨e, he, q⟩ := List.mem_map.mp t
      exact (h3 _ k4).mpr ⟨e, he, q⟩
    · rw [bits, h3 i hi]
      constructor
      · rintro (⟨e, he, q⟩ | rfl)
        · exact ⟨e, List.mem_cons_of_mem _ he, q⟩
        · exact ⟨_, List.mem_cons_self .., rfl⟩
      · rintro ⟨e, he, q⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr q.symm
        · exact Or.inl ⟨e, he, q⟩
    · have sh : (1 <<< ky tb (a, b)) >>> 4096 = 2 ^ (ky tb (a, b) - 4096) := by
        rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.pow_div k4 (by norm_num)]
      rw [Nat.shiftRight_or_distrib, sh, or_pow, Nat.add_mod, pow_mod k9, h4, List.length_cons]
      · omega
      · rw [Nat.testBit_shiftRight, show 4096 + (ky tb (a, b) - 4096) = ky tb (a, b) by omega]; simpa using old
    · rw [List.map_cons, List.sum_cons, List.length_cons]; push_cast; linarith

/-- the darts of the paths are known -/
def Edg (H K : ℕ) : Prop := ∀ x < 64, ∀ y < 64, K.testBit (64 * x + y) = true → kn H x y
theorem Edg.sub {V : ℕ} (h : Edg H V) (s : ∀ i, U.testBit i = true → V.testBit i = true) : Edg H U := fun x hx y hy b => h x hx y hy (s _ b)
theorem lenE_sub {q i : ℕ} (h : U.testBit i = true) : (lenE tb q U).testBit i = true := by
  unfold lenE; rw [lor_eq, Nat.testBit_or, h, Bool.true_or]

theorem consecutive_append (a : ℕ) (l : List ℕ) (b : ℕ) : consecutive a (l ++ [b]) = consecutive a l ++ [(l.getLastD a, b)] := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp only [List.cons_append, consecutive, ih, List.getLastD_cons]

theorem lenP_low {k : ℕ → ℕ → Bool} (hk : ∀ W U, k W U = true → Edg H U) : ∀ {r W U : ℕ}, lenP tb k r W U = true → Edg H U := by
  intro r
  induction r with
  | zero => intro W U ok; exact hk W U ok
  | succ r ih =>
    intro W U ok
    have ok' : lenP tb k r (W >>> 6) (lenE tb (W % 4096) (U ||| 1 <<< (W % 4096))) = true := by unfold lenP at ok; simp only [fc] at ok; exact ok
    exact (ih ok').sub fun i h => lenE_sub (by rw [Nat.testBit_or, h, Bool.true_or])

theorem lenP_ok (kb : Kbig tb) (h52 : ∀ a b, kn H a b → a < 52 ∧ b < 52) (hf : ∀ a b, kn H a b → f (a, b) ≤ cap) {k : ℕ → ℕ → Bool} (hk : ∀ W U, k W U = true → Edg H U) :
    ∀ {r W U : ℕ} {x : ℝ}, Inv H f cap tb U x → lenP tb k r W U = true →
    ∃ (l : List ℕ) (U' : ℕ), l.length = r ∧ l.getLastD ((W >>> (6 * r)) % 64) = W % 64 ∧ (∀ e ∈ consecutive ((W >>> (6 * r)) % 64) l, kn H e.1 e.2) ∧
      Inv H f cap tb U' (x + (cap * r - ((consecutive ((W >>> (6 * r)) % 64) l).map f).sum)) ∧ k (W >>> (6 * r)) U' = true := by
  intro r
  induction r with
  | zero => intro W U x I ok; exact ⟨[], U, rfl, rfl, by simp [consecutive], by simpa [consecutive] using I, ok⟩
  | succ r ih =>
    intro W U x I ok
    have ok' : lenP tb k r (W >>> 6) (lenE tb (W % 4096) (U ||| 1 <<< (W % 4096))) = true := by unfold lenP at ok; simp only [fc] at ok; exact ok
    have q : W % 4096 = 64 * ((W >>> 6) % 64) + W % 64 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have low := lenP_low hk ok'
    rw [q] at ok' low
    have kab : kn H ((W >>> 6) % 64) (W % 64) := low _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) (lenE_sub (by rw [Nat.testBit_or, bit_one]; simp))
    obtain ⟨a4, b4⟩ := h52 _ _ kab
    obtain ⟨l, U', l1, l2, l3, l4, l5⟩ := ih (lenE_ok kb a4 b4 (I.low (by omega)) kab (hf _ _ kab)) ok'
    have sh : (W >>> 6) >>> (6 * r) = W >>> (6 * (r + 1)) := by rw [← Nat.shiftRight_add]; congr 1; ring
    rw [sh] at l2 l3 l4 l5
    refine ⟨l ++ [W % 64], U', by simp [l1], by simp [List.getLastD_eq_getLast?], ?_, l4.mono (le_of_eq ?_), l5⟩
    · rw [consecutive_append, l2]
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact l3 e he
      · rw [List.mem_singleton.mp he]; exact kab
    · rw [consecutive_append, l2, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; push_cast; ring

theorem row_eq (H a b : ℕ) : (((H >>> (512 * a)) % 2 ^ 512) >>> (8 * b)) % 256 = tf H b a ∨ (64 ≤ b ∨ 64 ≤ a) := by
  by_cases hb : 64 ≤ b
  · exact Or.inr (Or.inl hb)
  by_cases ha : 64 ≤ a
  · exact Or.inr (Or.inr ha)
  left
  rw [tf_eq (by omega) (by omega), th, fld]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show 512 * a + (8 * b + i) = 8 * (64 * a + b) + i by ring]
  by_cases hi : i < 8
  · simp [hi, show 8 * b + i < 512 by omega]
  · simp [hi]
theorem row_big (A b : ℕ) (hb : 64 ≤ b) : ((A % 2 ^ 512) >>> (8 * b)) % 256 = 0 := by
  have : (A % 2 ^ 512) >>> (8 * b) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [this]


theorem lenS_low {A : ℕ} {q : ℕ → ℕ → ℕ} {k : ℕ → Bool} (hk : ∀ U, k U = true → Edg H U) : ∀ {r b U : ℕ}, lenS tb A q k r b U = true → Edg H U := by
  intro r
  induction r with
  | zero =>
    intro b U ok
    have ok' : and2 (Nat.blt 0 b) (k U) = true := ok
    rw [and2_iff'] at ok'
    exact hk U ok'.2
  | succ r ih =>
    intro b U ok
    have ok' : lenS tb A q k r ((A >>> (8 * b)) % 256) (lenE tb (q ((A >>> (8 * b)) % 256) b) U) = true := by unfold lenS at ok; simp only [fc] at ok; exact ok
    exact (ih ok').sub fun i h => lenE_sub h

/-- the neighbour after `i` steps around `a` -/
def stp (H a b : ℕ) : ℕ → ℕ
  | 0 => b
  | i + 1 => tf H (stp H a b i) a
theorem stp_succ (H a b i : ℕ) : stp H a (tf H b a) i = stp H a b (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [stp, ih]; rfl

theorem lenS_ok (kb : Kbig tb) (h52 : ∀ a b, kn H a b → a < 52 ∧ b < 52) (hf : ∀ a b, kn H a b → f (a, b) ≤ cap) (ha : a < 64) (tz : tf H 0 a = 0) {q : ℕ → ℕ → ℕ} {ed : ℕ → Dart}
    (hq : ∀ b, tf H b a ≠ 0 → kn H (ed b).1 (ed b).2 ∧ q (tf H b a) b = 64 * (ed b).1 + (ed b).2) {k : ℕ → Bool} :
    ∀ {r b U : ℕ} {x : ℝ}, Inv H f cap tb U x → lenS tb ((H >>> (512 * a)) % 2 ^ 512) q k r b U = true →
    ∃ U', b ≠ 0 ∧ (∀ i < r, tf H (stp H a b i) a ≠ 0) ∧ Inv H f cap tb U' (x + ∑ i ∈ range r, (cap - f (ed (stp H a b i)))) ∧ k U' = true := by
  intro r
  induction r with
  | zero =>
    intro b U x I ok
    have ok' : and2 (Nat.blt 0 b) (k U) = true := ok
    rw [and2_iff', Nat.blt_eq] at ok'
    exact ⟨U, by omega, by simp, by simpa using I, ok'.2⟩
  | succ r ih =>
    intro b U x I ok
    have ok' : lenS tb ((H >>> (512 * a)) % 2 ^ 512) q k r ((((H >>> (512 * a)) % 2 ^ 512) >>> (8 * b)) % 256) (lenE tb (q ((((H >>> (512 * a)) % 2 ^ 512) >>> (8 * b)) % 256) b) U) = true := by
      unfold lenS at ok; simp only [fc] at ok; exact ok
    have ce : (((H >>> (512 * a)) % 2 ^ 512) >>> (8 * b)) % 256 = tf H b a := by
      rcases row_eq H a b with e | e | e
      · exact e
      · rw [row_big _ _ e]; unfold tf; rw [if_neg (by omega)]
      · omega
    rw [ce] at ok'
    have c0 : tf H b a ≠ 0 := by
      by_contra c0
      rw [c0] at ok'
      clear I ih ok ce hq
      have : ∀ {r U : ℕ}, lenS tb ((H >>> (512 * a)) % 2 ^ 512) q k r 0 U = true → False := by
        intro r
        induction r with
        | zero => intro U ok; have ok' : and2 (Nat.blt 0 0) (k U) = true := ok; rw [and2_iff'] at ok'; exact absurd ok'.1 (by simp)
        | succ r ih =>
          intro U ok
          have ok' : lenS tb ((H >>> (512 * a)) % 2 ^ 512) q k r ((((H >>> (512 * a)) % 2 ^ 512) >>> (8 * 0)) % 256) (lenE tb (q ((((H >>> (512 * a)) % 2 ^ 512) >>> (8 * 0)) % 256) 0) U) = true := by
            unfold lenS at ok; simp only [fc] at ok; exact ok
          rw [(row_eq H a 0).resolve_right (by omega), tz] at ok'
          exact ih ok'
      exact this ok'
    obtain ⟨ke, qe⟩ := hq b c0
    rw [qe] at ok'
    obtain ⟨a4, b4⟩ := h52 _ _ ke
    obtain ⟨U', _, l2, l3, l4⟩ := ih (lenE_ok kb a4 b4 I ke (hf _ _ ke)) ok'
    refine ⟨U', fun z => c0 (by rw [z]; exact tz), fun i hi => ?_, l3.mono (le_of_eq ?_), l4⟩
    · match i with
      | 0 => exact c0
      | i + 1 => rw [← stp_succ]; exact l2 i (by omega)
    · rw [sum_range_succ', add_assoc]
      simp only [stp_succ]
      rw [add_comm (∑ i ∈ range r, _)]; rfl

theorem all_iff₁ {n : ℕ} {f : ℕ → Bool} : all n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    have : all (n + 1) f = and2 (f n) (all n f) := rfl
    rw [this, and2_iff', Nat.forall_lt_succ_right, ← ih, and_comm]
theorem dig_mod (G a : ℕ) : dig G a = (G >>> (4 * a)) % 16 := by
  unfold dig; exact Nat.and_two_pow_sub_one_eq_mod _ 4


theorem sum_lr (g : ℕ → ℝ) (d : ℕ) : ((List.range d).map g).sum = ∑ i ∈ range d, g i := by
  induction d with
  | zero => simp
  | succ d ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

variable {N n : ℕ} {τ : Equiv.Perm (Fin N)} {T : Atlas N} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {G D K₀ K Z s S : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {pr : Prices}

theorem val_nonneg (hull : IsHullA τ T c Y R g) (sep : Sep c Y) (h1 : c < 1) (r : Real T τ D cost n K₀ H Z G s φ) {e : Dart} (h : kn H e.1 e.2) : 0 ≤ Rows.Sparse.val c Y φ e := by
  have dd := sep.2 _ _ (hull.reg.ne (r.kn_edge hull.reg h))
  exact mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr dd) (by linarith))


/-- the first `d` neighbours around a vertex of degree `d` are different -/
theorem stp_nodup (reg : T.Regular) (r₀ : Real T τ D cost n K₀ H Z G s φ) {d : ℕ} (hd : (T.nbr (φ a)).card = d) (nz : ∀ i < d, tf H (stp H a b i) a ≠ 0) : ((List.range d).map (stp H a b)).Nodup := by
  have claim : ∀ m < d, ∀ i < m, stp H a b i ≠ stp H a b m := by
    intro m
    induction m with
    | zero => intro _ i hi; omega
    | succ m ih =>
      intro hm i hi e
      match i with
      | i + 1 =>
        have t1 := r₀.part.rot _ _ (nz i (by omega))
        have t2 := r₀.part.rot _ _ (nz m (by omega))
        have e' : tf H (stp H a b i) a = tf H (stp H a b m) a := e
        rw [e', t2] at t1
        exact ih (by omega) i (by omega) t1.symm
      | 0 =>
        have all := reg.cycle (φ a) (fun v => ∃ j < m + 1, φ (stp H a b j) = v) (by
          rintro _ - ⟨j, hj, rfl⟩
          have tu := (r₀.part.edge _ _ (nz j (by omega))).2
          rw [tu]
          by_cases l : j + 1 < m + 1
          · exact ⟨j + 1, l, rfl⟩
          · obtain rfl : j = m := by omega
            exact ⟨0, by omega, by rw [e]; rfl⟩) (φ (stp H a b 0)) (r₀.part.edge _ _ (nz 0 (by omega))).1 ⟨0, by omega, rfl⟩
        have sub : T.nbr (φ a) ⊆ (range (m + 1)).image fun j => φ (stp H a b j) := by
          intro y hy
          have ey : T.edge (φ a) y := by simpa [Atlas.nbr] using hy
          obtain ⟨j, hj, q⟩ := all y (reg.rev ey)
          exact mem_image.mpr ⟨j, mem_range.mpr hj, q⟩
        have := (card_le_card sub).trans card_image_le
        rw [card_range, hd] at this
        omega
  refine (List.nodup_map_iff_inj_on (List.nodup_range)).mpr fun i hi j hj e => ?_
  have hi := List.mem_range.mp hi
  have hj := List.mem_range.mp hj
  rcases lt_trichotomy i j with l | l | l
  · exact absurd e (claim j hj i l)
  · exact l
  · exact absurd e.symm (claim i hi j l)

/-- the debts in `S` are large enough -/
structure Debt (pr : Prices) (S : ℕ) : Prop where
  star : ∀ d < 16, pr.cap * d ≤ (S >>> (32 * d)) % 4294967296 + if 3 ≤ d then pr.star d else 0
  path : ∀ r < 8, pr.cap * r ≤ (S >>> (32 * (r + 16))) % 4294967296 + if 2 ≤ r then pr.path r else 0

/-- the common part of the two sorts of stars -/
theorem star_ok (hull : IsHullA τ T c Y R g) (sep : Sep c Y) (h0 : 0 ≤ c) (h1 : c < 1) (h2 : 1 ≤ 2 * c ^ 2) (B : Bounds pr T c Y) (r₀ : Real T τ D cost n K₀ H Z G s φ) (n25 : n ≤ 25) (kb : Kbig tb)
    (db : Debt pr S) {a b d U R' : ℕ} {q : ℕ → ℕ → ℕ} {ed : ℕ → Dart} {k : ℕ → Bool} (I : Inv H (Rows.Sparse.val c Y φ) pr.cap tb U (R' : ℝ)) (ha : a < 64) (hd : d = dig G a)
    (hq : ∀ b, tf H b a ≠ 0 → kn H (ed b).1 (ed b).2 ∧ q (tf H b a) b = 64 * (ed b).1 + (ed b).2) (he : ∀ l : List ℕ, l.length = d → (Demand.star a l).edges H = l.map ed)
    (ok : lenS tb ((H >>> (512 * a)) % 2 ^ 512) q k d b U = true) :
    ∃ U', Inv H (Rows.Sparse.val c Y φ) pr.cap tb U' ((R' + (S >>> (32 * d)) % 4294967296 : ℕ) : ℝ) ∧ k U' = true := by
  have hf : ∀ a b, kn H a b → Rows.Sparse.val c Y φ (a, b) ≤ pr.cap := fun a b q => cap_val hull h0 h1 B r₀ q
  have h52 : ∀ a b, kn H a b → a < 52 ∧ b < 52 := fun a b q => by have l := r₀.kn_lab q; have := r₀.top _ l.1; have := r₀.top _ l.2; omega
  have tz : tf H 0 a = 0 := by by_contra t; have := (r₀.part.lt _ (r₀.part.dom _ _ t).1).1; omega
  obtain ⟨U', b0, l1, l2, l3⟩ := lenS_ok kb h52 hf ha tz hq I ok
  refine ⟨U', l2.mono ?_, l3⟩
  have d16 : d < 16 := by rw [hd, dig_mod]; exact Nat.mod_lt _ (by norm_num)
  have dl := db.star d d16
  set l := (List.range d).map (stp H a b) with el
  have ll : l.length = d := by simp [el]
  have es : ∑ i ∈ range d, (pr.cap - Rows.Sparse.val c Y φ (ed (stp H a b i))) = (pr.cap : ℝ) * d - (((Demand.star a l).edges H).map (Rows.Sparse.val c Y φ)).sum := by
    rw [he l ll, el, List.map_map, List.map_map, sum_lr, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm]; rfl
  have tl : ∀ y ∈ l, tf H y a ≠ 0 := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy; exact l1 i (List.mem_range.mp hi)
  have kl : ∀ e ∈ (Demand.star a l).edges H, kn H e.1 e.2 := by
    rw [he l ll]
    intro e h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact (hq y (tl y hy)).1
  have p0 : 0 ≤ (((Demand.star a l).edges H).map (Rows.Sparse.val c Y φ)).sum := List.sum_nonneg fun x hx => by
    obtain ⟨e, h, rfl⟩ := List.mem_map.mp hx; exact val_nonneg hull sep h1 r₀ (kl e h)
  have pb : (((if 3 ≤ d then pr.star d else 0 : ℕ)) : ℝ) ≤ (((Demand.star a l).edges H).map (Rows.Sparse.val c Y φ)).sum := by
    by_cases d3 : 3 ≤ d
    · rw [if_pos d3]
      by_cases z : pr.star d = 0
      · rw [z]; simpa using p0
      have dg := (r₀.dg a ha (by omega)).2
      have := demand_bound (d := .star a l) hull sep h0 h1 h2 B r₀ (by
        simp only [Demand.shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        exact ⟨⟨ha, by omega, by omega, stp_nodup hull.reg r₀ (by omega) l1⟩, fun b hb => ⟨seen_eq.mpr (Or.inr (tl b hb)), Or.inr (bne_iff_ne.mpr (tl b hb))⟩⟩)
        kl (by simp only [Demand.pay, ll]; omega)
      simpa only [Demand.pay, ll] using this
    · rw [if_neg d3]; simpa using p0
  have dl' : (pr.cap : ℝ) * d ≤ ((S >>> (32 * d)) % 4294967296 : ℕ) + ((if 3 ≤ d then pr.star d else 0 : ℕ) : ℝ) := by exact_mod_cast dl
  rw [es]; push_cast at dl' pb ⊢
  linarith

theorem lenD_low {k : ℕ → ℕ → ℕ → Bool} (hk : ∀ W U R, k W U R = true → Edg H U) {W U R : ℕ} (ok : lenD tb S H G k W U R = true) : Edg H U := by
  unfold lenD at ok; simp only [fc] at ok
  rw [sel_eq, sel_eq] at ok
  split_ifs at ok
  · exact lenS_low (fun U h => hk _ U _ h) ok
  · exact lenS_low (fun U h => hk _ U _ h) ok
  · refine lenP_low (fun W U h => ?_) ok
    rw [and2_iff'] at h
    exact hk _ U _ h.2

theorem lenD_ok (hull : IsHullA τ T c Y R g) (sep : Sep c Y) (h0 : 0 ≤ c) (h1 : c < 1) (h2 : 1 ≤ 2 * c ^ 2) (B : Bounds pr T c Y) (r₀ : Real T τ D cost n K₀ H Z G s φ) (n25 : n ≤ 25) (kb : Kbig tb)
    (db : Debt pr S) {k : ℕ → ℕ → ℕ → Bool} (hk : ∀ W U R, k W U R = true → Edg H U) {W U R' : ℕ} (I : Inv H (Rows.Sparse.val c Y φ) pr.cap tb U (R' : ℝ)) (ok : lenD tb S H G k W U R' = true) :
    ∃ W' U' R'' : ℕ, Inv H (Rows.Sparse.val c Y φ) pr.cap tb U' (R'' : ℝ) ∧ k W' U' R'' = true := by
  have hf : ∀ a b, kn H a b → Rows.Sparse.val c Y φ (a, b) ≤ pr.cap := fun a b q => cap_val hull h0 h1 B r₀ q
  have h52 : ∀ a b, kn H a b → a < 52 ∧ b < 52 := fun a b q => by have l := r₀.kn_lab q; have := r₀.top _ l.1; have := r₀.top _ l.2; omega
  have rot : ∀ a b, tf H b a ≠ 0 → kn H (tf H b a) b := fun a b t => by
    have t1 := r₀.part.rot _ _ t
    have t2 : tf H a (tf H b a) ≠ 0 := by rw [t1]; have := (r₀.part.lt _ (r₀.part.dom _ _ t).1).1; omega
    have t3 := r₀.part.rot _ _ t2
    rw [t1] at t3
    exact Or.inl (by rw [t3]; have := (r₀.part.lt _ (r₀.part.dom _ _ t).2.1).1; omega)
  have ha : (W >>> 6) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  unfold lenD at ok; simp only [fc] at ok
  rw [sel_eq, sel_eq] at ok
  split_ifs at ok with q0 q6
  · have d6 : (G >>> (4 * ((W >>> 6) % 64))) % 16 < 6 := by rw [Nat.blt_eq] at q6; exact q6
    obtain ⟨U', x, y⟩ := star_ok hull sep h0 h1 h2 B r₀ n25 kb db (ed := fun b => (tf H b ((W >>> 6) % 64), b)) I ha (dig_mod _ _).symm (fun b t => ⟨rot _ b t, rfl⟩)
      (fun l hl => by show (if l.length ≤ 5 then _ else _) = _; rw [if_pos (by rw [hl]; omega)]; rfl) ok
    exact ⟨_, U', _, x, y⟩
  · have d6 : ¬ (G >>> (4 * ((W >>> 6) % 64))) % 16 < 6 := by rw [Nat.blt_eq] at q6; exact q6
    obtain ⟨U', x, y⟩ := star_ok hull sep h0 h1 h2 B r₀ n25 kb db (ed := fun b => ((W >>> 6) % 64, b)) I ha (dig_mod _ _).symm (fun b t => ⟨Or.inr t, rfl⟩)
      (fun l hl => by show (if l.length ≤ 5 then _ else _) = _; rw [if_neg (by rw [hl]; omega)]) ok
    exact ⟨_, U', _, x, y⟩
  · obtain ⟨l, U', l1, l2, l3, l4, l5⟩ := lenP_ok kb h52 hf (fun V U h => by rw [and2_iff'] at h; exact hk _ U _ h.2) I ok
    rw [and2_iff', beq_iff] at l5
    refine ⟨_, U', _, l4.mono ?_, l5.2⟩
    have r8 : W % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have dl := db.path (W % 8) r8
    set a := ((W >>> 6) >>> (6 * (W % 8))) % 64 with ea
    have la : l.getLastD a = anti a := l2.trans l5.1.symm
    have p0 : 0 ≤ ((consecutive a l).map (Rows.Sparse.val c Y φ)).sum := List.sum_nonneg fun x hx => by
      obtain ⟨e, h, rfl⟩ := List.mem_map.mp hx; exact val_nonneg hull sep h1 r₀ (l3 e h)
    have pb : (((if 2 ≤ W % 8 then pr.path (W % 8) else 0 : ℕ)) : ℝ) ≤ ((consecutive a l).map (Rows.Sparse.val c Y φ)).sum := by
      by_cases d2 : 2 ≤ W % 8
      · rw [if_pos d2]
        by_cases z : pr.path (W % 8) = 0
        · rw [z]; simpa using p0
        have l1' : l.length = W % 8 := l1
        have := demand_bound (d := .path a l) hull sep h0 h1 h2 B r₀ (by simp only [Demand.shape, decide_eq_true_eq]; exact ⟨by omega, la⟩) l3 (by simp only [Demand.pay, l1']; omega)
        simp only [Demand.pay, l1'] at this; exact this
      · rw [if_neg d2]; simpa using p0
    have dl' : (pr.cap : ℝ) * (W % 8 : ℕ) ≤ ((S >>> (32 * (W % 8 + 16))) % 4294967296 : ℕ) + ((if 2 ≤ W % 8 then pr.path (W % 8) else 0 : ℕ) : ℝ) := by exact_mod_cast dl
    have goal : (R' : ℝ) + (pr.cap * (W % 8 : ℕ) - ((consecutive a l).map (Rows.Sparse.val c Y φ)).sum) ≤ ((R' + (S >>> (32 * (W % 8 + 16))) % 4294967296 : ℕ) : ℝ) := by
      push_cast at dl' pb ⊢
      linarith
    exact goal

/-- the numbers in `tb` are the same for the four darts of an edge -/
theorem tab_ok (ht : lenT tb = true) : Kbig tb ∧ ∀ {a b : ℕ}, a < 52 → b < 52 → ky tb (b, a) = ky tb (a, b) ∧ ky tb (anti a, anti b) = ky tb (a, b) := by
  have h : all 52 (fun a => all 52 fun b => and2 (and2 (Nat.ble 4096 (ky tb (a, b))) (Nat.beq (Nat.mod (Nat.sub (ky tb (a, b)) 4096) 9) 0))
      (and2 (Nat.beq (ky tb (b, a)) (ky tb (a, b))) (Nat.beq (ky tb (anti a, anti b)) (ky tb (a, b))))) = true := by
    unfold lenT at ht; simp only [fc] at ht; exact ht
  have h' : ∀ a < 52, ∀ b < 52, _ := fun a ha b hb => all_iff₁.mp (all_iff₁.mp h a ha) b hb
  simp only [and2_iff', beq_iff, Nat.ble_eq] at h'
  exact ⟨fun a ha b hb => (h' a ha b hb).1, fun ha hb => (h' _ ha _ hb).2⟩
theorem ky_orbit (ht : lenT tb = true) {a b : ℕ} (ha : a < 52) (hb : b < 52) : ky tb (b, a) = ky tb (a, b) ∧ ky tb (anti a, anti b) = ky tb (a, b) := (tab_ok ht).2 ha hb
theorem anti52 {a : ℕ} (h : a < 52) : anti a < 52 := by rw [anti_eq]; split_ifs <;> omega

/-- different edges together are not longer than the budget -/
theorem edges_le (hull : IsHullA τ T c Y R g) (sep : Sep c Y) (h1 : c < 1) (B : Bounds pr T c Y) (r₀ : Real T τ D cost n K₀ H Z G s φ) (Q : Quo T τ) (n25 : n ≤ 25) (ht : lenT tb = true)
    {F : List Dart} (f1 : ∀ e ∈ F, kn H e.1 e.2) (f2 : (F.map (ky tb)).Nodup) : (F.map (Rows.Sparse.val c Y φ)).sum ≤ pr.budget := by
  have lab {e : Dart} (he : kn H e.1 e.2) : (2 ≤ e.1 ∧ e.1 < 52) ∧ 2 ≤ e.2 ∧ e.2 < 52 := by
    have l := r₀.kn_lab he
    have := r₀.top _ l.1; have := r₀.top _ l.2; have := (r₀.part.lt _ l.1).1; have := (r₀.part.lt _ l.2).1
    omega
  have ka {e d : Dart} (he : kn H e.1 e.2) (hd : d ∈ orbit e) : ky tb d = ky tb e := by
    obtain ⟨⟨_, a4⟩, _, b4⟩ := lab he
    have o := ky_orbit ht a4 b4
    have o' := ky_orbit ht (anti52 a4) (anti52 b4)
    simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · rfl
    · exact o.1
    · exact o.2
    · exact o'.1.trans o.2
  have ko {e d : Dart} (he : kn H e.1 e.2) (hd : d ∈ orbit e) : kn H d.1 d.2 := by
    have sy {x y : ℕ} (q : tf H x y ≠ 0) : tf H (anti y) (anti x) ≠ 0 := by
      rw [r₀.part.sym _ _ q]
      have := (r₀.part.lt _ (r₀.part.dom _ _ q).2.2).1
      rw [anti_eq]; split_ifs <;> omega
    simp only [orbit, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact he
    · exact he.symm
    · exact (he.imp sy sy).symm
    · exact he.imp sy sy
  have no {e : Dart} (he : kn H e.1 e.2) : (orbit e).Nodup := by
    have ed := r₀.kn_edge hull.reg he
    have l := r₀.kn_lab he
    have n1 : e.1 ≠ e.2 := fun q => hull.reg.ne ed (congrArg φ q)
    have n2 : e.1 ≠ anti e.2 := fun q => by
      have := (r₀.part.anti _ l.2).2
      rw [← q] at this
      rw [this] at ed
      exact Q.loop _ (hull.reg.rev ed)
    have n3 : e.2 ≠ anti e.1 := fun q => n2 (by rw [q, anti_anti])
    have n4 : anti e.1 ≠ anti e.2 := fun q => n1 (by rw [← anti_anti (x := e.1), q, anti_anti])
    have n5 : e.1 ≠ anti e.1 := by rw [anti_eq]; split_ifs <;> omega
    simp only [orbit, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.ext_iff, not_and_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨Or.inl n1, Or.inl n5, Or.inl n2⟩, ⟨Or.inl n3, Or.inr n5⟩, Or.inl n4⟩
  have nd : (F.flatMap orbit).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun e he => no (f1 e he), ?_⟩
    have p := List.pairwise_map.mp f2
    refine List.Pairwise.imp_of_mem (fun {e e'} he he' q => ?_) p
    exact fun d d1 d2 => q ((ka (f1 e he) d1).symm.trans (ka (f1 e' he') d2))
  have up := upper hull sep h1 B r₀ (F.flatMap orbit).toFinset fun e he => by
    obtain ⟨d, hd, q⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp he)
    exact ko (f1 d hd) q
  rw [List.sum_toFinset _ nd, expand_val hull r₀ _ f1] at up
  linarith

/-- **Soundness of the exit L** -/
theorem okLen_sound (hull : IsHullA τ T c Y R g) (sep : Sep c Y) (h0 : 0 ≤ c) (h1 : c < 1) (h2 : 1 ≤ 2 * c ^ 2) (B : Bounds pr T c Y) (Q : Quo T τ) (n25 : n ≤ 25) (ht : lenT tb = true) (db : Debt pr S)
    (r₀ : Real T τ D cost n K H Z G s φ) {W : ℕ} (ok : okLen tb S pr.budget pr.cap W K H G = true) : False := by
  unfold okLen at ok
  have kb := (tab_ok ht).1
  let F : ℕ → ℕ → ℕ → ℕ → Bool := fun j => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ U R => and2 (Nat.beq (Nat.land (Nat.mod U (Nat.pow 2 4096)) (Nat.lor K (Nat.shiftRight K 4096))) (Nat.mod U (Nat.pow 2 4096)))
      (Nat.blt (Nat.add pr.budget R) (Nat.mul pr.cap (Nat.mod (Nat.shiftRight U 4096) 511))))
    (fun _ ih W U R => lenD tb S H G ih W U R) j
  have F0 (V : ℕ) {U R' : ℕ} (o : F 0 V U R' = true) : Edg H U ∧ pr.budget + R' < pr.cap * ((U >>> 4096) % 511) := by
    have o' : and2 (Nat.beq (Nat.land (U % Nat.pow 2 4096) (K ||| K >>> 4096)) (U % Nat.pow 2 4096)) (Nat.blt (pr.budget + R') (pr.cap * ((U >>> 4096) % 511))) = true := o
    rw [and2_iff', beq_iff, Nat.blt_eq, show Nat.pow 2 4096 = 2 ^ 4096 from rfl, land_eq] at o'
    refine ⟨fun x hx y hy b => ?_, o'.2⟩
    have lt : 64 * x + y < 4096 := by omega
    have e := congrArg (fun t => t.testBit (64 * x + y)) o'.1
    simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, lt, decide_true, Bool.true_and, b, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at e
    exact e.imp ((r₀.kv x hx y hy).1).mp ((r₀.kv y hy x hx).2).mp
  have low : ∀ j {V U R' : ℕ}, F j V U R' = true → Edg H U := by
    intro j
    induction j with
    | zero => exact fun {V} {_ _} o => (F0 V o).1
    | succ j ih => exact fun o => lenD_low (fun W U R h => ih h) o
  have I : Inv H (Rows.Sparse.val c Y φ) pr.cap tb 0 ((0 : ℕ) : ℝ) := ⟨[], by simp, by simp, by simp, by simp, by simp⟩
  suffices q : ∀ (j V U R' : ℕ), Inv H (Rows.Sparse.val c Y φ) pr.cap tb U (R' : ℝ) → F j V U R' = true → False from q _ _ _ _ I ok
  intro j
  induction j with
  | zero =>
    intro V U R' I o
    obtain ⟨L, f1, f2, -, f4, f5⟩ := I
    have lt := (F0 V o).2
    rw [f4] at lt
    have up := edges_le hull sep h1 B r₀ Q n25 ht f1 f2
    have le : pr.cap * (L.length % 511) ≤ pr.cap * L.length := Nat.mul_le_mul_left _ (Nat.mod_le _ _)
    have : ((pr.budget + R' : ℕ) : ℝ) < ((pr.cap * L.length : ℕ) : ℝ) := by exact_mod_cast lt.trans_le le
    push_cast at this
    linarith
  | succ j ih =>
    intro V U R' I o
    obtain ⟨W', U', R'', I', o'⟩ := lenD_ok hull sep h0 h1 h2 B r₀ n25 kb db (fun W U R h => low j h) I o
    exact ih _ _ _ I' o'

theorem exitL_sound (hull : IsHullA τ T c Y R g) (sep : Sep c Y) (h0 : 0 ≤ c) (h1 : c < 1) (h2 : 1 ≤ 2 * c ^ 2) (B : Bounds pr T c Y) (Q : Quo T τ) (n25 : n ≤ 25) (db : Debt pr S)
    {E t o : ℕ} (ok : exitL S pr.budget pr.cap E t o K H Z G s = true) (r₀ : Real T τ D cost n K H Z G s φ) : False := by
  unfold exitL at ok
  rw [and2_iff'] at ok
  exact okLen_sound hull sep h0 h1 h2 B Q n25 lenT_ok db r₀ ok.2
end Lines.Gen.W
#print axioms Lines.Gen.W.okLen_sound
