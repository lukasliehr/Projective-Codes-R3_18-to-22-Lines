import Lines.Forbid18V
import Lines.ForbidRimVK

/-! # The rim layer, all vertices of a row at the same time: the lanes

The meaning of `pq`, `aL`, `dg3`, `dgR`, `msR` of the packed test for functions `Ls 128 n f` (one value for each vertex). -/

noncomputable section
open Finset
local notation "dg" => Lines.Forbid.dig 40 1099511627775
namespace Lines.Forbid.V18
open Lines.Forbid.G

/-! ### The number of edges, exactly -/
theorem eE_ev {Z k : ℕ} (h : eE Z k ≠ 0) : k < 4096 ∧ k / 64 % 2 = 0 := by
  unfold eE at h
  cases e : ev k with
  | false => rw [e, cond_false] at h; exact absurd rfl h
  | true => exact ev_iff.mp e
theorem row_ge (Z : ℕ) {v : ℕ} (hv : v < 32) : ∑ k ∈ range 4096 with k / 128 = v, eE Z k ≤ cvl (eE Z) 4096 64 (63 + 128 * v) := by
  have e : cvl (eE Z) 4096 64 (63 + 128 * v) = ∑ k ∈ (range 64).image (fun y => 63 + 128 * v - y), eE Z k := by
    rw [sum_image fun x hx y hy h => by
      have hx := mem_range.mp hx
      have hy := mem_range.mp hy
      (try dsimp only at h)
      omega]
    exact sum_congr rfl fun y hy => by
      have hy := mem_range.mp hy
      rw [if_neg (by omega), if_pos (by omega)]
  rw [e]
  refine sum_le_sum_of_ne_zero fun k hk h0 => ?_
  obtain ⟨h1, h2⟩ := eE_ev h0
  have h3 := (mem_filter.mp hk).2
  exact mem_image.mpr ⟨63 + 128 * v - k, mem_range.mpr (by omega), by omega⟩
theorem col_ge (Z : ℕ) {v : ℕ} (hv : v < 32) : ∑ k ∈ range 4096 with k % 64 / 2 = v, eE Z k ≤ dg (edC Z) (2 * v) + dg (edC Z) (2 * v + 1) := by
  have e0 : dg (edC Z) (2 * v) + dg (edC Z) (2 * v + 1) = ∑ k ∈ range 2, dg (edC Z) (k + 2 * v) := by
    rw [sum_range_succ, sum_range_one, Nat.zero_add, Nat.add_comm 1]
  have e : ∑ k ∈ range 2, dg (edC Z) (k + 2 * v) = ∑ k ∈ (range 2 ×ˢ range 32).image (fun p : ℕ × ℕ => 128 * p.2 + (p.1 + 2 * v)), eE Z k := by
    rw [sum_image, sum_product' (range 2) (range 32) fun b i => eE Z (128 * i + (b + 2 * v))]
    · exact sum_congr rfl fun k hk => by rw [edC_dg, if_pos (by rw [mem_range] at hk; omega)]
    · intro x hx y hy h
      have hx := (mem_product.mp hx).1; have hy := (mem_product.mp hy).1
      rw [mem_range] at hx hy
      (try dsimp only at h)
      exact Prod.ext (by omega) (by omega)
  rw [e0, e]
  refine sum_le_sum_of_ne_zero fun k hk h0 => ?_
  obtain ⟨h1, h2⟩ := eE_ev h0
  have h3 := (mem_filter.mp hk).2
  exact mem_image.mpr ⟨(k % 2, k / 128), mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by omega⟩
theorem bN_eq (Z : ℕ) {v : ℕ} (hv : v < 32) : bN Z v = (∑ k ∈ range 4096 with k / 128 = v, eE Z k) + ∑ k ∈ range 4096 with k % 64 / 2 = v, eE Z k :=
  le_antisymm (bN_le Z hv) (Nat.add_le_add (row_ge Z hv) (col_ge Z hv))
end Lines.Forbid.V18

namespace Lines.Forbid.G
variable {Z z h n q : ℕ} {Cs : List ℕ} {LL : List (ℕ × ℕ)}
/-- the number of edges at `v` -/
theorem Lan.nbE (H : Lan Z z h Cs LL) {R : Row} {f : ℕ → Ed} (fk : ∀ k, (f k).k = k) (hR : R.tab = (tbl Z).map f) {v : ℕ} (hv : v < 32) : V18.bN Z v = Forbid.nb R v := by
  refine (V18.bN_eq Z hv).trans ?_
  unfold Forbid.nb tbl at *
  rw [hR, List.countP_map, List.countP_filter, countP_range, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  have e1 := eE_le Z k
  rcases Nat.eq_zero_or_pos (eE Z k) with e0 | e0
  · rw [e0, show Nat.beq 0 1 = false from rfl, Bool.and_false]; simp
  have e1 : eE Z k = 1 := by omega
  have m : k ∈ tbl Z := by unfold tbl; rw [List.mem_filter]; exact ⟨List.mem_range.mpr hk, Nat.beq_eq.mpr e1⟩
  have hf := H.half m
  have s : (((fun e : Ed => Nat.beq (Nat.div e.k 128) v || Nat.beq (Nat.div (Nat.mod e.k 64) 2) v) ∘ f) k && Nat.beq (eE Z k) 1) = (decide (k / 128 = v) || decide (k % 64 / 2 = v)) := by
    rw [e1, show Nat.beq 1 1 = true from rfl, Bool.and_true]
    show (Nat.beq ((f k).k / 128) v || Nat.beq ((f k).k % 64 / 2) v) = _
    rw [fk]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, decide_eq_true_eq, decide_eq_true_eq]
  rw [s, e1]
  by_cases a : k / 128 = v <;> by_cases b : k % 64 / 2 = v
  · exact absurd (a.trans b.symm) hf
  · rw [if_pos a, if_neg b, decide_eq_true a]; rfl
  · rw [if_neg a, if_pos b, decide_eq_true b, Bool.or_true]; rfl
  · rw [if_neg a, if_neg b, decide_eq_false a, decide_eq_false b]; rfl
end Lines.Forbid.G

namespace Lines.Forbid.G.Rr
open Lines.Forbid.V18
variable {n : ℕ}

/-! ### Products with the number of marked corners -/
theorem pq_eq {N q : ℕ → ℕ} (hN : ∀ v < n, N v < 8) (hq : ∀ v < n, q v < 2199023255552) : pq (one n) (Ls 128 n N) (Ls 128 n q) = Ls 128 n fun v => N v * q v := by
  have k1 (j : ℕ) (hj : j < 3) : kc (one n) (Ls 128 n N) j = Ls 128 n fun v => N v / 2 ^ j % 2 * 2199023255551 := by
    unfold kc
    rw [one_eq, Ls_sl (by omega) (fun v hv => (hN v hv).trans (by norm_num)) fun _ _ => Nat.one_lt_two_pow (by omega), Ls_mul]
    exact Ls_congr fun v _ => by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have k2 (j : ℕ) (hj : j < 3) : Nat.land (Ls 128 n q) (kc (one n) (Ls 128 n N) j) = Ls 128 n fun v => q v * (N v / 2 ^ j % 2) := by
    rw [k1 j hj, Ls_land (by norm_num) (fun v hv => (hq v hv).trans (by norm_num)) fun v _ => lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Nat.mod_lt _ two_pos))) (by norm_num)]
    refine Ls_congr fun v hv => ?_
    rcases Nat.mod_two_eq_zero_or_one (N v / 2 ^ j) with z | z
    · rw [z, Nat.zero_mul, Nat.and_zero, Nat.mul_zero]
    · rw [z, Nat.one_mul, Nat.mul_one, show 2199023255551 = 2 ^ 41 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hq v hv)]
  unfold pq
  rw [k2 0 (by norm_num), k2 1 (by norm_num), k2 2 (by norm_num), Ls_shl, Ls_shl, Ls_add, Ls_add]
  refine Ls_congr fun v hv => ?_
  have h := hN v hv
  generalize q v = r
  generalize N v = k at *
  interval_cases k <;> norm_num <;> ring

/-- the constant part for `k` corners, `N` of them marked -/
def aV2 (k N q : ℕ) : ℕ := 1237940039285380274899124224 + N * q * 10000000000 - (k + N) * c39
theorem aL_eq {k N q : ℕ → ℕ} (hk : ∀ v < n, k v < 16) (hN : ∀ v < n, N v < 8) (hq : ∀ v < n, q v < 2199023255552) :
    aL (one n) (Ls 128 n k) (Ls 128 n N) (Ls 128 n q) = Ls 128 n fun v => aV2 (k v) (N v) (q v) := by
  unfold aL
  rw [pq_eq hN hq, one_mul', Ls_mul, Ls_add, Ls_add, Ls_mul]
  refine Ls_sub fun v hv => ?_
  have a : (k v + N v) * c39 ≤ 22 * 5497558138880000000000 := Nat.mul_le_mul_right c39 (by have := hk v hv; have := hN v hv; omega)
  omega

/-- the value for the degree `d`: `k` corners, `N` of them marked, `q = 2^39 - rv` -/
def val2 (lo hi d p w k s N q : ℕ) : ℕ :=
  aV2 k N q + k * p + max ((s - w) * k * lo) ((s - w) * k * hi - (s - w) * (d * hi - 4117748322795520)) - min ((w - s) * k * hi) ((w - s) * (4117748322926592 - d * lo) + (w - s) * k * lo)
theorem val2_val {lo hi d p w k s N q : ℕ} (hk : k < 16) (hN : N < 8) (hw : w < 65536) (hi62 : hi ≤ 2 ^ 62) :
    val2 lo hi d p w k s N q + N * c39 = V18.val lo hi d p w k s + N * q * 10000000000 := by
  have a : k * c39 ≤ 15 * 5497558138880000000000 := Nat.mul_le_mul_right c39 (by omega)
  have b : N * c39 ≤ 7 * 5497558138880000000000 := Nat.mul_le_mul_right c39 (by omega)
  have e : (w - s) * k * hi ≤ 65536 * 15 * 2 ^ 62 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hi62
  have m := (min_le_left ((w - s) * k * hi) ((w - s) * (4117748322926592 - d * lo) + (w - s) * k * lo)).trans e
  unfold val2 V18.val aV2
  rw [Nat.add_mul]
  norm_num at m
  omega
variable {lo hi d w p : ℕ} {k s N q : ℕ → ℕ}
theorem vl2_eq (hk : ∀ v < n, k v < 16) (hs : ∀ v < n, s v < 65536) (hN : ∀ v < n, N v < 8) (hq : ∀ v < n, q v < 2199023255552) (hw : w < 65536) (hp : p ≤ 2 ^ 74) (hd : d < 256) (hl : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62) :
    vl (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (aL (one n) (Ls 128 n k) (Ls 128 n N) (Ls 128 n q)) lo hi d p w = Ls 128 n (fun v => val2 lo hi d p w (k v) (s v) (N v) (q v)) ∧
      ∀ v < n, val2 lo hi d p w (k v) (s v) (N v) (q v) < 2 ^ 127 := by
  have c : ∀ v < n, (k v + N v) * c39 ≤ 22 * 5497558138880000000000 := fun v hv => Nat.mul_le_mul_right c39 (by have := hk v hv; have := hN v hv; omega)
  have nq : ∀ v < n, N v * q v * 10000000000 ≤ 8 * 2199023255552 * 10000000000 := fun v hv => Nat.mul_le_mul_right _ (Nat.mul_le_mul (hN v hv).le (hq v hv).le)
  have q1 : ∀ v < n, s v - w < 65536 := fun v hv => by have := hs v hv; omega
  have q2 : ∀ v < n, w - s v < 65536 := fun v hv => by omega
  have x1 : d * hi - 4117748322795520 ≤ 2 ^ 70 := (Nat.sub_le _ _).trans ((Nat.mul_le_mul hd.le hi62).trans (by norm_num))
  have x2 : 4117748322926592 - d * lo ≤ 2 ^ 70 := (Nat.sub_le _ _).trans (by norm_num)
  have y1 : ∀ v < n, (w - s v) * k v * hi ≤ 65536 * 15 * 2 ^ 62 := fun v hv => Nat.mul_le_mul (Nat.mul_le_mul (q2 v hv).le (by have := hk v hv; omega)) hi62
  constructor
  · unfold vl
    rw [rP_eq hs hw, rN_eq hs hw, show Nat.sub (Nat.mul d hi) 4117748322795520 = d * hi - 4117748322795520 from rfl, show Nat.sub 4117748322926592 (Nat.mul d lo) = 4117748322926592 - d * lo from rfl,
      xP_eq hk q1 hl hi62 x1, xN_eq hk q2 hl hi62 x2, aL_eq hk hN hq, Ls_mul, Ls_add, Ls_add]
    refine Ls_sub fun v hv => ?_
    have a := (min_le_left ((w - s v) * k v * hi) ((w - s v) * (4117748322926592 - d * lo) + (w - s v) * k v * lo)).trans (y1 v hv)
    have c := c v hv
    unfold aV2
    norm_num at a ⊢
    omega
  · intro v hv
    have a : (s v - w) * k v * lo ≤ 65536 * 16 * 2 ^ 60 := Nat.mul_le_mul (Nat.mul_le_mul (q1 v hv).le (hk v hv).le) hl
    have b : (s v - w) * k v * hi ≤ 65536 * 16 * 2 ^ 62 := Nat.mul_le_mul (Nat.mul_le_mul (q1 v hv).le (hk v hv).le) hi62
    have e : k v * p ≤ 16 * 2 ^ 74 := Nat.mul_le_mul (hk v hv).le hp
    have m : max ((s v - w) * k v * lo) ((s v - w) * k v * hi - (s v - w) * (d * hi - 4117748322795520)) ≤ 65536 * 16 * 2 ^ 62 := max_le (a.trans (by norm_num)) ((Nat.sub_le _ _).trans b)
    have nq := nq v hv
    unfold val2 aV2
    refine lt_of_le_of_lt (Nat.sub_le _ _) ?_
    norm_num at m e nq ⊢
    omega

/-! ### One degree -/
/-- the lane of `va` -/
def alw (l u q : ℕ → ℕ) (d f v : ℕ) : ℕ := (if l v ≤ d then 1 else 0) &&& ((if d ≤ u v then 1 else 0) &&& (q v ||| f))
theorem alw_le (l u q : ℕ → ℕ) (d f v : ℕ) : alw l u q d f v ≤ 1 := Nat.and_le_left.trans (by split_ifs <;> norm_num)
theorem alw_one {l u q : ℕ → ℕ} {d m x v : ℕ} (hq : q v ≤ 1) (h1 : l v ≤ d) (h2 : d ≤ u v) (h3 : q v = 1 ∨ 1 ≤ m - x) : alw l u q d (1 - (1 - (m - x))) v = 1 := by
  unfold alw
  rw [if_pos h1, if_pos h2]
  have f1 : 1 - (1 - (m - x)) ≤ 1 := Nat.sub_le _ _
  have o : q v = 1 ∨ 1 - (1 - (m - x)) = 1 := h3.imp id fun h => by omega
  generalize q v = a at *
  generalize 1 - (1 - (m - x)) = c at *
  interval_cases a <;> interval_cases c <;> first | rfl | (exfalso; omega)

variable {l u qk T : ℕ → ℕ}
theorem dgR_ok {x : ℕ → ℕ} {cw Nd j m : ℕ} (hk : ∀ v < n, k v < 16) (hs : ∀ v < n, s v < 65536) (hT : ∀ v < n, T v < 8) (hq : ∀ v < n, q v < 2199023255552) (hd : d < 16) (hlo : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62)
    (hl : ∀ v < n, l v < 2 ^ 127) (hu : ∀ v < n, u v < 2 ^ 127) (hqk : ∀ v < n, qk v ≤ 1) (hx : ∀ v < n, x v ≤ 2 ^ 126) :
    ∃ y : ℕ → ℕ, dgR (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (Ls 128 n q) (Ls 128 n l) (Ls 128 n u) (Ls 128 n qk) lo hi cw Nd (Ls 128 n T) j d m (Ls 128 n x) = Ls 128 n y ∧
      ∀ v < n, y v ≤ x v ∧ (l v ≤ d → d ≤ u v → qk v = 1 ∨ 1 ≤ m - dig 8 255 Nd d → y v ≤ val2 lo hi d (pV cw j) (wV cw j) (k v + min (T v) (d - k v)) (s v) (min (T v) (d - k v)) (q v)) := by
  have hw : wV cw j < 65536 := by unfold wV; rw [mask16]; exact Nat.mod_lt _ (by norm_num)
  have hp : pV cw j ≤ 2 ^ 74 := (show pV cw j ≤ 1099511627775 * 10000000000 from Nat.mul_le_mul_right _ Nat.and_le_right).trans (by norm_num)
  have hK : ∀ v < n, k v + min (T v) (d - k v) < 16 := fun v hv => by have := hk v hv; omega
  have hN : ∀ v < n, min (T v) (d - k v) < 8 := fun v hv => by have := hT v hv; omega
  obtain ⟨e, b⟩ := vl2_eq (d := d) (p := pV cw j) hK hs hN hq hw hp (hd.trans (by norm_num)) hlo hi62
  have hf : 1 - (1 - (m - dig 8 255 Nd d)) ≤ 1 := Nat.sub_le _ _
  have e1 : V18.mnL (one n) (hh n) (Ls 128 n T) (pos (one n) (Nat.sub (Nat.add (Nat.mul (one n) d) (hh n)) (Ls 128 n k))) = Ls 128 n fun v => min (T v) (d - k v) := by
    rw [one_mul', psub (fun _ _ => hd.trans (by norm_num)) fun v hv => (hk v hv).le.trans (by norm_num)]
    exact mnL_eq (fun v hv => (hT v hv).trans (by norm_num)) fun v _ => (Nat.sub_le _ _).trans (hd.le.trans (by norm_num))
  refine ⟨fun v => if alw l u qk d (1 - (1 - (m - dig 8 255 Nd d))) v = 1 then min (x v) (val2 lo hi d (pV cw j) (wV cw j) (k v + min (T v) (d - k v)) (s v) (min (T v) (d - k v)) (q v)) else x v, ?_, fun v hv => ⟨?_, fun h1 h2 h3 => ?_⟩⟩
  · unfold dgR dg2 dg3
    rw [force_eq, force_eq, force_eq, e1, Ls_add, e, show Nat.sub 1 (Nat.sub 1 (Nat.sub m (dig 8 255 Nd d))) = 1 - (1 - (m - dig 8 255 Nd d)) from rfl, va_eq hl hu hqk hf (hd.trans (by norm_num))]
    exact mna_eq (fun v hv => lt_of_le_of_lt (hx v hv) (by norm_num)) (fun v hv => (b v hv).le) fun v _ => alw_le _ _ _ _ _ _
  · exact ite_min _ _
  · dsimp only
    rw [if_pos (alw_one (hqk v hv) h1 h2 h3)]
    exact min_le_right _ _

/-- which degrees are possible: bit 0 for `k + 1`, bit 1 for the others -/
theorem msR_ok {x : ℕ → ℕ} {Nd j m : ℕ} (hk : ∀ v < n, k v < 16) (hd : d < 16) (hl : ∀ v < n, l v < 2 ^ 127) (hu : ∀ v < n, u v < 2 ^ 127) (hqk : ∀ v < n, qk v ≤ 1) (hx : ∀ v < n, x v < 4) :
    ∃ y : ℕ → ℕ, msR (one n) (hh n) (Ls 128 n k) (Ls 128 n l) (Ls 128 n u) (Ls 128 n qk) Nd j d m (Ls 128 n x) = Ls 128 n y ∧
      ∀ v < n, y v < 4 ∧ (x v % 2 = 1 → y v % 2 = 1) ∧ (x v / 2 % 2 = 1 → y v / 2 % 2 = 1) ∧
        (l v ≤ d → d ≤ u v → qk v = 1 ∨ 1 ≤ m - dig 8 255 Nd d → (d = k v + 1 → y v % 2 = 1) ∧ (d ≠ k v + 1 → y v / 2 % 2 = 1)) := by
  have hf : 1 - (1 - (m - dig 8 255 Nd d)) ≤ 1 := Nat.sub_le _ _
  have o (p : Prop) [Decidable p] : (if p then 1 else 0 : ℕ) < 2 ^ 128 := by split_ifs <;> norm_num
  have e1 : Nat.land (ge (one n) (hh n) (Nat.add (Ls 128 n k) (one n)) (Nat.mul (one n) d)) (ge (one n) (hh n) (Nat.mul (one n) d) (Nat.add (Ls 128 n k) (one n))) = Ls 128 n fun v => if d = k v + 1 then 1 else 0 := by
    have a : Nat.add (Ls 128 n k) (one n) = Ls 128 n fun v => k v + 1 := by rw [one_eq, Ls_add]
    rw [a, one_mul', ge_eq (fun v hv => by have := hk v hv; norm_num; omega) fun _ _ => hd.le.trans (by norm_num), ge_eq (fun _ _ => hd.trans (by norm_num)) fun v hv => by have := hk v hv; norm_num; omega,
      Ls_land (by norm_num) (fun _ _ => o _) fun _ _ => o _]
    refine Ls_congr fun v _ => ?_
    by_cases c : d = k v + 1
    · rw [if_pos (by omega), if_pos (by omega), if_pos c]; rfl
    · rw [if_neg c]
      by_cases c' : d ≤ k v + 1
      · rw [if_pos c', if_neg (by omega)]; rfl
      · rw [if_neg c']; exact Nat.zero_and _
  set α := alw l u qk d (1 - (1 - (m - dig 8 255 Nd d))) with hα
  have ha (v : ℕ) : α v ≤ 1 := alw_le _ _ _ _ _ _
  have hz (v : ℕ) : (α v &&& if d = k v + 1 then 1 else 0) ≤ α v := Nat.and_le_left
  have small (v : ℕ) : (α v &&& if d = k v + 1 then 1 else 0) + (α v - (α v &&& if d = k v + 1 then 1 else 0)) * 2 < 4 := by
    have := ha v; have := hz v; omega
  refine ⟨fun v => x v ||| ((α v &&& if d = k v + 1 then 1 else 0) + (α v - (α v &&& if d = k v + 1 then 1 else 0)) * 2), ?_, fun v hv => ?_⟩
  · unfold msR ms1
    rw [e1, show Nat.sub 1 (Nat.sub 1 (Nat.sub m (dig 8 255 Nd d))) = 1 - (1 - (m - dig 8 255 Nd d)) from rfl, va_eq hl hu hqk hf (hd.trans (by norm_num))]
    change Nat.lor _ (Nat.add (Nat.land (Ls 128 n α) _) (Nat.mul 2 (Nat.sub (Ls 128 n α) (Nat.land (Ls 128 n α) _)))) = _
    rw [Ls_land (by norm_num) (fun v _ => lt_of_le_of_lt (ha v) (by norm_num)) fun _ _ => o _, Ls_sub fun v _ => hz v, show ∀ X, Nat.mul 2 X = Nat.mul X 2 from fun X => Nat.mul_comm 2 X, Ls_mul, Ls_add,
      Ls_lor (by norm_num) (fun v hv => (hx v hv).trans (by norm_num)) fun v _ => (small v).trans (by norm_num)]
  · have h4 := hx v hv
    have a1 : l v ≤ d → d ≤ u v → qk v = 1 ∨ 1 ≤ m - dig 8 255 Nd d → α v = 1 := fun h1 h2 h3 => alw_one (hqk v hv) h1 h2 h3
    have a0 := ha v
    dsimp only
    clear_value α
    generalize α v = a at *
    generalize x v = x at *
    by_cases c : d = k v + 1
    · simp only [if_pos c]
      refine ⟨?_, ?_, ?_, fun h1 h2 h3 => ⟨fun _ => ?_, fun h => absurd c h⟩⟩
      · interval_cases a <;> interval_cases x <;> decide
      · interval_cases a <;> interval_cases x <;> decide
      · interval_cases a <;> interval_cases x <;> decide
      · rw [a1 h1 h2 h3]; interval_cases x <;> decide
    · simp only [if_neg c]
      refine ⟨?_, ?_, ?_, fun h1 h2 h3 => ⟨fun h => absurd h c, fun _ => ?_⟩⟩
      · interval_cases a <;> interval_cases x <;> decide
      · interval_cases a <;> interval_cases x <;> decide
      · interval_cases a <;> interval_cases x <;> decide
      · rw [a1 h1 h2 h3]; interval_cases x <;> decide

/-! ### All degrees -/
theorem foldR_ok {x : ℕ → ℕ} {cw Nd : ℕ} (hk : ∀ v < n, k v < 16) (hs : ∀ v < n, s v < 65536) (hT : ∀ v < n, T v < 8) (hq : ∀ v < n, q v < 2199023255552) (hlo : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62)
    (hl : ∀ v < n, l v < 2 ^ 127) (hu : ∀ v < n, u v < 2 ^ 127) (hqk : ∀ v < n, qk v ≤ 1) (hx : ∀ v < n, x v ≤ 2 ^ 126) : ∀ {ts : List (ℕ × ℕ × ℕ)}, (∀ t ∈ ts, t.2.1 < 16) →
    ∃ y : ℕ → ℕ, ts.foldr (fun t r => dgR (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (Ls 128 n q) (Ls 128 n l) (Ls 128 n u) (Ls 128 n qk) lo hi cw Nd (Ls 128 n T) t.1 t.2.1 t.2.2 r) (Ls 128 n x) = Ls 128 n y ∧
      ∀ v < n, y v ≤ x v ∧ ∀ t ∈ ts, l v ≤ t.2.1 → t.2.1 ≤ u v → qk v = 1 ∨ 1 ≤ t.2.2 - dig 8 255 Nd t.2.1 →
        y v ≤ val2 lo hi t.2.1 (pV cw t.1) (wV cw t.1) (k v + min (T v) (t.2.1 - k v)) (s v) (min (T v) (t.2.1 - k v)) (q v)
  | [], _ => ⟨x, rfl, fun _ _ => ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  | t :: ts, h => by
    obtain ⟨y, e, hy⟩ := foldR_ok (cw := cw) (Nd := Nd) hk hs hT hq hlo hi62 hl hu hqk hx (ts := ts) fun a ha => h a (List.mem_cons_of_mem _ ha)
    obtain ⟨y', e', hy'⟩ := dgR_ok (cw := cw) (Nd := Nd) (j := t.1) (m := t.2.2) (x := y) hk hs hT hq (h t List.mem_cons_self) hlo hi62 hl hu hqk fun v hv => (hy v hv).1.trans (hx v hv)
    refine ⟨y', by rw [List.foldr_cons, e]; exact e', fun v hv => ⟨(hy' v hv).1.trans (hy v hv).1, fun a ha h1 h2 h3 => ?_⟩⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (hy' v hv).2 h1 h2 h3
    · exact (hy' v hv).1.trans ((hy v hv).2 a ha h1 h2 h3)
theorem foldM_ok {Nd : ℕ} (hk : ∀ v < n, k v < 16) (hl : ∀ v < n, l v < 2 ^ 127) (hu : ∀ v < n, u v < 2 ^ 127) (hqk : ∀ v < n, qk v ≤ 1) : ∀ {ts : List (ℕ × ℕ × ℕ)}, (∀ t ∈ ts, t.2.1 < 16) →
    ∃ y : ℕ → ℕ, ts.foldr (fun t r => msR (one n) (hh n) (Ls 128 n k) (Ls 128 n l) (Ls 128 n u) (Ls 128 n qk) Nd t.1 t.2.1 t.2.2 r) 0 = Ls 128 n y ∧
      ∀ v < n, y v < 4 ∧ ∀ t ∈ ts, l v ≤ t.2.1 → t.2.1 ≤ u v → qk v = 1 ∨ 1 ≤ t.2.2 - dig 8 255 Nd t.2.1 → (t.2.1 = k v + 1 → y v % 2 = 1) ∧ (t.2.1 ≠ k v + 1 → y v / 2 % 2 = 1)
  | [], _ => ⟨fun _ => 0, by unfold Ls; simp, fun _ _ => ⟨by norm_num, fun _ h => absurd h List.not_mem_nil⟩⟩
  | t :: ts, h => by
    obtain ⟨y, e, hy⟩ := foldM_ok (Nd := Nd) hk hl hu hqk (ts := ts) fun a ha => h a (List.mem_cons_of_mem _ ha)
    obtain ⟨y', e', hy'⟩ := msR_ok (Nd := Nd) (j := t.1) (m := t.2.2) (x := y) hk (h t List.mem_cons_self) hl hu hqk fun v hv => (hy v hv).1
    refine ⟨y', by rw [List.foldr_cons, e]; exact e', fun v hv => ⟨(hy' v hv).1, fun a ha h1 h2 h3 => ?_⟩⟩
    obtain ⟨-, m1, m2, m3⟩ := hy' v hv
    rcases List.mem_cons.mp ha with rfl | ha
    · exact m3 h1 h2 h3
    · exact ((hy v hv).2 a ha h1 h2 h3).imp (fun f g => m1 (f g)) fun f g => m2 (f g)
end Lines.Forbid.G.Rr
end
#print axioms Lines.Forbid.G.Rr.foldR_ok
#print axioms Lines.Forbid.G.Rr.foldM_ok
#print axioms Lines.Forbid.G.Lan.nbE
