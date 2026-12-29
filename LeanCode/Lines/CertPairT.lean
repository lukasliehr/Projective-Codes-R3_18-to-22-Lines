import Lines.CertPairS
import Tammes.CertSign

/-! # The sum of a paired certificate

`total_spec`: an accepted sum means `sum m / 2^16 < 2 π sum w + sum a e x e` for all numbers `x e` in the intervals of the box that satisfy the path rows. -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Tammes.CertK.Row
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (nth)

/-! ### Positive and negative transfers -/
theorem and1_bit (W i : ℕ) : (W >>> 19 >>> (20 * i)) &&& 1 = if sg W (20 * i) = true then 0 else 1 := by
  have e : (W >>> 19 >>> (20 * i)) &&& 1 = ((W >>> (20 * i)).testBit 19).toNat := by
    rw [← Nat.shiftRight_add, add_comm, Nat.shiftRight_add, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow _ 19]
    rcases Nat.mod_two_eq_zero_or_one (W >>> (20 * i) / 2 ^ 19) with h | h <;> rw [h] <;> rfl
  rw [e]
  have s := sg_iff W (20 * i)
  cases c : (W >>> (20 * i)).testBit 19 with
  | true => rw [if_neg (by rw [s.mpr c]; decide)]; rfl
  | false =>
    rw [if_pos (by cases d : sg W (20 * i) with
      | true => rfl
      | false => rw [s.mp d] at c; exact absurd c (by decide))]
    rfl
def bp (W i : ℕ) : ℕ := if sg W i = true then 0 else vb W i
def bm (W i : ℕ) : ℕ := if sg W i = true then vb W i else 0
theorem bp_bm (W i : ℕ) : (bp W i : ℤ) - bm W i = zb W i := by unfold bp bm zb; split_ifs <;> simp
theorem posB_eq (W m : ℕ) : posB W (lan 20 m fun _ => 1) = lan 20 m fun i => bp W (20 * i) := by
  show W &&& (16383 * ((W >>> 19) &&& lan 20 m fun _ => 1)) = _
  rw [lan_and _ fun _ _ => by norm_num, lan_congr (fun i _ => and1_bit W i), lan_mul, lan_and _ fun i _ => by split_ifs <;> norm_num]
  refine lan_congr fun i _ => ?_
  unfold bp; split_ifs
  · exact Nat.and_zero _
  · rfl
theorem negB_eq (W m : ℕ) : negB W (lan 20 m fun _ => 1) = lan 20 m fun i => bm W (20 * i) := by
  show (W &&& (16383 * lan 20 m fun _ => 1)) - posB W (lan 20 m fun _ => 1) = _
  rw [posB_eq, lan_mul, lan_and _ fun _ _ => by norm_num, lan_sub fun i _ => ?_]
  · refine lan_congr fun i _ => ?_
    show vb W (20 * i) - bp W (20 * i) = bm W (20 * i)
    unfold bp bm; split_ifs <;> simp
  · show bp W (20 * i) ≤ vb W (20 * i)
    unfold bp; split_ifs <;> simp
theorem bp_lt (W i : ℕ) : bp W i < 16384 := by unfold bp; have := vb_lt W i; split_ifs <;> omega
theorem bm_lt (W i : ℕ) : bm W i < 16384 := by unfold bm; have := vb_lt W i; split_ifs <;> omega
theorem two_eq {E : ℕ} {f : ℕ → ℕ} (h : ∀ i < E, f i < 2 ^ 20) : two (20 * E) (lan 20 (E + E) f) = lan 20 E fun e => f e + f (E + e) := by
  show lan 20 (E + E) f % 2 ^ (20 * E) + lan 20 (E + E) f >>> (20 * E) = _
  have a := lan_lt h
  rw [lan_app, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt a, zero_add, lan_add]

/-! ### Path rows -/
/-- `K` has the lanes `c e ≤ m`, and `sum c e x e ≥ β / 1024`; `k = (K, β, m)` -/
def PathOK (E : ℕ) (x : ℕ → ℝ) (k : ℕ × ℕ × ℕ) : Prop :=
  ∃ c : ℕ → ℕ, (∀ e, c e ≤ k.2.2) ∧ k.1 = lan 20 E c ∧ (k.2.1 : ℝ) ≤ 1024 * ∑ e ∈ Finset.range E, (c e : ℝ) * x e
theorem lan_zero (b n : ℕ) : lan b n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => show 0 + 2 ^ b * lan b n (fun _ => 0) = 0; rw [ih]; simp
theorem pth_spec {E : ℕ} {x : ℕ → ℝ} {f : ℕ → ℕ → ℕ → Bool} : ∀ (Q : List ℕ) (PT : List (ℕ × ℕ × ℕ)) (s V p : ℕ), (∀ k ∈ PT, PathOK E x k) → pth f Q PT s V p = true →
    ∃ (c : ℕ → ℕ) (s' b : ℕ), f s' (V + lan 20 E c) (p + b) = true ∧ (∀ e, s + c e ≤ s') ∧ (b : ℝ) ≤ 1024 * ∑ e ∈ Finset.range E, (c e : ℝ) * x e
  | [], PT, s, V, p, _, h => ⟨fun _ => 0, s, 0, by rw [lan_zero]; exact h, fun _ => le_rfl, by simp⟩
  | μ :: Q, [], s, V, p, _, h => by have h : false = true := h; exact absurd h (by decide)
  | μ :: Q, k :: PT, s, V, p, hk, h => by
    have h : pth f Q PT (s + μ * k.2.2) (V + μ * k.1) (p + μ * k.2.1) = true := h
    obtain ⟨c, s', b, h1, h2, h3⟩ := pth_spec Q PT _ _ _ (fun k hk' => hk k (List.mem_cons_of_mem _ hk')) h
    obtain ⟨d, d1, d2, d3⟩ := hk k (List.mem_cons_self ..)
    refine ⟨fun e => μ * d e + c e, s', μ * k.2.1 + b, ?_, fun e => ?_, ?_⟩
    · rw [← lan_add, ← lan_mul, ← d2, ← add_assoc, ← add_assoc]; exact h1
    · have := h2 e; have := Nat.mul_le_mul_left μ (d1 e); show s + (μ * d e + c e) ≤ s'; omega
    · push_cast
      simp only [add_mul, Finset.sum_add_distrib, mul_add, mul_assoc, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left d3 (Nat.cast_nonneg (α := ℝ) μ)
      linarith

/-! ### The ends of the intervals -/
/-- a lane -/
def lg (U e : ℕ) : ℕ := (U >>> (20 * e)) &&& 1048575
theorem ends_spec {U V Z s0 E : ℕ} {f : ℕ → ℕ → ℕ → Bool} : ∀ (A : List ℕ) (k m p q : ℕ), ends U V (salt Z s0) E f A k m p q = true →
    ∃ m', f m' (p + (A.map fun e => (lg U e - lg V e) * (fld Z e % 4096)).sum) (q + (A.map fun e => (lg V e - lg U e) * (fld Z e / 4096)).sum) = true ∧
      (∀ j, m'.testBit j = true → m.testBit j = true ∨ ∃ e ∈ A, 20 * e ≤ j ∧ j < 20 * e + 20) ∧ A.Nodup ∧ ∀ e ∈ A, k ≤ e ∧ e < E
  | [], k, m, p, q, h => ⟨m, h, fun _ hj => .inl hj, List.nodup_nil, fun e he => absurd he (by simp)⟩
  | e :: A, k, m, p, q, h => by
    have h : and2 (and2 (Nat.ble k e) (Nat.blt e E)) (force (fs (salt Z s0) (64 + 24 * e)) fun x => force (lg U e) fun u => force (lg V e) fun v =>
      ends U V (salt Z s0) E f A (e + 1) (m ||| (1048575 <<< (20 * e))) (p + (u - v) * (x % 4096)) (q + (v - u) * (x / 4096))) = true := h
    simp only [fast_force, and2_iff] at h
    obtain ⟨⟨h1, h2⟩, h⟩ := h
    rw [fs_salt] at h
    have h1 : k ≤ e := Nat.le_of_ble_eq_true h1
    have h2 : e < E := by simpa using h2
    obtain ⟨m', a, b, c, d⟩ := ends_spec A _ _ _ _ h
    refine ⟨m', ?_, fun j hj => ?_, List.nodup_cons.mpr ⟨fun he => by have := (d e he).1; omega, c⟩, fun e' he' => ?_⟩
    · rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← add_assoc, ← add_assoc]; exact a
    · rcases b j hj with b | ⟨e', he', b⟩
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true] at b
        rcases b with b | ⟨b1, b2⟩
        · exact .inl b
        · refine .inr ⟨e, List.mem_cons_self .., by simpa using b1, ?_⟩
          by_contra c
          rw [show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num, Nat.testBit_two_pow_sub_one, decide_eq_true_iff] at b2
          omega
      · exact .inr ⟨e', List.mem_cons_of_mem _ he', b⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨h1, h2⟩
      · exact ⟨by have := (d e' he').1; omega, (d e' he').2⟩
theorem lg_lan {E e : ℕ} {f : ℕ → ℕ} (h : ∀ i < E, f i < 2 ^ 20) (he : e < E) : lg (lan 20 E f) e = f e := by
  unfold lg; rw [and_mod20, show (1048576 : ℕ) = 2 ^ 20 by norm_num]; exact lan_get h he

/-! ### The last test -/
theorem tot_spec {n s a N p q : ℕ} {w : ℤ} (hw : (a : ℤ) = w + 16384 * N) (h : tot n s a (Nat.mul N 16384) p q = true) :
    ((s : ℝ) - 17179869184 * n) / 2 ^ 16 < 2 * Real.pi * w + ((p : ℝ) - q) / 1024 := by
  have h : s * 10000000000 + (4117748322926592 * (N * 16384 - a) + 640000000000 * q) < n * 171798691840000000000 + (4117748322795520 * (a - N * 16384) + 640000000000 * p) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h)
  have lo := Real.pi_gt_d20
  have hi := Real.pi_lt_d20
  have key : (s : ℝ) * 10000000000 + 640000000000 * q < n * 171798691840000000000 + 640000000000 * p + 2 * Real.pi * w * 655360000000000 := by
    rcases le_total 0 w with c | c
    · obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le c
      rw [show N * 16384 - a = 0 by omega, show a - N * 16384 = v by omega] at h
      have h : (s : ℝ) * 10000000000 + (4117748322926592 * 0 + 640000000000 * q) < n * 171798691840000000000 + (4117748322795520 * v + 640000000000 * p) := by exact_mod_cast h
      have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
      push_cast
      nlinarith
    · obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr c)
      obtain rfl : w = -(v : ℤ) := by omega
      rw [show N * 16384 - a = v by omega, show a - N * 16384 = 0 by omega] at h
      have h : (s : ℝ) * 10000000000 + (4117748322926592 * v + 640000000000 * q) < n * 171798691840000000000 + (4117748322795520 * 0 + 640000000000 * p) := by exact_mod_cast h
      have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
      push_cast
      nlinarith
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith

variable {n F : ℕ} {EL : List (ℕ × ℕ)} {C : Rq}
/-- `+ 2^34`, over the faces -/
theorem sum_faces {f : ℕ} (hf : f ≤ 64) (M : ℕ) : (M &&& lanes 48 34359738367 f) % 281474976710655 = ∑ k ∈ Finset.range f, mf M (48 * k) := by
  rw [lanes_eq, lan_and _ fun _ _ => by norm_num, show (281474976710655 : ℕ) = 2 ^ 48 - 1 by norm_num]
  refine lan_sum (lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ 34359738368 fun k _ => (mf_lt M (48 * k)).le) ?_)
  rw [Finset.card_range, smul_eq_mul]
  have : f * 34359738368 ≤ 64 * 34359738368 := Nat.mul_le_mul_right _ hf
  omega

/-- the multiplier of the coordinate `x` of the edge `e` -/
def az (C : Rw) (E e : ℕ) : ℤ := zb C.b (20 * e) + zb C.b (20 * (E + e))

theorem total_spec (h32 : n ≤ 32) {PT : List (ℕ × ℕ × ℕ)} {Z s0 : ℕ} (h : total PT C (mkMq n F EL) (salt Z s0) = true) {x : ℕ → ℝ} (hp : ∀ k ∈ PT, PathOK EL.length x k)
    (hx : ∀ e < EL.length, ((fld Z e % 4096 : ℕ) : ℝ) ≤ 1024 * x e ∧ 1024 * x e ≤ ((fld Z e / 4096 : ℕ) : ℝ)) :
    (((∑ k ∈ Finset.range (2 * n - 2), mf C.R.M (48 * k) : ℕ) : ℝ) - 17179869184 * ((2 * n - 2 : ℕ) : ℝ)) / 2 ^ 16 <
      2 * Real.pi * ((∑ k ∈ Finset.range n, wv C.R k : ℤ) : ℝ) + ∑ e ∈ Finset.range EL.length, (az C.R EL.length e : ℝ) * x e := by
  classical
  set E := EL.length with hE
  unfold total at h
  rw [fast_force, fast_force] at h
  obtain ⟨c, s', β, h, hc, hβ⟩ := pth_spec C.Q PT _ _ _ hp h
  obtain ⟨hs, h⟩ := and2_iff.mp h
  rw [fast_force, fast_force] at h
  have hs : s' < 524288 := by simpa using hs
  have eU : two (mkMq n F EL).S (posB C.R.b (Nat.mul (mkMq n F EL).J (mkMq n F EL).D)) = lan 20 E fun e => bp C.R.b (20 * e) + bp C.R.b (20 * (E + e)) := by
    show two (20 * E) (posB C.R.b (lanes 20 1 E * (1 + 2 ^ (20 * E)))) = _
    rw [JD, posB_eq, two_eq fun i _ => (bp_lt _ _).trans (by norm_num)]
  have eV : two (mkMq n F EL).S (negB C.R.b (Nat.mul (mkMq n F EL).J (mkMq n F EL).D)) = lan 20 E fun e => bm C.R.b (20 * e) + bm C.R.b (20 * (E + e)) := by
    show two (20 * E) (negB C.R.b (lanes 20 1 E * (1 + 2 ^ (20 * E)))) = _
    rw [JD, negB_eq, two_eq fun i _ => (bm_lt _ _).trans (by norm_num)]
  rw [eU, eV, lan_add] at h
  obtain ⟨m', h, hm, nd, hA⟩ := ends_spec C.A _ _ _ _ h
  obtain ⟨h1, h⟩ := and2_iff.mp h
  set u : ℕ → ℕ := fun e => bp C.R.b (20 * e) + bp C.R.b (20 * (E + e)) with hu
  set v : ℕ → ℕ := fun e => bm C.R.b (20 * e) + bm C.R.b (20 * (E + e)) + c e with hv
  have u20 : ∀ i < E, u i < 2 ^ 20 := fun i _ => by have := bp_lt C.R.b (20 * i); have := bp_lt C.R.b (20 * (E + i)); simp only [hu]; omega
  have v20 : ∀ i < E, v i < 2 ^ 20 := fun i _ => by have := bm_lt C.R.b (20 * i); have := bm_lt C.R.b (20 * (E + i)); have := hc i; simp only [hv]; omega
  have h1 : (lan 20 E u ^^^ lan 20 E v) ||| m' = m' := Nat.eq_of_beq_eq_true h1
  -- outside the list the lanes are equal
  have eq : ∀ e < E, e ∉ C.A → u e = v e := fun e he hn => by
    refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases hj : j < 20
    · rw [← lan_bit u20 he hj, ← lan_bit v20 he hj]
      by_contra ne
      have b := congrArg (fun a => a.testBit (20 * e + j)) h1
      simp only [Nat.testBit_or, Nat.testBit_xor] at b
      have : m'.testBit (20 * e + j) = true := by
        rw [← b]
        cases a1 : (lan 20 E u).testBit (20 * e + j) <;> cases a2 : (lan 20 E v).testBit (20 * e + j) <;> simp_all
      rcases hm _ this with q | ⟨e', he', q1, q2⟩
      · simp at q
      · exact hn (by rwa [show e = e' by omega])
    · rw [Nat.testBit_lt_two_pow ((u20 e he).trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj))), Nat.testBit_lt_two_pow ((v20 e he).trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)))]
  have h : tot (2 * n - 2) ((C.R.M &&& lanes 48 34359738367 (2 * n - 2)) % 281474976710655) ((C.R.w &&& lanes 20 32767 n) % 1048575) (Nat.mul n 16384) _ _ = true := h
  rw [sum_faces (by omega), sum_wts h32] at h
  have t := tot_spec (w := ∑ k ∈ Finset.range n, wv C.R k) (by unfold wv; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]; push_cast; ring) h
  refine lt_of_lt_of_le t (add_le_add_right ?_ _)
  -- the terms of the edges
  have a1 : ∑ e ∈ Finset.range E, (az C.R E e : ℝ) * x e = (∑ e ∈ Finset.range E, ((u e : ℝ) - v e) * x e) + ∑ e ∈ Finset.range E, (c e : ℝ) * x e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold az; rw [← bp_bm, ← bp_bm]; simp only [hu, hv]; push_cast; ring
  have a2 : ∑ e ∈ Finset.range E, ((u e : ℝ) - v e) * x e = ∑ e ∈ C.A.toFinset, ((u e : ℝ) - v e) * x e := by
    symm
    refine Finset.sum_subset (fun e he => Finset.mem_range.mpr (hA e (List.mem_toFinset.mp he)).2) fun e he hn => ?_
    rw [eq e (Finset.mem_range.mp he) fun hh => hn (List.mem_toFinset.mpr hh), sub_self, zero_mul]
  have a3 : ∑ e ∈ C.A.toFinset, ((u e : ℝ) - v e) * x e = (C.A.map fun e => ((u e : ℝ) - v e) * x e).sum := List.sum_toFinset _ nd
  have a4 : ∀ A : List ℕ, (∀ e ∈ A, e < E) → (((A.map fun e => (lg (lan 20 E u) e - lg (lan 20 E v) e) * (fld Z e % 4096)).sum : ℕ) : ℝ) -
      ((A.map fun e => (lg (lan 20 E v) e - lg (lan 20 E u) e) * (fld Z e / 4096)).sum : ℕ) ≤ 1024 * (A.map fun e => ((u e : ℝ) - v e) * x e).sum := by
    intro A
    induction A with
    | nil => intro _; simp
    | cons e A ih =>
      intro hh
      have he := hh e (List.mem_cons_self ..)
      have := ih fun e he => hh e (List.mem_cons_of_mem _ he)
      obtain ⟨x1, x2⟩ := hx e he
      simp only [List.map_cons, List.sum_cons]
      rw [lg_lan u20 he, lg_lan v20 he]
      have key : (((u e - v e) * (fld Z e % 4096) : ℕ) : ℝ) - (((v e - u e) * (fld Z e / 4096) : ℕ) : ℝ) ≤ 1024 * (((u e : ℝ) - v e) * x e) := by
        rcases le_total (v e) (u e) with l | l
        · rw [show v e - u e = 0 by omega, Nat.cast_mul, Nat.cast_sub l]
          have : (0 : ℝ) ≤ (u e : ℝ) - v e := sub_nonneg.mpr (by exact_mod_cast l)
          push_cast at x1 ⊢; nlinarith
        · rw [show u e - v e = 0 by omega, Nat.cast_mul (v e - u e), Nat.cast_sub l]
          have : (0 : ℝ) ≤ (v e : ℝ) - u e := sub_nonneg.mpr (by exact_mod_cast l)
          push_cast at x2 ⊢; nlinarith
      push_cast at this key ⊢
      linarith
  have a5 := a4 C.A fun e he => (hA e he).2
  rw [a1, a2, a3]
  rw [div_le_iff₀ (by norm_num)]
  push_cast at a5 hβ ⊢
  simp only [zero_add]
  linarith
end Lines.Pair
#print axioms Lines.Pair.total_spec
