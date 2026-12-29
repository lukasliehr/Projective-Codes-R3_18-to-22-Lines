import Lines.ForbidG6

/-! # The cheaper rows: the table of the edges -/

noncomputable section
open Finset
namespace Lines.Forbid.G
open Lines.Gen (anti distinct)
local notation "dg" => dig 40 1099511627775

/-- the edges -/
def tbl (Z : ℕ) : List ℕ := (List.range 4096).filter fun k => Nat.beq (eE Z k) 1
/-- the constant coefficient of an edge -/
def hE (Z k : ℕ) : ℕ := (if on (dg Z k) = 1 then dg Z k else dg Z (k ^^^ 65)) / 16384 % 16384
def edG (Z n q k : ℕ) : Ed := ⟨k, ((hE Z k : ℤ), (n : ℤ), (q : ℤ)), ((dg Z k % 16384 : ℕ) : ℤ) - 8192, ((dg Z (k ^^^ 65) % 16384 : ℕ) : ℤ) - 8192⟩
theorem ev_even {k : ℕ} : ev k = true ↔ k < 4096 ∧ even k = true := by rw [ev_iff, even_iff, decide_eq_true_eq]
theorem grow_map {f : ℕ → Ed} (hf : ∀ k, (f k).k = k) : ∀ {l : List ℕ} {a : ℕ}, (∀ k ∈ l, a < k ∧ even k = true) → l.Pairwise (· < ·) → grow a (l.map f) = true
  | [], _, _, _ => rfl
  | k :: l, a, h, p => by
    rw [List.pairwise_cons] at p
    have h1 := h k List.mem_cons_self
    rw [List.map_cons]
    show (Nat.blt a (f k).k && (even (f k).k && grow (f k).k (l.map f))) = true
    rw [hf, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨Nat.blt_eq.mpr h1.1, h1.2, grow_map hf (fun j hj => ⟨p.1 j hj, (h j (List.mem_cons_of_mem _ hj)).2⟩) p.2⟩
theorem countP_range (f : ℕ → Bool) : ∀ n, (List.range n).countP f = ∑ k ∈ range n, if f k = true then 1 else 0
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.countP_append, countP_range f n, sum_range_succ, List.countP_singleton]
theorem half_code (x y : ℕ) (hx : x < 64) (hy : y < 64) (h : x / 2 = y / 2) : code x y / 128 = code x y % 64 / 2 := by
  have := anti_div x; have := anti_div y; have := anti_lt hx; have := anti_lt hy
  rw [code_eq, if_neg (by omega)]; omega
theorem key_lt {k : ℕ} (h : k < 4096) : key k < 4096 := by
  rw [key_eq]; split_ifs
  · exact h
  · exact Nat.xor_lt_two_pow (n := 12) h (by norm_num)
theorem steps_lt : ∀ {l : List ℕ} {a k : ℕ}, a < 64 → (∀ b ∈ l, b < 64) → k ∈ steps a l → k < 4096
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | b :: l, a, k, ha, hl, h => by
    have hb := hl b List.mem_cons_self
    rcases List.mem_cons.mp h with rfl | h
    · exact key_lt (code_lt ha hb)
    · exact steps_lt hb (fun c hc => hl c (List.mem_cons_of_mem _ hc)) h

/-- what the test of the edges says about the lanes `Z` of the darts `Cs`; `LL` the multipliers -/
structure Lan (Z z h : ℕ) (Cs : List ℕ) (LL : List (ℕ × ℕ)) : Prop where
  up : ∀ k, dg Z k < 536870912
  one : ∀ k ∈ Cs, on (dg Z k) = 1
  out : ∀ k, k ∉ Cs → dg Z k = 0
  same : ∀ k < 4096, k / 128 = k % 64 / 2 → dg Z k = 0
  lt : ∀ k ∈ Cs, k < 4096
  ed : ∀ k, ev k = true → EdL z h (dg Z k) (dg Z (k ^^^ 65)) (at_ Prod.fst Prod.snd LL k)
variable {Z z h n q : ℕ} {Cs : List ℕ} {LL : List (ℕ × ℕ)}
theorem on0 : on 0 = 0 := rfl
theorem Lan.on_iff (H : Lan Z z h Cs LL) {k : ℕ} : on (dg Z k) = 1 ↔ k ∈ Cs := by
  refine ⟨fun j => ?_, H.one k⟩
  by_contra c
  rw [H.out k c, on0] at j
  exact absurd j (by norm_num)
theorem Lan.mem (H : Lan Z z h Cs LL) {k : ℕ} : k ∈ tbl Z ↔ ev k = true ∧ (k ∈ Cs ∨ k ^^^ 65 ∈ Cs) := by
  unfold tbl
  rw [List.mem_filter, List.mem_range, Nat.beq_eq]
  unfold eE
  constructor
  · rintro ⟨h1, h2⟩
    cases e : ev k with
    | false => rw [e, cond_false] at h2; exact absurd h2 (by norm_num)
    | true =>
      rw [e, cond_true, opp_dg, e, cond_true, Nat.mod_eq_of_lt (H.up _)] at h2
      refine ⟨rfl, ?_⟩
      by_contra c
      rw [if_neg fun j => c ((or_congr H.on_iff H.on_iff).mp j)] at h2
      exact absurd h2 (by norm_num)
  · rintro ⟨e, h2⟩
    refine ⟨(ev_iff.mp e).1, ?_⟩
    rw [e, cond_true, opp_dg, e, cond_true, Nat.mod_eq_of_lt (H.up _), if_pos ((or_congr H.on_iff H.on_iff).mpr h2)]
def chkS : Bool := (List.range 4096).all fun k => bif ev k && Nat.beq (k / 128) (k % 64 / 2) then Nat.blt (Nat.xor k 65) 4096 && Nat.beq (Nat.xor k 65 / 128) (Nat.xor k 65 % 64 / 2) else true
theorem chkS_ok : chkS = true := by decide +kernel
theorem same_xor {k : ℕ} (e : ev k = true) (h : k / 128 = k % 64 / 2) : (k ^^^ 65) < 4096 ∧ (k ^^^ 65) / 128 = (k ^^^ 65) % 64 / 2 := by
  have := List.all_eq_true.mp chkS_ok k (List.mem_range.mpr (ev_iff.mp e).1)
  rw [e, Bool.true_and, Nat.beq_eq.mpr h, cond_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this
  exact this
theorem Lan.half (H : Lan Z z h Cs LL) {k : ℕ} (hk : k ∈ tbl Z) : k / 128 ≠ k % 64 / 2 := fun c => by
  obtain ⟨e, j⟩ := H.mem.mp hk
  rcases j with j | j
  · have := H.one k j
    rw [H.same k (ev_iff.mp e).1 c, on0] at this; exact absurd this (by norm_num)
  · have := H.one _ j
    rw [H.same _ (same_xor e c).1 (same_xor e c).2, on0] at this; exact absurd this (by norm_num)
theorem Lan.grow (H : Lan Z z h Cs LL) : grow 0 ((tbl Z).map (edG Z n q)) = true := by
  refine grow_map (fun _ => rfl) (fun k hk => ⟨?_, (ev_even.mp (H.mem.mp hk).1).2⟩) (List.pairwise_lt_range.filter _)
  rcases Nat.eq_zero_or_pos k with rfl | h
  · exact absurd rfl (H.half hk)
  · exact h
theorem Lan.nb (H : Lan Z z h Cs LL) {R : Row} (hR : R.tab = (tbl Z).map (edG Z n q)) (v : ℕ) : edN Z v ≤ nb R v := by
  refine (edN_le Z v).trans ?_
  unfold Forbid.nb tbl at *
  rw [hR, List.countP_map, List.countP_filter, countP_range, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hk := mem_range.mp hk
  have e1 := eE_le Z k
  rcases Nat.eq_zero_or_pos (eE Z k) with e0 | e0
  · rw [e0]; simp
  have e1 : eE Z k = 1 := by omega
  have m : k ∈ tbl Z := by unfold tbl; rw [List.mem_filter]; exact ⟨List.mem_range.mpr hk, Nat.beq_eq.mpr e1⟩
  have hf := H.half m
  have s : (((fun e : Ed => Nat.beq (Nat.div e.k 128) v || Nat.beq (Nat.div (Nat.mod e.k 64) 2) v) ∘ edG Z n q) k && Nat.beq (eE Z k) 1) = (decide (k / 128 = v) || decide (k % 64 / 2 = v)) := by
    rw [e1, show Nat.beq 1 1 = true from rfl, Bool.and_true]
    show (Nat.beq (k / 128) v || Nat.beq (k % 64 / 2) v) = _
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, decide_eq_true_eq, decide_eq_true_eq]
  rw [s, e1]
  by_cases a : k / 128 = v <;> by_cases b : k % 64 / 2 = v
  · exact absurd (a.trans b.symm) hf
  · rw [if_pos a, if_neg b, decide_eq_true a]; rfl
  · rw [if_neg a, if_pos b, decide_eq_true b, Bool.or_true]; rfl
  · rw [if_neg a, if_neg b]; exact Nat.zero_le _
theorem Lan.conv (H : Lan Z z h Cs LL) {R : Row} (hR : R.tab = (tbl Z).map (edG Z n q)) (hh : h < 268435456) {h0 : ℕ} (e0 : h = h0 * 16384) (h0' : h0 < 16384) (hp : R.p0 = ((h0 : ℤ), (n : ℤ), (q : ℤ))) : conv R (mask Cs) = true := by
  unfold Forbid.conv
  rw [hR, List.all_eq_true]
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  obtain ⟨e, j⟩ := H.mem.mp hk
  have ed := (H.ed k e).hh
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · unfold nonneg edG
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨decide_eq_true (Nat.cast_nonneg _), decide_eq_true (Nat.cast_nonneg _), decide_eq_true (Nat.cast_nonneg _)⟩
  · show ((hE Z k : ℤ), (n : ℤ), (q : ℤ)) = R.p0 ∨ (mask Cs).testBit k = true ∧ (mask Cs).testBit (k ^^^ 65) = true
    rw [mask_bit, mask_bit, hp]
    by_cases a : k ∈ Cs <;> by_cases b : k ^^^ 65 ∈ Cs
    · exact .inr ⟨a, b⟩
    · left
      rw [H.one k a, H.out _ b, on0] at ed
      have : hE Z k = h0 := by unfold hE; rw [if_pos (H.one k a)]; omega
      rw [this]
    · left
      rw [H.one _ b, H.out _ a, on0] at ed
      have : hE Z k = h0 := by unfold hE; rw [H.out _ a, on0, if_neg (by norm_num)]; omega
      rw [this]
    · exact (j.elim a b).elim
/-- every multiplier belongs to an edge -/
theorem Lan.any (H : Lan Z z h Cs LL) {e : ℕ × ℕ} (he : e ∈ LL) (ev' : ev e.1 = true) (p : 0 < e.2 ∨ Seen (mask Cs) e.1) : e.1 ∈ tbl Z := by
  refine H.mem.mpr ⟨ev', ?_⟩
  rcases p with p | p
  · by_contra c
    rw [not_or] at c
    have ld := (H.ed _ ev').ld
    rw [H.out _ c.1, H.out _ c.2, on0] at ld
    have : e.2 ≤ at_ Prod.fst Prod.snd LL e.1 := by
      unfold at_
      refine List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨e, he, if_pos rfl⟩)
    omega
  · unfold Seen at p; rwa [mask_bit, mask_bit] at p
theorem Lan.bal (H : Lan Z z h Cs LL) {R : Row} (hR : R.tab = (tbl Z).map (edG Z n q)) (hz : R.z = (z : ℕ)) : bal R (mask Cs) (LL.map castp) = true := by
  unfold Forbid.bal
  rw [hR, List.all_eq_true]
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  obtain ⟨e, j⟩ := H.mem.mp hk
  have ld := (H.ed k e).ld
  rw [load_cast, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · show (mask Cs).testBit k = true ∨ (mask Cs).testBit (k ^^^ 65) = true
    rwa [mask_bit, mask_bit]
  · show (at_ Prod.fst Prod.snd LL k : ℤ) ≤ (bif (mask Cs).testBit k then ((dg Z k % 16384 : ℕ) : ℤ) - 8192 + R.z else 0) + (bif (mask Cs).testBit (k ^^^ 65) then ((dg Z (k ^^^ 65) % 16384 : ℕ) : ℤ) - 8192 + R.z else 0)
    have t {k : ℕ} (h : k ∈ Cs) : (mask Cs).testBit k = true := mask_bit.mpr h
    have f {k : ℕ} (h : k ∉ Cs) : (mask Cs).testBit k = false := by rw [Bool.eq_false_iff]; exact fun j => h (mask_bit.mp j)
    rw [hz]
    by_cases a : k ∈ Cs <;> by_cases b : k ^^^ 65 ∈ Cs
    · rw [t a, t b, cond_true, cond_true]
      rw [H.one _ a, H.one _ b] at ld
      omega
    · rw [t a, f b, cond_true, cond_false]
      rw [H.one _ a, H.out _ b, on0] at ld
      omega
    · rw [f a, t b, cond_true, cond_false]
      rw [H.one _ b, H.out _ a, on0] at ld
      omega
    · exact (j.elim a b).elim
/-- the entry of a side -/
theorem Lan.side (H : Lan Z z h Cs LL) {R : Row} (hR : R.tab = (tbl Z).map (edG Z n q)) {x y d a b : ℕ} (hd : d < 268435456) (hc : code x y ∈ Cs) (hl : dg Z (code x y) = 268435456 + d)
    (w1 : wt R x = (a : ℤ) - 32768) (w2 : wt R y = (b : ℤ) - 32768) : sd R x y = sG (a + b + d / 16384) (d % 16384) n q := by
  have nd : (R.tab.map Ed.k).Nodup := by rw [hR]; exact (grow_spec H.grow).2
  have o := H.one _ hc
  have l := H.lt _ hc
  have f {k : ℕ} (h : k ∈ tbl Z) : find R k = edG Z n q k := find_of (r := R) (e := edG Z n q k) nd (by rw [hR]; exact List.mem_map_of_mem h)
  have h1 : (268435456 + d) / 16384 % 16384 = d / 16384 := by omega
  have h2 : (268435456 + d) % 16384 = d % 16384 := by omega
  have fin (P : Poly) (B : ℤ) (hP : P = (((d / 16384 : ℕ) : ℤ), (n : ℤ), (q : ℤ))) (hB : B = ((d % 16384 : ℕ) : ℤ) - 8192) : Forbid.mk (wt R x + wt R y) P B = sG (a + b + d / 16384) (d % 16384) n q := by
    rw [hP, hB, w1, w2]; unfold Forbid.mk sG
    refine Prod.ext ?_ rfl
    dsimp only
    push_cast; ring
  unfold sd pol
  rw [chg_eq]
  generalize code x y = k at *
  cases e : even k with
  | true =>
    have e' : ev k = true := ev_even.mpr ⟨l, e⟩
    rw [key_of e, if_pos rfl, f (H.mem.mpr ⟨e', .inl hc⟩)]
    refine fin _ _ ?_ ?_
    · show ((hE Z k : ℤ), (n : ℤ), (q : ℤ)) = _
      unfold hE; rw [if_pos o, hl, h1]
    · show ((dg Z k % 16384 : ℕ) : ℤ) - 8192 = _
      rw [hl, h2]
  | false =>
    have e2 : even (k ^^^ 65) = true := by rw [even_xor, e]; rfl
    have e' : ev (k ^^^ 65) = true := ev_even.mpr ⟨Nat.xor_lt_two_pow (n := 12) l (by norm_num), e2⟩
    have m : k ^^^ 65 ∈ tbl Z := H.mem.mpr ⟨e', .inr (by rw [xor_xor65]; exact hc)⟩
    have ky : key k = k ^^^ 65 := by rw [key_eq, e]; rfl
    rw [ky, if_neg (by decide), f m]
    have ed := (H.ed _ e').hh
    rw [xor_xor65, o] at ed
    refine fin _ _ ?_ ?_
    · show ((hE Z (k ^^^ 65) : ℤ), (n : ℤ), (q : ℤ)) = _
      have : hE Z (k ^^^ 65) = d / 16384 := by
        unfold hE
        split_ifs with c
        · rw [c, hl] at ed; omega
        · rw [xor_xor65, hl, h1]
      rw [this]
    · show ((dg Z (k ^^^ 65 ^^^ 65) % 16384 : ℕ) : ℤ) - 8192 = _
      rw [xor_xor65, hl, h2]
end Lines.Forbid.G
end
