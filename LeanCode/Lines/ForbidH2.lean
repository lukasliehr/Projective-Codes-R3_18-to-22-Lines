import Lines.ForbidH1

/-! # Rows with different slopes: the table of the edges -/

noncomputable section
open Finset
namespace Lines.Forbid.G.Pe
open Lines.Gen (anti distinct)
local notation "dg" => dig 40 1099511627775

/-- slope and curvature of an edge -/
def nE (Z Q k : ℕ) : ℕ := (if on (dg Z k) = 1 then dg Q k else dg Q (k ^^^ 65)) % 16384
def qE (Z Q k : ℕ) : ℕ := (if on (dg Z k) = 1 then dg Q k else dg Q (k ^^^ 65)) / 16384 % 16384
def edJ (Z Q k : ℕ) : Ed := ⟨k, ((hE Z k : ℤ), (nE Z Q k : ℤ), (qE Z Q k : ℤ)), ((dg Z k % 16384 : ℕ) : ℤ) - 8192, ((dg Z (k ^^^ 65) % 16384 : ℕ) : ℤ) - 8192⟩
/-- what the test says about the lanes `Q` -/
structure LanQ (Q c : ℕ) (Cs : List ℕ) : Prop where
  one : ∀ k ∈ Cs, on (dg Q k) = 1
  out : ∀ k, k ∉ Cs → dg Q k = 0
  ed : ∀ k, ev k = true → dg Q k % 268435456 + c * on (dg Q (k ^^^ 65)) = dg Q (k ^^^ 65) % 268435456 + c * on (dg Q k)
variable {Z Q z h n q c0 : ℕ} {Cs : List ℕ} {LL : List (ℕ × ℕ)}
theorem grow' (H : Lan Z z h Cs LL) : grow 0 ((tbl Z).map (edJ Z Q)) = true := by
  refine grow_map (fun _ => rfl) (fun k hk => ⟨?_, (ev_even.mp (H.mem.mp hk).1).2⟩) (List.pairwise_lt_range.filter _)
  rcases Nat.eq_zero_or_pos k with rfl | h
  · exact absurd rfl (H.half hk)
  · exact h
theorem nb_le (H : Lan Z z h Cs LL) {R : Row} (hR : R.tab = (tbl Z).map (edJ Z Q)) (v : ℕ) : edN Z v ≤ nb R v := by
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
  have s : (((fun e : Ed => Nat.beq (Nat.div e.k 128) v || Nat.beq (Nat.div (Nat.mod e.k 64) 2) v) ∘ edJ Z Q) k && Nat.beq (eE Z k) 1) = (decide (k / 128 = v) || decide (k % 64 / 2 = v)) := by
    rw [e1, show Nat.beq 1 1 = true from rfl, Bool.and_true]
    show (Nat.beq (k / 128) v || Nat.beq (k % 64 / 2) v) = _
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, decide_eq_true_eq, decide_eq_true_eq]
  rw [s, e1]
  by_cases a : k / 128 = v <;> by_cases b : k % 64 / 2 = v
  · exact absurd (a.trans b.symm) hf
  · rw [if_pos a, if_neg b, decide_eq_true a]; rfl
  · rw [if_neg a, if_pos b, decide_eq_true b, Bool.or_true]; rfl
  · rw [if_neg a, if_neg b]; exact Nat.zero_le _
theorem conv_ok (H : Lan Z z h Cs LL) (HQ : LanQ Q c0 Cs) (hc0 : c0 = n + q * 16384) (hn : n < 16384) (hq : q < 16384) {R : Row} (hR : R.tab = (tbl Z).map (edJ Z Q)) (hh : h < 268435456) {h0 : ℕ} (e0 : h = h0 * 16384) (h0' : h0 < 16384) (hp : R.p0 = ((h0 : ℤ), (n : ℤ), (q : ℤ))) : conv R (mask Cs) = true := by
  unfold Forbid.conv
  rw [hR, List.all_eq_true]
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  obtain ⟨e, j⟩ := H.mem.mp hk
  have ed := (H.ed k e).hh
  have eq := HQ.ed k e
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · unfold nonneg edJ
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨decide_eq_true (Nat.cast_nonneg _), decide_eq_true (Nat.cast_nonneg _), decide_eq_true (Nat.cast_nonneg _)⟩
  · show ((hE Z k : ℤ), (nE Z Q k : ℤ), (qE Z Q k : ℤ)) = R.p0 ∨ (mask Cs).testBit k = true ∧ (mask Cs).testBit (k ^^^ 65) = true
    rw [mask_bit, mask_bit, hp]
    by_cases a : k ∈ Cs <;> by_cases b : k ^^^ 65 ∈ Cs
    · exact .inr ⟨a, b⟩
    · left
      rw [H.one k a, H.out _ b, on0] at ed
      rw [HQ.one k a, HQ.out _ b, on0] at eq
      have : hE Z k = h0 := by unfold hE; rw [if_pos (H.one k a)]; omega
      have i1 : nE Z Q k = n := by unfold nE; rw [if_pos (H.one k a)]; omega
      have i2 : qE Z Q k = q := by unfold qE; rw [if_pos (H.one k a)]; omega
      rw [this, i1, i2]
    · left
      rw [H.one _ b, H.out _ a, on0] at ed
      rw [HQ.one _ b, HQ.out _ a, on0] at eq
      have : hE Z k = h0 := by unfold hE; rw [H.out _ a, on0, if_neg (by norm_num)]; omega
      have i1 : nE Z Q k = n := by unfold nE; rw [H.out _ a, on0, if_neg (by norm_num)]; omega
      have i2 : qE Z Q k = q := by unfold qE; rw [H.out _ a, on0, if_neg (by norm_num)]; omega
      rw [this, i1, i2]
    · exact (j.elim a b).elim
theorem bal_ok (H : Lan Z z h Cs LL) {R : Row} (hR : R.tab = (tbl Z).map (edJ Z Q)) (hz : R.z = (z : ℕ)) : bal R (mask Cs) (LL.map castp) = true := by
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
theorem side_ok (H : Lan Z z h Cs LL) (HQ : LanQ Q c0 Cs) {R : Row} (hR : R.tab = (tbl Z).map (edJ Z Q)) {x y d e0 a b : ℕ} (hd : d < 268435456) (he : e0 < 268435456) (hc : code x y ∈ Cs) (hl : dg Z (code x y) = 268435456 + d) (hm : dg Q (code x y) = 268435456 + e0)
    (w1 : wt R x = (a : ℤ) - 32768) (w2 : wt R y = (b : ℤ) - 32768) : sd R x y = sG (a + b + d / 16384) (d % 16384) (e0 % 16384) (e0 / 16384) := by
  have nd : (R.tab.map Ed.k).Nodup := by rw [hR]; exact (grow_spec (grow' H)).2
  have o := H.one _ hc
  have oq := HQ.one _ hc
  have l := H.lt _ hc
  have f {k : ℕ} (h : k ∈ tbl Z) : find R k = edJ Z Q k := find_of (r := R) (e := edJ Z Q k) nd (by rw [hR]; exact List.mem_map_of_mem h)
  have h1 : (268435456 + d) / 16384 % 16384 = d / 16384 := by omega
  have h2 : (268435456 + d) % 16384 = d % 16384 := by omega
  have h3 : (268435456 + e0) % 16384 = e0 % 16384 := by omega
  have h4 : (268435456 + e0) / 16384 % 16384 = e0 / 16384 := by omega
  have fin (P : Poly) (B : ℤ) (hP : P = (((d / 16384 : ℕ) : ℤ), ((e0 % 16384 : ℕ) : ℤ), ((e0 / 16384 : ℕ) : ℤ))) (hB : B = ((d % 16384 : ℕ) : ℤ) - 8192) : Forbid.mk (wt R x + wt R y) P B = sG (a + b + d / 16384) (d % 16384) (e0 % 16384) (e0 / 16384) := by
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
    · show ((hE Z k : ℤ), (nE Z Q k : ℤ), (qE Z Q k : ℤ)) = _
      unfold hE nE qE; rw [if_pos o, if_pos o, hl, hm, h1, h3, h4]
    · show ((dg Z k % 16384 : ℕ) : ℤ) - 8192 = _
      rw [hl, h2]
  | false =>
    have e2 : even (k ^^^ 65) = true := by rw [even_xor, e]; rfl
    have e' : ev (k ^^^ 65) = true := ev_even.mpr ⟨Nat.xor_lt_two_pow (n := 12) l (by norm_num), e2⟩
    have m : k ^^^ 65 ∈ tbl Z := H.mem.mpr ⟨e', .inr (by rw [xor_xor65]; exact hc)⟩
    have ky : key k = k ^^^ 65 := by rw [key_eq, e]; rfl
    rw [ky, if_neg (by decide), f m]
    have ed := (H.ed _ e').hh
    have eq := HQ.ed _ e'
    rw [xor_xor65, o] at ed
    rw [xor_xor65, oq] at eq
    refine fin _ _ ?_ ?_
    · show ((hE Z (k ^^^ 65) : ℤ), (nE Z Q (k ^^^ 65) : ℤ), (qE Z Q (k ^^^ 65) : ℤ)) = _
      have : hE Z (k ^^^ 65) = d / 16384 := by
        unfold hE
        split_ifs with c
        · rw [c, hl] at ed; omega
        · rw [xor_xor65, hl, h1]
      have i1 : nE Z Q (k ^^^ 65) = e0 % 16384 := by
        unfold nE
        split_ifs with c
        · rw [HQ.one _ (H.on_iff.mp c), hm] at eq; omega
        · rw [xor_xor65, hm, h3]
      have i2 : qE Z Q (k ^^^ 65) = e0 / 16384 := by
        unfold qE
        split_ifs with c
        · rw [HQ.one _ (H.on_iff.mp c), hm] at eq; omega
        · rw [xor_xor65, hm, h4]
      rw [this, i1, i2]
    · show ((dg Z (k ^^^ 65 ^^^ 65) % 16384 : ℕ) : ℤ) - 8192 = _
      rw [xor_xor65, hl, h2]
end Lines.Forbid.G.Pe
end
#print axioms Lines.Forbid.G.Pe.side_ok
#print axioms Lines.Forbid.G.Pe.conv_ok
#print axioms Lines.Forbid.G.Pe.nb_le
#print axioms Lines.Forbid.G.Pe.bal_ok
