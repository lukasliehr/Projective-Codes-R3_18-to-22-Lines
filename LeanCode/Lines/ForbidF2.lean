import Lines.ForbidF1

/-! # The loops of the fast test: paths and stars -/

noncomputable section
open Finset
namespace Lines.Forbid
open Lines.Gen (anti distinct)

theorem ky_eq (c : ℕ) : ky c = key c := by unfold ky key even; cases Nat.beq (Nat.land c 64) 0 <;> rfl
/-- one of the two directions is a side of the pattern -/
def Seen (M k : ℕ) : Prop := M.testBit k = true ∨ M.testBit (k ^^^ 65) = true
theorem sn_iff {M c : ℕ} : sn M c = 1 ↔ Seen M c := by
  have e : sn M c = (M >>> c ||| M >>> (c ^^^ 65)) % 2 := mask1 _
  rw [e]
  have t : (M >>> c ||| M >>> (c ^^^ 65)).testBit 0 = (M.testBit c || M.testBit (c ^^^ 65)) := by rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight, add_zero, add_zero]
  rw [Nat.testBit_zero] at t
  unfold Seen
  rw [← Bool.or_eq_true, ← t, decide_eq_true_eq]
theorem seen_key {M c : ℕ} (h : Seen M c) : Seen M (key c) := by
  unfold Seen at *
  rw [key_eq]
  split_ifs
  · exact h
  · rw [xor_xor65]; exact h.symm

/-! ### Paths -/
def labS : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, W => Nat.land W 63 :: labS n (Nat.shiftRight W 6)
theorem labS_len : ∀ (n W : ℕ), (labS n W).length = n
  | 0, _ => rfl
  | n + 1, _ => by show (labS n _).length + 1 = _; rw [labS_len n]
theorem labS_lt : ∀ {n W x : ℕ}, x ∈ labS n W → x < 64
  | 0, _, _, h => absurd h List.not_mem_nil
  | n + 1, W, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rw [mask63]; exact Nat.mod_lt _ (by decide)
    · exact labS_lt h
/-- multipliers of the edges `l` -/
def ld (m : ℕ) (l : List ℕ) : List (ℕ × ℕ) := l.map fun k => (k, m)
theorem ld_sum (m : ℕ) (l : List ℕ) : ((ld m l).map Prod.snd).sum = m * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show m + ((ld m l).map _).sum = _; rw [ih, List.length_cons]; ring
theorem num_ld (m a : ℕ) (l : List ℕ) : num 20 Prod.fst Prod.snd (ld m (a :: l)) = m * 2 ^ (20 * a) + num 20 Prod.fst Prod.snd (ld m l) := num_cons _ _ _ _ _
theorem steps_len (a : ℕ) (l : List ℕ) : (steps a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => show (steps b l).length + 1 = _; rw [ih, List.length_cons]

theorem lpP_ok {M m x : ℕ} : ∀ {r W a S : ℕ} {K : ℕ → Bool}, lpP M m x r W a S K = true →
    (∀ k ∈ steps a (labS r W), Seen M k) ∧ (labS r W).getLastD a = anti x ∧ K (S + num 20 Prod.fst Prod.snd (ld m (steps a (labS r W)))) = true
  | 0, W, a, S, K, h => by
    have h : Tammes.FaceK.and2 (Nat.beq a (Nat.xor x 1)) (K S) = true := h
    exact ⟨fun _ h => absurd h List.not_mem_nil, beq_iff.mp (and2_iff.mp h).1, (and2_iff.mp h).2⟩
  | r + 1, W, a, S, K, h => by
    have h : Tammes.FaceK.and2 (Nat.beq (sn M (cd a (Nat.land W 63) (Nat.shiftRight a 1) (Nat.shiftRight (Nat.land W 63) 1))) 1)
      (lpP M m x r (Nat.shiftRight W 6) (Nat.land W 63) (Nat.add S (put 20 m (ky (cd a (Nat.land W 63) (Nat.shiftRight a 1) (Nat.shiftRight (Nat.land W 63) 1))))) K) = true := h
    have e : labS (r + 1) W = Nat.land W 63 :: labS r (Nat.shiftRight W 6) := rfl
    generalize Nat.land W 63 = b at *
    rw [shr, shr, pow_one, cd_eq, ky_eq, put_eq] at h
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨i1, i2, i3⟩ := lpP_ok h
    have s : steps a (b :: labS r (Nat.shiftRight W 6)) = key (code a b) :: steps b (labS r (Nat.shiftRight W 6)) := rfl
    rw [e, s]
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact seen_key (sn_iff.mp (beq_iff.mp h1))
      · exact i1 k hk
    · rw [List.getLastD_cons]; exact i2
    · rw [num_ld, ← add_assoc]; exact i3

/-- a path: multiplier, labels -/
def paN (W : ℕ) : ℕ × List ℕ := (Nat.land W 65535, Nat.land (Nat.shiftRight W 20) 63 :: labS (Nat.pred (Nat.land (Nat.shiftRight W 16) 15)) (Nat.shiftRight W 26))
def pathN : ℕ → ℕ → List (ℕ × List ℕ)
  | 0, _ => []
  | r + 1, W => paN W :: pathN r (Nat.shiftRight W 56)
def ptS (q : ℕ × List ℕ) : ℤ × List ℕ := (q.1, q.2)
def ptL (q : ℕ × List ℕ) : List (ℕ × ℕ) := ld q.1 (steps (q.2.headD 0) q.2.tail)

theorem lpQ_ok {pr : Rows.Sparse.Prices} {M : ℕ} : ∀ {r W S G Z : ℕ} {K : ℕ → ℕ → ℕ → Bool}, lpQ pr.path M r W S G Z K = true →
    (∀ q ∈ pathN r W, pathOK pr (ptS q) = true ∧ ∀ k ∈ steps (q.2.headD 0) q.2.tail, Seen M k) ∧
    K (S + num 20 Prod.fst Prod.snd ((pathN r W).flatMap ptL)) (G + ((pathN r W).map fun q => q.1 * pr.path q.2.tail.length).sum) (Z + (((pathN r W).flatMap ptL).map Prod.snd).sum) = true
  | 0, W, S, G, Z, K, h => ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | r + 1, W, S, G, Z, K, h => by
    have h : lQ2 M W S G Z (Nat.land W 65535) (Nat.pred (Nat.land (Nat.shiftRight W 16) 15)) (pr.path (Nat.pred (Nat.land (Nat.shiftRight W 16) 15))) (Nat.land (Nat.shiftRight W 20) 63)
      (fun S G Z => lpQ pr.path M r (Nat.shiftRight W 56) S G Z K) = true := h
    have e : pathN (r + 1) W = (Nat.land W 65535, Nat.land (Nat.shiftRight W 20) 63 :: labS (Nat.pred (Nat.land (Nat.shiftRight W 16) 15)) (Nat.shiftRight W 26)) :: pathN r (Nat.shiftRight W 56) := rfl
    have lx : Nat.land (Nat.shiftRight W 20) 63 < 64 := by rw [mask63]; exact Nat.mod_lt _ (by decide)
    generalize Nat.land W 65535 = m at *
    generalize Nat.pred (Nat.land (Nat.shiftRight W 16) 15) = n at *
    generalize Nat.land (Nat.shiftRight W 20) 63 = x at *
    unfold lQ2 at h
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨h2, h⟩ := and2_iff.mp h
    obtain ⟨h3, h4, h⟩ := lpP_ok h
    obtain ⟨i1, i2⟩ := lpQ_ok h
    rw [e]
    have ln := labS_len n (Nat.shiftRight W 26)
    refine ⟨fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨?_, h3⟩
        unfold pathOK ptS
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨⟨fun y hy => ?_, Nat.cast_nonneg _⟩, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact blt_iff.mpr lx
          · exact blt_iff.mpr (labS_lt hy)
        · rw [ble_iff, List.length_cons, ln]; have := ble_iff.mp h1; omega
        · exact beq_iff.mpr h4
        · show Nat.blt 0 (pr.path (labS n _).length) = true
          rw [ln]; exact h2
      · exact i1 q hq
    · rw [List.flatMap_cons, List.map_cons, List.sum_cons, num_append, List.map_append, List.sum_append]
      have s1 : S + (num 20 Prod.fst Prod.snd (ptL (m, x :: labS n (Nat.shiftRight W 26))) + num 20 Prod.fst Prod.snd ((pathN r (Nat.shiftRight W 56)).flatMap ptL))
        = S + num 20 Prod.fst Prod.snd (ld m (steps x (labS n (Nat.shiftRight W 26)))) + num 20 Prod.fst Prod.snd ((pathN r (Nat.shiftRight W 56)).flatMap ptL) := by rw [← add_assoc]; rfl
      have s2 : ((ptL (m, x :: labS n (Nat.shiftRight W 26))).map Prod.snd).sum = m * n := by
        show ((ld m (steps x (labS n _))).map _).sum = _
        rw [ld_sum, steps_len, ln]
      have s3 : (m, x :: labS n (Nat.shiftRight W 26)).1 * pr.path (m, x :: labS n (Nat.shiftRight W 26)).2.tail.length = m * pr.path n := by
        show m * pr.path (labS n _).length = _; rw [ln]
      rw [s1, s2, s3, ← add_assoc, ← add_assoc]
      exact i2

/-! ### Stars -/
/-- the edge of a star at a corner -/
def sk (d : ℕ) (c : ℕ × ℕ × ℕ) : ℕ := bif Nat.ble d 5 then key (code c.2.1 c.2.2) else bif Nat.beq (Nat.land c.1 1) 0 then key (code c.2.2 c.1) else key (code c.1 c.2.1)
/-- the edges of the star of `v` at the corners of the list -/
def sks (v d : ℕ) (l : List (ℕ × ℕ × ℕ)) : List ℕ := (l.filter fun c => Nat.beq (c.1 / 2) v).map (sk d)
theorem sks_app (v d : ℕ) (l m : List (ℕ × ℕ × ℕ)) : sks v d (l ++ m) = sks v d l ++ sks v d m := by unfold sks; rw [List.filter_append, List.map_append]
theorem star_eq (F : List (ℕ × ℕ × ℕ)) (v d : ℕ) : star F v d = sks v d (crns F) := rfl
theorem ld_app (m : ℕ) (k l : List ℕ) : ld m (k ++ l) = ld m k ++ ld m l := List.map_append
theorem st_ok (m v x y u d S : ℕ) : st m v x (x / 2) (code x y) (code y u) (code u x) (Nat.ble d 5) S = S + num 20 Prod.fst Prod.snd (ld m (sks v d [(x, y, u)])) := by
  unfold st
  rw [ky_eq, put_eq]
  have e : sks v d [(x, y, u)] = if Nat.beq (x / 2) v = true then [sk d (x, y, u)] else [] := by
    unfold sks; rw [List.filter_cons]; split_ifs <;> rfl
  rw [e]
  cases Nat.beq (x / 2) v
  · rfl
  · show S + _ = S + num 20 Prod.fst Prod.snd (ld m [sk d (x, y, u)])
    rw [num_ld]
    show _ = S + (m * 2 ^ (20 * sk d (x, y, u)) + 0)
    rw [add_zero]
    congr 4
    unfold sk
    cases Nat.ble d 5
    · cases Nat.beq (Nat.land x 1) 0 <;> rfl
    · rfl
theorem lpS_ok (m v d : ℕ) : ∀ (F : List (ℕ × ℕ × ℕ)) (S : ℕ), lpS m v (Nat.ble d 5) (F.map fcOf) S = S + num 20 Prod.fst Prod.snd (ld m (star F v d))
  | [], S => rfl
  | f :: F, S => by
    obtain ⟨x, y, u⟩ := f
    have h : lpS m v (Nat.ble d 5) (((x, y, u) :: F).map fcOf) S = lpS m v (Nat.ble d 5) (F.map fcOf) (st m v u (u / 2) (code u x) (code x y) (code y u) (Nat.ble d 5)
      (st m v y (y / 2) (code y u) (code u x) (code x y) (Nat.ble d 5) (st m v x (x / 2) (code x y) (code y u) (code u x) (Nat.ble d 5) S))) := rfl
    have e : crns ((x, y, u) :: F) = [(x, y, u)] ++ ([(y, u, x)] ++ ([(u, x, y)] ++ crns F)) := rfl
    rw [h, st_ok, st_ok, st_ok, lpS_ok m v d F, star_eq, star_eq, e, sks_app, sks_app, sks_app, ld_app, ld_app, ld_app, num_append, num_append, num_append]
    ring

theorem star_len (F : List (ℕ × ℕ × ℕ)) (v d : ℕ) : (star F v d).length = nc F v := by
  rw [star_eq]; unfold sks nc
  rw [List.length_map, List.countP_eq_length_filter]; rfl
def stN (W : ℕ) : ℕ × ℕ := (Nat.land W 65535, Nat.land (Nat.shiftRight W 16) 255)
def starN : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | r + 1, W => stN W :: starN r (Nat.shiftRight W 24)
def srS (q : ℕ × ℕ) : ℤ × ℕ := (q.1, q.2)
/-- the multipliers of a star, `d` the degrees -/
def srL (F : List (ℕ × ℕ × ℕ)) (d : ℕ → ℕ) (q : ℕ × ℕ) : List (ℕ × ℕ) := ld q.1 (star F q.2 (d q.2))

theorem lpR_ok {pr : Rows.Sparse.Prices} {C D : ℕ} {p : Pat} (hC : ∀ v, dig 8 255 C v = nc p.faces v) (hD : ∀ v, dig 8 255 D v = dgr p.degs v) :
    ∀ {r W S G Z : ℕ} {K : ℕ → ℕ → ℕ → Bool}, lpR pr.star C D (p.faces.map fcOf) r W S G Z K = true →
    (∀ q ∈ starN r W, starOK pr p (srS q) = true) ∧
    K (S + num 20 Prod.fst Prod.snd ((starN r W).flatMap (srL p.faces (dgr p.degs)))) (G + ((starN r W).map fun q => q.1 * pr.star (dgr p.degs q.2)).sum)
      (Z + (((starN r W).flatMap (srL p.faces (dgr p.degs))).map Prod.snd).sum) = true
  | 0, W, S, G, Z, K, h => ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | r + 1, W, S, G, Z, K, h => by
    have h : lR2 (p.faces.map fcOf) S G Z (Nat.land W 65535) (Nat.land (Nat.shiftRight W 16) 255) (dig 8 255 D (Nat.land (Nat.shiftRight W 16) 255)) (pr.star (dig 8 255 D (Nat.land (Nat.shiftRight W 16) 255)))
      (dig 8 255 C (Nat.land (Nat.shiftRight W 16) 255)) (fun S G Z => lpR pr.star C D (p.faces.map fcOf) r (Nat.shiftRight W 24) S G Z K) = true := h
    have e : starN (r + 1) W = (Nat.land W 65535, Nat.land (Nat.shiftRight W 16) 255) :: starN r (Nat.shiftRight W 24) := rfl
    generalize Nat.land W 65535 = m at *
    generalize Nat.land (Nat.shiftRight W 16) 255 = v at *
    rw [hC, hD] at h
    unfold lR2 at h
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨h2, h⟩ := and2_iff.mp h
    obtain ⟨h3, h⟩ := and2_iff.mp h
    rw [lpS_ok] at h
    obtain ⟨i1, i2⟩ := lpR_ok hC hD h
    rw [e]
    refine ⟨fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · unfold starOK srS
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.cast_nonneg _, ⟨h1, h2⟩, h3⟩
      · exact i1 q hq
    · rw [List.flatMap_cons, List.map_cons, List.sum_cons, num_append, List.map_append, List.sum_append]
      have s2 : ((srL p.faces (dgr p.degs) (m, v)).map Prod.snd).sum = m * dgr p.degs v := by
        show ((ld m (star _ _ _)).map _).sum = _
        rw [ld_sum, star_len, beq_iff.mp h2]
      rw [s2, ← add_assoc, ← add_assoc, ← add_assoc]
      exact i2
end Lines.Forbid
end
