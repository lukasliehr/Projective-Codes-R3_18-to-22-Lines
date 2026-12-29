import Lines.ForbidG1

/-! # The cheaper rows: paths and stars

As in `Lines/ForbidF2.lean`, with lanes of 40 bits; a path has a positive multiplier instead of a test that its edges are sides of the pattern. -/

noncomputable section
open Finset
namespace Lines.Forbid.G
open Lines.Gen (anti distinct)

theorem num_ld (m a : ℕ) (l : List ℕ) : num 40 Prod.fst Prod.snd (ld m (a :: l)) = m * 2 ^ (40 * a) + num 40 Prod.fst Prod.snd (ld m l) := num_cons _ _ _ _ _
theorem lpP_ok {m x : ℕ} : ∀ {r W a S : ℕ} {K : ℕ → Bool}, lpP m x r W a S K = true →
    (labS r W).getLastD a = anti x ∧ K (S + num 40 Prod.fst Prod.snd (ld m (steps a (labS r W)))) = true
  | 0, W, a, S, K, h => by
    have h : Tammes.FaceK.and2 (Nat.beq a (Nat.xor x 1)) (K S) = true := h
    exact ⟨beq_iff.mp (and2_iff.mp h).1, (and2_iff.mp h).2⟩
  | r + 1, W, a, S, K, h => by
    have h : lpP m x r (Nat.shiftRight W 6) (Nat.land W 63) (Nat.add S (put 40 m (ky (cd a (Nat.land W 63) (Nat.shiftRight a 1) (Nat.shiftRight (Nat.land W 63) 1))))) K = true := h
    have e : labS (r + 1) W = Nat.land W 63 :: labS r (Nat.shiftRight W 6) := rfl
    generalize Nat.land W 63 = b at *
    rw [shr a 1, shr b 1, pow_one, cd_eq, ky_eq, put_eq] at h
    obtain ⟨i2, i3⟩ := lpP_ok h
    have s : steps a (b :: labS r (Nat.shiftRight W 6)) = key (code a b) :: steps b (labS r (Nat.shiftRight W 6)) := rfl
    rw [e, s]
    refine ⟨?_, ?_⟩
    · rw [List.getLastD_cons]; exact i2
    · rw [num_ld, ← add_assoc]; exact i3

theorem lpQ_ok {pr : Rows.Sparse.Prices} : ∀ {r W S G Z : ℕ} {K : ℕ → ℕ → ℕ → Bool}, lpQ pr.path r W S G Z K = true →
    (∀ q ∈ pathN r W, pathOK pr (ptS q) = true ∧ 0 < q.1) ∧
    K (S + num 40 Prod.fst Prod.snd ((pathN r W).flatMap ptL)) (G + ((pathN r W).map fun q => q.1 * pr.path q.2.tail.length).sum) (Z + (((pathN r W).flatMap ptL).map Prod.snd).sum) = true
  | 0, W, S, G, Z, K, h => ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | r + 1, W, S, G, Z, K, h => by
    have h : lQ2 W S G Z (Nat.land W 65535) (Nat.pred (Nat.land (Nat.shiftRight W 16) 15)) (pr.path (Nat.pred (Nat.land (Nat.shiftRight W 16) 15))) (Nat.land (Nat.shiftRight W 20) 63)
      (fun S G Z => lpQ pr.path r (Nat.shiftRight W 56) S G Z K) = true := h
    have e : pathN (r + 1) W = (Nat.land W 65535, Nat.land (Nat.shiftRight W 20) 63 :: labS (Nat.pred (Nat.land (Nat.shiftRight W 16) 15)) (Nat.shiftRight W 26)) :: pathN r (Nat.shiftRight W 56) := rfl
    have lx : Nat.land (Nat.shiftRight W 20) 63 < 64 := by rw [mask63]; exact Nat.mod_lt _ (by decide)
    generalize Nat.land W 65535 = m at *
    generalize Nat.pred (Nat.land (Nat.shiftRight W 16) 15) = n at *
    generalize Nat.land (Nat.shiftRight W 20) 63 = x at *
    unfold lQ2 at h
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨h2, h⟩ := and2_iff.mp h
    have h2 := blt_iff.mp h2
    have h2 : 0 < m * pr.path n := h2
    obtain ⟨h4, h⟩ := lpP_ok h
    obtain ⟨i1, i2⟩ := lpQ_ok h
    rw [e]
    have ln := labS_len n (Nat.shiftRight W 26)
    refine ⟨fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨?_, Nat.pos_of_mul_pos_right h2⟩
        unfold pathOK ptS
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨⟨fun y hy => ?_, Nat.cast_nonneg _⟩, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact blt_iff.mpr lx
          · exact blt_iff.mpr (labS_lt hy)
        · rw [ble_iff, List.length_cons, ln]; have := ble_iff.mp h1; omega
        · exact beq_iff.mpr h4
        · show Nat.blt 0 (pr.path (labS n _).length) = true
          rw [ln]; exact blt_iff.mpr (Nat.pos_of_mul_pos_left h2)
      · exact i1 q hq
    · rw [List.flatMap_cons, List.map_cons, List.sum_cons, num_append, List.map_append, List.sum_append]
      have s1 : S + (num 40 Prod.fst Prod.snd (ptL (m, x :: labS n (Nat.shiftRight W 26))) + num 40 Prod.fst Prod.snd ((pathN r (Nat.shiftRight W 56)).flatMap ptL))
        = S + num 40 Prod.fst Prod.snd (ld m (steps x (labS n (Nat.shiftRight W 26)))) + num 40 Prod.fst Prod.snd ((pathN r (Nat.shiftRight W 56)).flatMap ptL) := by rw [← add_assoc]; rfl
      have s2 : ((ptL (m, x :: labS n (Nat.shiftRight W 26))).map Prod.snd).sum = m * n := by
        show ((ld m (steps x (labS n _))).map _).sum = _
        rw [ld_sum, steps_len, ln]
      have s3 : (m, x :: labS n (Nat.shiftRight W 26)).1 * pr.path (m, x :: labS n (Nat.shiftRight W 26)).2.tail.length = m * pr.path n := by
        show m * pr.path (labS n _).length = _; rw [ln]
      rw [s1, s2, s3, ← add_assoc, ← add_assoc]
      exact i2

/-! ### Stars -/
theorem st_ok (m v x y u d S : ℕ) : st m v x (x / 2) (code x y) (code y u) (code u x) (Nat.ble d 5) S = S + num 40 Prod.fst Prod.snd (ld m (sks v d [(x, y, u)])) := by
  unfold st
  rw [ky_eq, put_eq]
  have e : sks v d [(x, y, u)] = if Nat.beq (x / 2) v = true then [sk d (x, y, u)] else [] := by
    unfold sks; rw [List.filter_cons]; split_ifs <;> rfl
  rw [e]
  cases Nat.beq (x / 2) v
  · rfl
  · show S + _ = S + num 40 Prod.fst Prod.snd (ld m [sk d (x, y, u)])
    rw [num_ld]
    show _ = S + (m * 2 ^ (40 * sk d (x, y, u)) + 0)
    rw [add_zero]
    congr 4
    unfold sk
    cases Nat.ble d 5
    · cases Nat.beq (Nat.land x 1) 0 <;> rfl
    · rfl
theorem lpS_ok (m v d : ℕ) : ∀ (r w S : ℕ), lpS m v (Nat.ble d 5) r w S = S + num 40 Prod.fst Prod.snd (ld m (star (facesK r w) v d))
  | 0, w, S => rfl
  | r + 1, w, S => by
    have e : facesK (r + 1) w = (w % 64, Nat.shiftRight w 6 % 64, Nat.shiftRight w 12 % 64) :: facesK r (Nat.shiftRight w 18) := rfl
    have h : lpS m v (Nat.ble d 5) (r + 1) w S = lpS m v (Nat.ble d 5) r (Nat.shiftRight w 18) (sF0 m v (Nat.ble d 5) (Nat.land w 63) (Nat.land (Nat.shiftRight w 6) 63) (Nat.land (Nat.shiftRight w 12) 63) S) := rfl
    rw [h, e, mask63, mask63, mask63]
    generalize w % 64 = x
    generalize Nat.shiftRight w 6 % 64 = y
    generalize Nat.shiftRight w 12 % 64 = u
    unfold sF0 sF1
    have c : crns ((x, y, u) :: facesK r (Nat.shiftRight w 18)) = [(x, y, u)] ++ ([(y, u, x)] ++ ([(u, x, y)] ++ crns (facesK r (Nat.shiftRight w 18)))) := rfl
    rw [shr x 1, shr y 1, shr u 1, pow_one, cd_eq, cd_eq, cd_eq, st_ok, st_ok, st_ok, lpS_ok m v d r, star_eq, star_eq, c, sks_app, sks_app, sks_app, ld_app, ld_app, ld_app, num_append, num_append, num_append]
    ring
theorem lpR_ok {pr : Rows.Sparse.Prices} {C D rf w : ℕ} {p : Pat} (hp : p.faces = facesK rf w) (hC : ∀ v, dig 8 255 C v = nc p.faces v) (hD : ∀ v, dig 8 255 D v = dgr p.degs v) :
    ∀ {r W S G Z : ℕ} {K : ℕ → ℕ → ℕ → Bool}, lpR pr.star C D rf w r W S G Z K = true →
    (∀ q ∈ starN r W, starOK pr p (srS q) = true) ∧
    K (S + num 40 Prod.fst Prod.snd ((starN r W).flatMap (srL p.faces (dgr p.degs)))) (G + ((starN r W).map fun q => q.1 * pr.star (dgr p.degs q.2)).sum)
      (Z + (((starN r W).flatMap (srL p.faces (dgr p.degs))).map Prod.snd).sum) = true
  | 0, W, S, G, Z, K, h => ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | r + 1, W, S, G, Z, K, h => by
    have h : lR2 rf w S G Z (Nat.land W 65535) (Nat.land (Nat.shiftRight W 16) 255) (dig 8 255 D (Nat.land (Nat.shiftRight W 16) 255)) (pr.star (dig 8 255 D (Nat.land (Nat.shiftRight W 16) 255)))
      (dig 8 255 C (Nat.land (Nat.shiftRight W 16) 255)) (fun S G Z => lpR pr.star C D rf w r (Nat.shiftRight W 24) S G Z K) = true := h
    have e : starN (r + 1) W = (Nat.land W 65535, Nat.land (Nat.shiftRight W 16) 255) :: starN r (Nat.shiftRight W 24) := rfl
    generalize Nat.land W 65535 = m at *
    generalize Nat.land (Nat.shiftRight W 16) 255 = v at *
    rw [hC, hD] at h
    unfold lR2 at h
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨h2, h⟩ := and2_iff.mp h
    obtain ⟨h3, h⟩ := and2_iff.mp h
    rw [lpS_ok, ← hp] at h
    obtain ⟨i1, i2⟩ := lpR_ok hp hC hD h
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
end Lines.Forbid.G
end
#print axioms Lines.Forbid.G.lpR_ok
