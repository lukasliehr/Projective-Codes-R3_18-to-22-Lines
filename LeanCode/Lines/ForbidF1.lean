import Lines.ForbidDig

/-! # The loops of the fast test: triangles, degrees -/

noncomputable section
open Finset
namespace Lines.Forbid

/-! ### The triangles -/
def fcOf (f : ℕ × ℕ × ℕ) : Fc := ⟨f.1, f.2.1, f.2.2, f.1 / 2, f.2.1 / 2, f.2.2 / 2, code f.1 f.2.1, code f.2.1 f.2.2, code f.2.2 f.1⟩
theorem cd_eq (x y : ℕ) : cd x y (x / 2) (y / 2) = code x y := by
  unfold cd code; show _ = bif Nat.blt (x / 2) (y / 2) then _ else _
  cases Nat.blt (x / 2) (y / 2) <;> rfl
theorem code_ne {x y u : ℕ} (hx : x < 64) (hy : y < 64) (hu : u < 64) (h : x / 2 ≠ y / 2) : code x y ≠ code y u := fun e => by
  rcases code_inj hx hy hy hu e with ⟨e, -⟩ | ⟨-, e⟩
  · exact h (by rw [e])
  · have := anti_mod y; rw [← e] at this; omega
theorem lbl {r W : ℕ} : ∀ f ∈ facesK r W, f.1 < 64 ∧ f.2.1 < 64 ∧ f.2.2 < 64 := by
  induction r generalizing W with
  | zero => intro f hf; exact absurd hf List.not_mem_nil
  | succ r ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
    · exact ih f hf
theorem codes_cons (f : ℕ × ℕ × ℕ) (F : List (ℕ × ℕ × ℕ)) : codes (f :: F) = code f.1 f.2.1 :: code f.2.1 f.2.2 :: code f.2.2 f.1 :: codes F := rfl
theorem crns_cons (f : ℕ × ℕ × ℕ) (F : List (ℕ × ℕ × ℕ)) : crns (f :: F) = f :: (f.2.1, f.2.2, f.1) :: (f.2.2, f.1, f.2.1) :: crns F := rfl
theorem land_zero {M p : ℕ} (h : Nat.land M p = 0) {n : ℕ} (hp : p.testBit n = true) : M.testBit n = false := by
  have k : (M &&& p).testBit n = false := by rw [show M &&& p = 0 from h]; exact Nat.zero_testBit n
  rw [Nat.testBit_and, hp, Bool.and_true] at k; exact k
theorem bit3 (i j k n : ℕ) : (Nat.lor (Nat.shiftLeft 1 i) (Nat.lor (Nat.shiftLeft 1 j) (Nat.shiftLeft 1 k))).testBit n = true ↔ n = i ∨ n = j ∨ n = k := by
  rw [shl, shl, shl, one_mul, one_mul, one_mul]
  show (2 ^ i ||| (2 ^ j ||| 2 ^ k)).testBit n = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  tauto

theorem lF_ok {x y u M C : ℕ} {K : Fc → ℕ → ℕ → Bool} (h : lF0 x y u M C K = true) : (x / 2 ≠ y / 2 ∧ y / 2 ≠ u / 2 ∧ u / 2 ≠ x / 2) ∧
    ∃ p, (∀ n, p.testBit n = true ↔ n = code x y ∨ n = code y u ∨ n = code u x) ∧ Nat.land M p = 0 ∧
      K (fcOf (x, y, u)) (C + (2 ^ (8 * (x / 2)) + (2 ^ (8 * (y / 2)) + 2 ^ (8 * (u / 2))))) (Nat.lor M p) = true := by
  unfold lF0 lF1 lF2 lF3 at h
  rw [shr, shr, shr, pow_one, cd_eq, cd_eq, cd_eq] at h
  obtain ⟨h1, h⟩ := and2_iff.mp h
  obtain ⟨h2, h3⟩ := and2_iff.mp h
  rw [blt_iff] at h1
  rw [beq_iff] at h2
  dsimp only at h1 h2 h3
  have ne {a b : ℕ} (h : 0 < Nat.xor a b) : a ≠ b := by rintro rfl; exact absurd h (by rw [show Nat.xor a a = 0 from Nat.xor_self a]; exact lt_irrefl 0)
  refine ⟨⟨ne (Nat.pos_of_mul_pos_right h1), ne (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left h1)), ne (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left h1))⟩, _, bit3 _ _ _, h2, ?_⟩
  rw [put_eq, put_eq, put_eq, one_mul, one_mul, one_mul] at h3
  exact h3

/-- the vertex of a corner -/
def cv (c : ℕ × ℕ × ℕ) : ℕ := c.1 / 2
theorem lpF_ok : ∀ {r W C M : ℕ} {K : List Fc → ℕ → ℕ → Bool}, lpF r W C M K = true →
    (∀ c ∈ crns (facesK r W), c.1 / 2 ≠ c.2.1 / 2) ∧ (codes (facesK r W)).Nodup ∧ (∀ c ∈ codes (facesK r W), M.testBit c = false) ∧
    ∃ M', (∀ k, M'.testBit k = true ↔ M.testBit k = true ∨ k ∈ codes (facesK r W)) ∧ K ((facesK r W).map fcOf) (C + num 8 cv (fun _ => 1) (crns (facesK r W))) M' = true
  | 0, W, C, M, K, h => ⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil, fun _ h => absurd h List.not_mem_nil, M, fun k => ⟨.inl, fun h => h.resolve_right List.not_mem_nil⟩, h⟩
  | r + 1, W, C, M, K, h => by
    have h : lF0 (Nat.land W 63) (Nat.land (Nat.shiftRight W 6) 63) (Nat.land (Nat.shiftRight W 12) 63) M C (fun f C M => lpF r (Nat.shiftRight W 18) C M fun l => K (f :: l)) = true := h
    rw [mask63, mask63, mask63] at h
    obtain ⟨⟨n1, n2, n3⟩, p, hp, hz, h⟩ := lF_ok h
    have e : facesK (r + 1) W = (W % 64, Nat.shiftRight W 6 % 64, Nat.shiftRight W 12 % 64) :: facesK r (Nat.shiftRight W 18) := rfl
    have lx : W % 64 < 64 := Nat.mod_lt _ (by decide)
    have ly : Nat.shiftRight W 6 % 64 < 64 := Nat.mod_lt _ (by decide)
    have lu : Nat.shiftRight W 12 % 64 < 64 := Nat.mod_lt _ (by decide)
    generalize W % 64 = x at *
    generalize Nat.shiftRight W 6 % 64 = y at *
    generalize Nat.shiftRight W 12 % 64 = u at *
    obtain ⟨i1, i2, i3, M', i4, i5⟩ := lpF_ok h
    have i3 (c : ℕ) (hc : c ∈ codes (facesK r (Nat.shiftRight W 18))) : M.testBit c = false ∧ p.testBit c = false := by
      have k := i3 c hc
      rw [show Nat.lor M p = M ||| p from rfl, Nat.testBit_or, Bool.or_eq_false_iff] at k
      exact k
    rw [e, codes_cons, crns_cons]
    refine ⟨?_, ?_, ?_, M', fun k => ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc
      exacts [n1, n2, n3, i1 c hc]
    · have nm (c : ℕ) (hc : c = code x y ∨ c = code y u ∨ c = code u x) : c ∉ codes (facesK r (Nat.shiftRight W 18)) := fun k => by
        have a := (hp c).mpr hc
        rw [(i3 c k).2] at a; exact Bool.false_ne_true a
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨code_ne lx ly lu n1, (code_ne lu lx ly n3).symm, nm _ (.inl rfl)⟩, ⟨code_ne ly lu lx n2, nm _ (.inr (.inl rfl))⟩, nm _ (.inr (.inr rfl)), i2⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with h | h | h | hc
      · exact land_zero hz ((hp c).mpr (.inl h))
      · exact land_zero hz ((hp c).mpr (.inr (.inl h)))
      · exact land_zero hz ((hp c).mpr (.inr (.inr h)))
      · exact (i3 c hc).1
    · rw [i4 k, show Nat.lor M p = M ||| p from rfl, Nat.testBit_or, Bool.or_eq_true, hp k]
      simp only [List.mem_cons]
      tauto
    · rw [num_cons, num_cons, num_cons]
      have s : C + (1 * 2 ^ (8 * cv (x, y, u)) + (1 * 2 ^ (8 * cv (y, u, x)) + (1 * 2 ^ (8 * cv (u, x, y)) + num 8 cv (fun _ => 1) (crns (facesK r (Nat.shiftRight W 18))))))
          = C + (2 ^ (8 * (x / 2)) + (2 ^ (8 * (y / 2)) + 2 ^ (8 * (u / 2)))) + num 8 cv (fun _ => 1) (crns (facesK r (Nat.shiftRight W 18))) := by
        unfold cv; ring
      rw [s]; exact i5

/-! ### The known degrees -/
theorem lpG_ok {C : ℕ} : ∀ {r W V D N : ℕ} {K : ℕ → ℕ → Bool}, lpG C r W V D N K = true →
    (∀ q ∈ degsK r W, 1 ≤ q.2 ∧ 1 ≤ dig 8 255 C (q.1 / 2)) ∧ ((degsK r W).map fun q => q.1 / 2).Nodup ∧ (∀ q ∈ degsK r W, V.testBit (q.1 / 2) = false) ∧
    K (D + num 8 (fun q : ℕ × ℕ => q.1 / 2) (fun q => q.2) (degsK r W)) (N + num 8 (fun q : ℕ × ℕ => q.2) (fun _ => 1) (degsK r W)) = true
  | 0, W, V, D, N, K, h => ⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil, fun _ h => absurd h List.not_mem_nil, h⟩
  | r + 1, W, V, D, N, K, h => by
    have h : lG1 C W V D N (Nat.land (Nat.shiftRight W 1) 31) (Nat.land (Nat.shiftRight W 6) 15) (fun W V D N => lpG C r W V D N K) = true := h
    have e : degsK (r + 1) W = (W % 64, Nat.shiftRight W 6 % 16) :: degsK r (Nat.shiftRight W 10) := rfl
    have ev : Nat.land (Nat.shiftRight W 1) 31 = W % 64 / 2 := by rw [mask31, shr]; omega
    rw [ev, mask15] at h
    generalize W % 64 = x at *
    generalize Nat.shiftRight W 6 % 16 = d at *
    unfold lG1 at h
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨h2, h⟩ := and2_iff.mp h
    rw [blt_iff] at h1
    rw [beq_iff, shl, one_mul] at h2
    obtain ⟨i1, i2, i3, i4⟩ := lpG_ok h
    have i3 (q : ℕ × ℕ) (hq : q ∈ degsK r (Nat.shiftRight W 10)) : V.testBit (q.1 / 2) = false ∧ x / 2 ≠ q.1 / 2 := by
      have k := i3 q hq
      rw [shl, one_mul, show Nat.lor V (2 ^ (x / 2)) = V ||| 2 ^ (x / 2) from rfl, Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow, decide_eq_false_iff_not] at k
      exact k
    rw [e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨Nat.pos_of_mul_pos_right h1, Nat.pos_of_mul_pos_left h1⟩
      · exact i1 q hq
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun k => ?_, i2⟩
      obtain ⟨q, hq, k⟩ := List.mem_map.mp k
      exact (i3 q hq).2 k.symm
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact land_zero h2 (by rw [Nat.testBit_two_pow]; exact decide_eq_true rfl)
      · exact (i3 q hq).1
    · rw [num_cons, num_cons, ← add_assoc, ← add_assoc, ← put_eq, ← put_eq]; exact i4

/-! ### The degrees of the class -/
/-- the degrees with their weights and prices -/
def clsS : List (ℕ × ℕ) → ℕ → List Cl
  | [], _ => []
  | e :: l, W => ⟨e.1, e.2, (Nat.land W 65535 : ℕ) - 32768, (Nat.land (Nat.shiftRight W 16) 1099511627775 : ℕ) - 549755813888⟩ :: clsS l (Nat.shiftRight W 56)
def cfS (N : ℕ) : List (ℕ × ℕ) → ℕ → List CF
  | [], _ => []
  | e :: l, W => ⟨e.1, Nat.sub e.2 (dig 8 255 N e.1), Nat.land W 65535, Nat.mul (Nat.land (Nat.shiftRight W 16) 1099511627775) 10000000000⟩ :: cfS N l (Nat.shiftRight W 56)
theorem clsS_map : ∀ (ds : List (ℕ × ℕ)) (W : ℕ), (clsS ds W).map (fun e => (e.d, e.q)) = ds
  | [], _ => rfl
  | e :: l, W => by show (e.1, e.2) :: (clsS l _).map _ = _; rw [clsS_map l]
theorem ends_pos {a l h : ℤ} (ha : 0 ≤ a) (hl : l ≤ h) : ends a l h = a * l := min_eq_left (mul_le_mul_of_nonneg_left hl ha)
theorem ends_neg {a l h : ℤ} (ha : a ≤ 0) (hl : l ≤ h) : ends a l h = a * h := min_eq_right (mul_le_mul_of_nonpos_left hl ha)
theorem ps_ng (w : ℕ) : (ps w : ℤ) - ng w = ends ((w : ℤ) - 32768) piL piH := by
  unfold ps ng
  rw [brec, brec]
  have k : piL ≤ piH := by decide
  split_ifs with h <;> rw [ble_iff] at h
  · rw [ends_pos (by omega) k]
    show ((((w - 32768) * 4117748322795520 : ℕ) : ℤ)) - ((0 : ℕ) : ℤ) = _
    rw [Nat.cast_mul, Nat.cast_sub h]; simp [piL]
  · rw [ends_neg (by omega) k]
    show ((0 : ℕ) : ℤ) - (((32768 - w) * 4117748322926592 : ℕ) : ℤ) = _
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp [piH]; ring
theorem base_cons (a : Cl) (l : List Cl) : base (a :: l) = (a.q : ℤ) * (ends a.w piL piH - a.d * a.P * scl) + base l := by unfold base; rw [List.map_cons, List.sum_cons]
/-- the largest numbers of the family -/
def mds (ds : List Dg) : List (ℕ × ℕ) := ds.map fun e => (e.d, e.m)
/-- `X` for the numbers `f` -/
def xS (f : Dg → ℕ) : List Dg → ℕ → ℕ
  | [], _ => 0
  | e :: l, W => f e * (ps (Nat.land W 65535) + e.d * c39) + xS f l (Nat.shiftRight W 56)
/-- `Y` for the numbers `f` -/
def yS (f : Dg → ℕ) : List Dg → ℕ → ℕ
  | [], _ => 0
  | e :: l, W => f e * (ng (Nat.land W 65535) + e.d * (Nat.land (Nat.shiftRight W 16) 1099511627775 * 10000000000)) + yS f l (Nat.shiftRight W 56)
theorem xS_cons (f : Dg → ℕ) (e : Dg) (l : List Dg) (W : ℕ) : xS f (e :: l) W = f e * (ps (Nat.land W 65535) + e.d * c39) + xS f l (Nat.shiftRight W 56) := rfl
theorem yS_cons (f : Dg → ℕ) (e : Dg) (l : List Dg) (W : ℕ) : yS f (e :: l) W = f e * (ng (Nat.land W 65535) + e.d * (Nat.land (Nat.shiftRight W 16) 1099511627775 * 10000000000)) + yS f l (Nat.shiftRight W 56) := rfl
def eS (I N : ℕ) : List Dg → ℕ → ℕ
  | [], E => E
  | e :: l, E => eS I N l (Nat.land E (e.A + I * (b127 - dig 8 255 N e.d)))
theorem xy_base (f : Dg → ℕ) : ∀ (ds : List Dg) (W : ℕ), (xS f ds W : ℤ) - yS f ds W = base (clsS (ds.map fun e => (e.d, f e)) W)
  | [], W => rfl
  | e :: l, W => by
    have i := xy_base f l (Nat.shiftRight W 56)
    rw [List.map_cons]
    show _ = base (⟨e.d, f e, (Nat.land W 65535 : ℕ) - 32768, (Nat.land (Nat.shiftRight W 16) 1099511627775 : ℕ) - 549755813888⟩ :: clsS (l.map fun e => (e.d, f e)) (Nat.shiftRight W 56))
    rw [base_cons, ← ps_ng, ← i, xS_cons, yS_cons]
    generalize xS f l _ = b
    generalize yS f l _ = b'
    generalize Nat.land W 65535 = w
    generalize Nat.land (Nat.shiftRight W 16) 1099511627775 = P
    dsimp only
    push_cast
    unfold c39 scl
    push_cast
    ring
theorem lpC_ok {lo hi I N : ℕ} : ∀ {ds : List Dg} {W X Y E U V : ℕ} {K : List CF → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}, lpC lo hi I N ds W X Y E U V K = true →
    (∀ e ∈ mds ds, e.1 * lo ≤ 4117748322926592 ∧ 4117748322795520 ≤ e.1 * hi) ∧ K (cfS N (mds ds) W) (X + xS Dg.A ds W) (Y + yS Dg.A ds W) (eS I N ds E) (U + xS Dg.m ds W) (V + yS Dg.m ds W) = true
  | [], W, X, Y, E, U, V, K, h => ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | e :: l, W, X, Y, E, U, V, K, h => by
    have h : lC1 lo hi I N X Y E U V e.d e.m e.A (Nat.land W 65535) (Nat.mul (Nat.land (Nat.shiftRight W 16) 1099511627775) 10000000000)
      (fun c X Y E U V => lpC lo hi I N l (Nat.shiftRight W 56) X Y E U V fun l => K (c :: l)) = true := h
    unfold lC1 at h
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨h2, h⟩ := and2_iff.mp h
    unfold lC0 at h
    obtain ⟨i1, i2⟩ := lpC_ok h
    refine ⟨fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨ble_iff.mp h1, ble_iff.mp h2⟩
      · exact i1 q hq
    · rw [xS_cons, yS_cons, xS_cons, yS_cons, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
      exact i2
end Lines.Forbid
end
