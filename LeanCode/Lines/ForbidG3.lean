import Lines.ForbidG2

/-! # The cheaper rows: the loop over the triangles -/

noncomputable section
open Finset
namespace Lines.Forbid.G
open Tammes.CertK.Blk (Bk Sd)

/-- a triangle of the row: labels, bound, the data of its three sides -/
abbrev Tr5 := (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ
def trN : ℕ → ℕ → ℕ → List Tr5
  | 0, _, _ => []
  | r + 1, w, W => ((w % 64, Nat.shiftRight w 6 % 64, Nat.shiftRight w 12 % 64), Nat.land W 1099511627775, Nat.land (Nat.shiftRight W 40) 268435455, Nat.land (Nat.shiftRight W 68) 268435455, Nat.land (Nat.shiftRight W 96) 268435455) ::
      trN r (Nat.shiftRight w 18) (Nat.shiftRight W 124)
/-- the sides with their data -/
def sdT5 (t : Tr5) : List (ℕ × ℕ) := [(code t.1.1 t.1.2.1, t.2.2.1), (code t.1.2.1 t.1.2.2, t.2.2.2.1), (code t.1.2.2 t.1.1, t.2.2.2.2)]
theorem trN_faces : ∀ r w W : ℕ, (trN r w W).map (fun t => t.1) = facesK r w
  | 0, _, _ => rfl
  | r + 1, w, W => by
    have e : facesK (r + 1) w = (w % 64, Nat.shiftRight w 6 % 64, Nat.shiftRight w 12 % 64) :: facesK r (Nat.shiftRight w 18) := rfl
    rw [e, ← trN_faces r _ (Nat.shiftRight W 124)]; rfl
theorem trN_codes : ∀ l : List Tr5, (l.flatMap sdT5).map Prod.fst = codes (l.map fun t => t.1)
  | [] => rfl
  | t :: l => by rw [List.flatMap_cons, List.map_append, trN_codes l, List.map_cons, codes_cons]; rfl
theorem mask28 (x : ℕ) : Nat.land x 268435455 = x % 268435456 := Nat.and_two_pow_sub_one_eq_mod x 28
theorem trN_lt : ∀ {r w W : ℕ}, ∀ t ∈ trN r w W, t.2.2.1 < 268435456 ∧ t.2.2.2.1 < 268435456 ∧ t.2.2.2.2 < 268435456
  | 0, _, _, _, h => absurd h List.not_mem_nil
  | r + 1, w, W, t, h => by
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> rw [mask28] <;> exact Nat.mod_lt _ (by decide)
    · exact trN_lt t h
/-- the test of a triangle -/
def TileT (B : Bk) (V n q : ℕ) (t : Tr5) : Prop :=
  tileOK [B] (sG (dig 16 65535 V (t.1.1 / 2) + dig 16 65535 V (t.1.2.1 / 2) + t.2.2.1 / 16384) (t.2.2.1 % 16384) n q)
    (sG (dig 16 65535 V (t.1.2.1 / 2) + dig 16 65535 V (t.1.2.2 / 2) + t.2.2.2.1 / 16384) (t.2.2.2.1 % 16384) n q)
    (sG (dig 16 65535 V (t.1.2.2 / 2) + dig 16 65535 V (t.1.1 / 2) + t.2.2.2.2 / 16384) (t.2.2.2.2 % 16384) n q) ((t.2.1 : ℤ) - 17179869184) = true
theorem p256 (a : ℕ) : Nat.pow 256 a = 2 ^ (8 * a) := by show 256 ^ a = _; rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
theorem lH1_ok {B : Bk} (hB : TabS B) {n q : ℕ} (hn : n < 16384) (hq : q < 16384) {V x y u W C Z Y : ℕ} {K : ℕ → ℕ → ℕ → Bool} (h : lH1 (blT B) (nQ (blT B) n q) V x y u W C Z Y K = true) :
    TileT B V n q ((x, y, u), Nat.land W 1099511627775, Nat.land (Nat.shiftRight W 40) 268435455, Nat.land (Nat.shiftRight W 68) 268435455, Nat.land (Nat.shiftRight W 96) 268435455) ∧
      K (C + (2 ^ (8 * (x / 2)) + (2 ^ (8 * (y / 2)) + 2 ^ (8 * (u / 2)))))
        (Z + ((268435456 + Nat.land (Nat.shiftRight W 40) 268435455) * 2 ^ (40 * code x y) + ((268435456 + Nat.land (Nat.shiftRight W 68) 268435455) * 2 ^ (40 * code y u) + (268435456 + Nat.land (Nat.shiftRight W 96) 268435455) * 2 ^ (40 * code u x))))
        (Y + Nat.land W 1099511627775) = true := by
  unfold lH1 lH2 at h
  rw [shr x 1, shr y 1, shr u 1, pow_one, cd_eq, cd_eq, cd_eq] at h
  generalize Nat.land W 1099511627775 = m at *
  generalize Nat.land (Nat.shiftRight W 40) 268435455 = D1 at *
  generalize Nat.land (Nat.shiftRight W 68) 268435455 = D2 at *
  generalize Nat.land (Nat.shiftRight W 96) 268435455 = D3 at *
  unfold lH3 at h
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  rw [shr D1 14, shr D2 14, shr D3 14, mask14, mask14, mask14] at h1
  have h1 : okT (blT B) m (nQ (blT B) n q + (uR (dig 16 65535 V (x / 2) + dig 16 65535 V (y / 2) + D1 / 16384) (D1 % 16384) (blT B).a + (uR (dig 16 65535 V (y / 2) + dig 16 65535 V (u / 2) + D2 / 16384) (D2 % 16384) (blT B).b +
    uR (dig 16 65535 V (u / 2) + dig 16 65535 V (x / 2) + D3 / 16384) (D3 % 16384) (blT B).c))) = true := h1
  refine ⟨(tileG hB hn hq (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h1).2 (by dsimp only; ring), ?_⟩
  rw [p256, p256, p256, shl, shl, shl] at h2
  exact h2
/-- the lane of a side -/
def lnV (s : ℕ × ℕ) : ℕ := 268435456 + s.2
theorem lpH_ok {B : Bk} (hB : TabS B) {n q : ℕ} (hn : n < 16384) (hq : q < 16384) {V : ℕ} {K : ℕ → ℕ → ℕ → Bool} : ∀ {r w W C Z Y : ℕ}, lpH (blT B) (nQ (blT B) n q) V K r w W C Z Y = true →
    (∀ t ∈ trN r w W, TileT B V n q t) ∧
    K (C + num 8 cv (fun _ => 1) (crns (facesK r w))) (Z + num 40 Prod.fst lnV ((trN r w W).flatMap sdT5)) (Y + ((trN r w W).map fun t => t.2.1).sum) = true
  | 0, w, W, C, Z, Y, h => ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | r + 1, w, W, C, Z, Y, h => by
    have h : lH1 (blT B) (nQ (blT B) n q) V (Nat.land w 63) (Nat.land (Nat.shiftRight w 6) 63) (Nat.land (Nat.shiftRight w 12) 63) W C Z Y (lpH (blT B) (nQ (blT B) n q) V K r (Nat.shiftRight w 18) (Nat.shiftRight W 124)) = true := h
    rw [mask63, mask63, mask63] at h
    have e : facesK (r + 1) w = (w % 64, Nat.shiftRight w 6 % 64, Nat.shiftRight w 12 % 64) :: facesK r (Nat.shiftRight w 18) := rfl
    have e' : trN (r + 1) w W = ((w % 64, Nat.shiftRight w 6 % 64, Nat.shiftRight w 12 % 64), Nat.land W 1099511627775, Nat.land (Nat.shiftRight W 40) 268435455, Nat.land (Nat.shiftRight W 68) 268435455,
      Nat.land (Nat.shiftRight W 96) 268435455) :: trN r (Nat.shiftRight w 18) (Nat.shiftRight W 124) := rfl
    rw [e, e']
    generalize w % 64 = x at *
    generalize Nat.shiftRight w 6 % 64 = y at *
    generalize Nat.shiftRight w 12 % 64 = u at *
    obtain ⟨h1, h⟩ := lH1_ok hB hn hq h
    obtain ⟨i1, i2⟩ := lpH_ok hB hn hq h
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact h1
      · exact i1 t ht
    · rw [crns_cons, List.flatMap_cons, num_cons, num_cons, num_cons, List.map_cons, List.sum_cons, num_append]
      have g (m a b c : ℕ) : sdT5 ((x, y, u), m, a, b, c) = [(code x y, a), (code y u, b), (code u x, c)] := rfl
      rw [g, num_cons, num_cons, num_cons, num_nil]
      have c (x y u : ℕ) : cv (x, y, u) = x / 2 := rfl
      have v (a b : ℕ) : lnV (a, b) = 268435456 + b := rfl
      dsimp only
      rw [c, c, c]
      simp only [v]
      have t {a b c a' b' c' : ℕ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h : K a' b' c' = true) : K a b c = true := by subst h1; subst h2; subst h3; exact h
      exact t (by ring) (by ring) (by ring) i2
end Lines.Forbid.G
end
#print axioms Lines.Forbid.G.lpH_ok
