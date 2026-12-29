import Lines.ForbidHK
import Lines.ForbidG7

/-! # Rows with different slopes: the triangles and the edges -/

noncomputable section
open Finset
namespace Lines.Forbid.G.Pe
open Tammes.CertK.Blk (Bk Sd)
open Tammes.CertK
local notation "dg" => dig 40 1099511627775

/-! ### One triangle -/
theorem tileH {B : Bk} (hB : TabS B) {m v1 v2 v3 x1 x2 x3 n1 q1 n2 q2 n3 q3 : ℕ} (hn1 : n1 < 16384) (hq1 : q1 < 16384) (hn2 : n2 < 16384) (hq2 : q2 < 16384) (hn3 : n3 < 16384) (hq3 : q3 < 16384)
    (l1 : x1 < 16384) (l2 : x2 < 16384) (l3 : x3 < 16384)
    (h : okT (blT B) m ((uR v1 x1 (blT B).a + nR n1 q1 (blT B).a) + ((uR v2 x2 (blT B).b + nR n2 q2 (blT B).b) + (uR v3 x3 (blT B).c + nR n3 q3 (blT B).c))) = true) :
    0 < m ∧ ∀ {k : ℤ}, (m : ℤ) = k + 17179869184 → tileOK [B] (sG v1 x1 n1 q1) (sG v2 x2 n2 q2) (sG v3 x3 n3 q3) k = true := by
  have L := ((uR_lin hB.a v1 x1 rfl).add (nR_lin hB.a n1 q1 rfl)).add (((uR_lin hB.b v2 x2 rfl).add (nR_lin hB.b n2 q2 rfl)).add ((uR_lin hB.c v3 x3 rfl).add (nR_lin hB.c n3 q3 rfl)))
  have t := okT_ok hB L h
  rw [← uR_sR _ _ _ _ _ _ rfl rfl, ← uR_sR _ _ _ _ _ _ rfl rfl, ← uR_sR _ _ _ _ _ _ rfl rfl, ← aR_x _ _ _ _ _ rfl, ← aR_x _ _ _ _ _ rfl, ← aR_x _ _ _ _ _ rfl] at t
  have t := tR1_ok t
  refine ⟨fin_big t, fun hk => ?_⟩
  rw [sR_eq, sR_eq, sR_eq, aR_eq, aR_eq, aR_eq, ← sG_eq, ← sG_eq, ← sG_eq] at t
  have sm {v x n q : ℕ} (hx : x < 16384) (hn : n < 16384) (hq : q < 16384) : small (sG v x n q) = true := by rw [sG_eq]; exact small_sN (by omega) (by omega) hn hq
  exact fin_ok (sm l1 hn1 hq1) (sm l2 hn2 hq2) (sm l3 hn3 hq3) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t hk

/-! ### The triangles of a row -/
/-- a triangle as in `trN`, and the slopes and curvatures of its sides -/
abbrev Tr8 := Tr5 × ℕ × ℕ × ℕ
def trJ : ℕ → ℕ → ℕ → List Tr8
  | 0, _, _ => []
  | r + 1, w, W => (((w % 64, Nat.shiftRight w 6 % 64, Nat.shiftRight w 12 % 64), Nat.land W 1099511627775, Nat.land (Nat.shiftRight W 40) 268435455, Nat.land (Nat.shiftRight W 68) 268435455, Nat.land (Nat.shiftRight W 96) 268435455),
      Nat.land (Nat.shiftRight W 124) 268435455, Nat.land (Nat.shiftRight W 152) 268435455, Nat.land (Nat.shiftRight W 180) 268435455) ::
      trJ r (Nat.shiftRight w 18) (Nat.shiftRight W 208)
/-- the slopes and curvatures at the place of the charges -/
def slp (t : Tr8) : Tr5 := (t.1.1, 0, t.2)
theorem trJ_faces : ∀ r w W : ℕ, (trJ r w W).map (fun t => t.1.1) = facesK r w
  | 0, _, _ => rfl
  | r + 1, w, W => by
    have e : facesK (r + 1) w = (w % 64, Nat.shiftRight w 6 % 64, Nat.shiftRight w 12 % 64) :: facesK r (Nat.shiftRight w 18) := rfl
    rw [e, ← trJ_faces r _ (Nat.shiftRight W 208)]; rfl
theorem trJ_len : ∀ r w W : ℕ, (trJ r w W).length = r
  | 0, _, _ => rfl
  | r + 1, w, W => by show (trJ r _ _).length + 1 = _; rw [trJ_len r]
theorem trJ_lt : ∀ {r w W : ℕ}, ∀ t ∈ trJ r w W, (t.1.2.2.1 < 268435456 ∧ t.1.2.2.2.1 < 268435456 ∧ t.1.2.2.2.2 < 268435456) ∧ t.2.1 < 268435456 ∧ t.2.2.1 < 268435456 ∧ t.2.2.2 < 268435456
  | 0, _, _, _, h => absurd h List.not_mem_nil
  | r + 1, w, W, t, h => by
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [mask28] <;> exact Nat.mod_lt _ (by decide)
    · exact trJ_lt t h
/-- the test of a triangle -/
def TileJ (B : Bk) (V : ℕ) (t : Tr8) : Prop :=
  tileOK [B] (sG (dig 16 65535 V (t.1.1.1 / 2) + dig 16 65535 V (t.1.1.2.1 / 2) + t.1.2.2.1 / 16384) (t.1.2.2.1 % 16384) (t.2.1 % 16384) (t.2.1 / 16384))
    (sG (dig 16 65535 V (t.1.1.2.1 / 2) + dig 16 65535 V (t.1.1.2.2 / 2) + t.1.2.2.2.1 / 16384) (t.1.2.2.2.1 % 16384) (t.2.2.1 % 16384) (t.2.2.1 / 16384))
    (sG (dig 16 65535 V (t.1.1.2.2 / 2) + dig 16 65535 V (t.1.1.1 / 2) + t.1.2.2.2.2 / 16384) (t.1.2.2.2.2 % 16384) (t.2.2.2 % 16384) (t.2.2.2 / 16384)) ((t.1.2.1 : ℤ) - 17179869184) = true
theorem lJ1_ok {B : Bk} (hB : TabS B) {V x y u W C Z Q Y : ℕ} {K : ℕ → ℕ → ℕ → ℕ → Bool} (h : lJ1 (blT B) V x y u W C Z Q Y K = true) :
    TileJ B V (((x, y, u), Nat.land W 1099511627775, Nat.land (Nat.shiftRight W 40) 268435455, Nat.land (Nat.shiftRight W 68) 268435455, Nat.land (Nat.shiftRight W 96) 268435455),
      Nat.land (Nat.shiftRight W 124) 268435455, Nat.land (Nat.shiftRight W 152) 268435455, Nat.land (Nat.shiftRight W 180) 268435455) ∧
      K (C + (2 ^ (8 * (x / 2)) + (2 ^ (8 * (y / 2)) + 2 ^ (8 * (u / 2)))))
        (Z + ((268435456 + Nat.land (Nat.shiftRight W 40) 268435455) * 2 ^ (40 * code x y) + ((268435456 + Nat.land (Nat.shiftRight W 68) 268435455) * 2 ^ (40 * code y u) + (268435456 + Nat.land (Nat.shiftRight W 96) 268435455) * 2 ^ (40 * code u x))))
        (Q + ((268435456 + Nat.land (Nat.shiftRight W 124) 268435455) * 2 ^ (40 * code x y) + ((268435456 + Nat.land (Nat.shiftRight W 152) 268435455) * 2 ^ (40 * code y u) + (268435456 + Nat.land (Nat.shiftRight W 180) 268435455) * 2 ^ (40 * code u x))))
        (Y + Nat.land W 1099511627775) = true := by
  unfold lJ1 lJ2 at h
  rw [shr x 1, shr y 1, shr u 1, pow_one, cd_eq, cd_eq, cd_eq] at h
  have b (j : ℕ) : Nat.land (Nat.shiftRight W j) 268435455 < 268435456 := by rw [mask28]; exact Nat.mod_lt _ (by decide)
  have b1 := b 124
  have b2 := b 152
  have b3 := b 180
  generalize Nat.land W 1099511627775 = m at *
  generalize Nat.land (Nat.shiftRight W 40) 268435455 = D1 at *
  generalize Nat.land (Nat.shiftRight W 68) 268435455 = D2 at *
  generalize Nat.land (Nat.shiftRight W 96) 268435455 = D3 at *
  generalize Nat.land (Nat.shiftRight W 124) 268435455 = E1 at *
  generalize Nat.land (Nat.shiftRight W 152) 268435455 = E2 at *
  generalize Nat.land (Nat.shiftRight W 180) 268435455 = E3 at *
  unfold lJ3 at h
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  unfold uH at h1
  rw [shr D1 14, shr D2 14, shr D3 14, shr E1 14, shr E2 14, shr E3 14, mask14, mask14, mask14, mask14, mask14, mask14] at h1
  have h1 : okT (blT B) m ((uR (dig 16 65535 V (x / 2) + dig 16 65535 V (y / 2) + D1 / 16384) (D1 % 16384) (blT B).a + nR (E1 % 16384) (E1 / 16384) (blT B).a) +
    ((uR (dig 16 65535 V (y / 2) + dig 16 65535 V (u / 2) + D2 / 16384) (D2 % 16384) (blT B).b + nR (E2 % 16384) (E2 / 16384) (blT B).b) +
    (uR (dig 16 65535 V (u / 2) + dig 16 65535 V (x / 2) + D3 / 16384) (D3 % 16384) (blT B).c + nR (E3 % 16384) (E3 / 16384) (blT B).c))) = true := h1
  have md (a : ℕ) : a % 16384 < 16384 := Nat.mod_lt _ (by decide)
  refine ⟨(tileH hB (md _) (by omega) (md _) (by omega) (md _) (by omega) (md _) (md _) (md _) h1).2 (by dsimp only; ring), ?_⟩
  rw [p256, p256, p256, shl, shl, shl, shl, shl, shl] at h2
  exact h2
theorem lpJ_ok {B : Bk} (hB : TabS B) {V : ℕ} {K : ℕ → ℕ → ℕ → ℕ → Bool} : ∀ {r w W C Z Q Y : ℕ}, lpJ (blT B) V K r w W C Z Q Y = true →
    (∀ t ∈ trJ r w W, TileJ B V t) ∧
    K (C + num 8 cv (fun _ => 1) (crns (facesK r w))) (Z + num 40 Prod.fst lnV (((trJ r w W).map Prod.fst).flatMap sdT5)) (Q + num 40 Prod.fst lnV (((trJ r w W).map slp).flatMap sdT5))
      (Y + ((trJ r w W).map fun t => t.1.2.1).sum) = true
  | 0, w, W, C, Z, Q, Y, h => ⟨fun _ h => absurd h List.not_mem_nil, h⟩
  | r + 1, w, W, C, Z, Q, Y, h => by
    have h : lJ1 (blT B) V (Nat.land w 63) (Nat.land (Nat.shiftRight w 6) 63) (Nat.land (Nat.shiftRight w 12) 63) W C Z Q Y (lpJ (blT B) V K r (Nat.shiftRight w 18) (Nat.shiftRight W 208)) = true := h
    rw [mask63, mask63, mask63] at h
    have e : facesK (r + 1) w = (w % 64, Nat.shiftRight w 6 % 64, Nat.shiftRight w 12 % 64) :: facesK r (Nat.shiftRight w 18) := rfl
    have e' : trJ (r + 1) w W = (((w % 64, Nat.shiftRight w 6 % 64, Nat.shiftRight w 12 % 64), Nat.land W 1099511627775, Nat.land (Nat.shiftRight W 40) 268435455, Nat.land (Nat.shiftRight W 68) 268435455, Nat.land (Nat.shiftRight W 96) 268435455),
      Nat.land (Nat.shiftRight W 124) 268435455, Nat.land (Nat.shiftRight W 152) 268435455, Nat.land (Nat.shiftRight W 180) 268435455) :: trJ r (Nat.shiftRight w 18) (Nat.shiftRight W 208) := rfl
    rw [e, e']
    generalize w % 64 = x at *
    generalize Nat.shiftRight w 6 % 64 = y at *
    generalize Nat.shiftRight w 12 % 64 = u at *
    obtain ⟨h1, h⟩ := lJ1_ok hB h
    obtain ⟨i1, i2⟩ := lpJ_ok hB h
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact h1
      · exact i1 t ht
    · rw [crns_cons, List.map_cons, List.map_cons, List.flatMap_cons, List.flatMap_cons, num_cons, num_cons, num_cons, List.map_cons, List.sum_cons, num_append, num_append]
      have g (m a b c : ℕ) : sdT5 ((x, y, u), m, a, b, c) = [(code x y, a), (code y u, b), (code u x, c)] := rfl
      have g' (t : Tr5) (a b c : ℕ) : slp (t, a, b, c) = (t.1, 0, a, b, c) := rfl
      rw [g']
      dsimp only
      rw [g, g, num_cons, num_cons, num_cons, num_nil, num_cons, num_cons, num_cons, num_nil]
      have c (x y u : ℕ) : cv (x, y, u) = x / 2 := rfl
      have v (a b : ℕ) : lnV (a, b) = 268435456 + b := rfl
      rw [c, c, c]
      simp only [v]
      have t {a b c d a' b' c' d' : ℕ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') (h : K a' b' c' d' = true) : K a b c d = true := by subst h1; subst h2; subst h3; subst h4; exact h
      exact t (by ring) (by ring) (by ring) (by ring) i2

/-! ### The edges -/
/-- the lanes `Q` of the slopes and curvatures: the darts of an edge agree -/
theorem edQ_ok {Q c : ℕ} (hc : c < 268435456) (hQ : ∀ k, dg Q k < 536870912) (t : edQ Q c = true) {k : ℕ} (hk : ev k = true) :
    dg Q k % 268435456 + c * on (dg Q (k ^^^ 65)) = dg Q (k ^^^ 65) % 268435456 + c * on (dg Q k) := by
  have t1 := beq_iff.mp t
  have T : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
  have pl (E j : ℕ) : dg (pre E) j ≤ 1 := by rw [pre_dg]; cases ev j; exacts [Nat.zero_le _, on_le _]
  have ml (j : ℕ) : dg Ml j = bif ev j then 268435455 else 0 := by unfold Ml; exact mulJ (by norm_num) j
  have d (E O : ℕ) : dg (Nat.add (Nat.land E Ml) (Nat.mul (pre O) c)) k = dg E k % 268435456 + c * on (dg O k) := by
    have m (j : ℕ) : dg (Nat.mul (pre O) c) j = c * dg (pre O) j := by
      rw [show Nat.mul (pre O) c = c * pre O from Nat.mul_comm _ _]; exact dg_mul (fun i => by have := Nat.mul_le_mul_left c (pl O i); rw [T]; omega) j
    have a : ∀ j, dg (Nat.land E Ml) j + dg (Nat.mul (pre O) c) j < 2 ^ 40 := fun j => by
      have b1 : dg (Nat.land E Ml) j ≤ 268435455 := by rw [dg_land, ml]; refine (le_r _ _).trans ?_; cases ev j; exacts [Nat.zero_le _, le_rfl]
      have b2 := Nat.mul_le_mul_left c (pl O j)
      rw [m, T]; omega
    have e : Nat.add (Nat.land E Ml) (Nat.mul (pre O) c) = Nat.land E Ml + Nat.mul (pre O) c := rfl
    rw [e, dg_add a, m, dg_land, ml, pre_dg, hk, cond_true, cond_true, mask28]
  have t := congrArg (fun X => dg X k) t1
  have o : dg (opp Q) k = dg Q (k ^^^ 65) := by rw [opp_dg, hk, cond_true, Nat.mod_eq_of_lt (hQ _)]
  rwa [d, d, o] at t
end Lines.Forbid.G.Pe
end
#print axioms Lines.Forbid.G.Pe.lpJ_ok
#print axioms Lines.Forbid.G.Pe.edQ_ok
