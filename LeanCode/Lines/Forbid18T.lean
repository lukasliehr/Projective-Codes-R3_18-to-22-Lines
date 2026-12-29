import Lines.Forbid18T3

/-! # The cheaper form of the packed rows with rim layer gives the old one: rows and blocks

`blkT_ok` (`Lines/Forbid18T.lean`): a block that passes `blkT` (`Lines/Forbid18TK.lean`) passes `blkR` (`Lines/RimBlkK.lean`), for every table. -/

set_option linter.unusedVariables false
noncomputable section
namespace Lines.Forbid.G.Rt
open Lines.Forbid.G.Rr
open Lines.Forbid.V18 (one spr eN Vl)
open Tammes.FaceK (and2 force)
open Tammes.CertK.Blk (Bk Sd)
open Lines.Forbid.G.Pe (edQ edQ1)
local notation "dg" => dig 40 1099511627775

/-! ### The rim sides and the triangles with their lanes -/
theorem cd_lt {x y : ℕ} (hx : x < 64) (hy : y < 64) : cd x y (Nat.shiftRight x 1) (Nat.shiftRight y 1) < 4096 := by
  rw [shr, shr, pow_one, cd_eq]; exact code_lt hx hy
theorem tpI_ok {E : ℕ} (hE : E < 268435456) {K : ℕ → ℕ → ℕ → Bool} {K' : ℕ → ℕ → ℕ → ℕ → Bool} : ∀ {r W n Z Q P Y : ℕ}, Rel E n Z Q → tpI E K r W Z P Y = true →
    (∀ Z Q P Y, Rel E (n + r) Z Q → K Z P Y = true → K' Z Q P Y = true) → EqE E r W ∧ lpI K' r W Z Q P Y = true
  | 0, _, _, _, _, _, _, H, h, k => ⟨trivial, k _ _ _ _ H h⟩
  | r + 1, W, n, Z, Q, P, Y, H, h, k => by
    obtain ⟨h1, h⟩ := and2_iff.mp h
    have h1 := beq_iff.mp h1
    have c := cd_lt (l63 W) (l63 (Nat.shiftRight W 6))
    have e := tpI_ok hE (r := r) (n := n + 1) (H.cons c (l28 (Nat.shiftRight W 12)) (by rw [shl]; rfl)
      (show Nat.add Q (Nat.shiftLeft (Nat.add 268435456 (Nat.land (Nat.shiftRight W 40) 268435455)) (Nat.mul 40 (cd (Nat.land W 63) (Nat.land (Nat.shiftRight W 6) 63) (Nat.shiftRight (Nat.land W 63) 1) (Nat.shiftRight (Nat.land (Nat.shiftRight W 6) 63) 1)))) = _ by rw [shl, h1]; rfl))
      h fun Z Q P Y H => k Z Q P Y (by rwa [show n + (r + 1) = n + 1 + r by omega])
    exact ⟨⟨h1, e.1⟩, e.2⟩
theorem q3_ok {W E : ℕ} (hE : E < 268435456) (h : Nat.land (Nat.shiftRight W 124) 19342813113834066795298815 = q3 E) :
    Nat.land (Nat.shiftRight W 124) 268435455 = E ∧ Nat.land (Nat.shiftRight W 152) 268435455 = E ∧ Nat.land (Nat.shiftRight W 180) 268435455 = E := by
  have m (x : ℕ) : Nat.land x 19342813113834066795298815 = x % 19342813113834066795298816 := by
    have := Nat.and_two_pow_sub_one_eq_mod x 84
    norm_num at this
    exact this
  have a : W / 2 ^ 152 = W / 2 ^ 124 / 268435456 := by rw [Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 124 * 268435456 = 2 ^ 152 by norm_num]
  have b : W / 2 ^ 180 = W / 2 ^ 124 / 72057594037927936 := by rw [Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 124 * 72057594037927936 = 2 ^ 180 by norm_num]
  have c : q3 E = E + (E * 268435456 + E * 72057594037927936) := by unfold q3; rw [shl, shl]; rfl
  rw [mask28, mask28, mask28, shr W 124, shr W 152, shr W 180, a, b]
  rw [m, c, shr] at h
  generalize W / 2 ^ 124 = X at *
  have d := Nat.div_add_mod X 19342813113834066795298816
  rw [h] at d
  generalize X / 19342813113834066795298816 = q at d
  have i1 : X = E + 268435456 * (E + 268435456 * (E + 268435456 * q)) := by omega
  have l2 : X / 268435456 = E + 268435456 * (E + 268435456 * q) := by rw [i1, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hE, Nat.zero_add]
  have l3 : X / 72057594037927936 = E + 268435456 * q := by
    rw [show (72057594037927936 : ℕ) = 268435456 * 268435456 by norm_num, ← Nat.div_div_eq_div_mul, l2, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hE, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [i1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hE]
  · rw [l2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hE]
  · rw [l3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hE]
theorem tpJ_ok {B : Bk} {E V : ℕ} (hE : E < 268435456) {K : ℕ → ℕ → ℕ → Bool} {K' : ℕ → ℕ → ℕ → ℕ → Bool} : ∀ {r w W n C Z Q Y : ℕ}, Rel E n Z Q → tpJ B (nqB B E) (q3 E) V K r w W C Z Y = true →
    (∀ C Z Q Y, Rel E (n + 3 * r) Z Q → K C Z Y = true → K' C Z Q Y = true) → Pe.lpJ B V K' r w W C Z Q Y = true
  | 0, _, _, _, _, _, _, _, H, h, k => k _ _ _ _ H h
  | r + 1, w, W, n, C, Z, Q, Y, H, h, k => by
    obtain ⟨h0, h⟩ := and2_iff.mp h
    obtain ⟨e1, e2, e3⟩ := q3_ok hE (beq_iff.mp h0)
    obtain ⟨h1, h⟩ := and2_iff.mp h
    have x := l63 w
    have y := l63 (Nat.shiftRight w 6)
    have u := l63 (Nat.shiftRight w 12)
    have G := ((H.cons (cd_lt x y) (l28 (Nat.shiftRight W 40)) rfl rfl).cons (cd_lt y u) (l28 (Nat.shiftRight W 68)) rfl rfl).cons (cd_lt u x) (l28 (Nat.shiftRight W 96)) rfl rfl
    refine and2_iff.mpr ⟨?_, ?_⟩
    · rw [tT_eq] at h1
      have t : tl B (Nat.land W 1099511627775) (Nat.land (Nat.shiftRight V (Nat.mul 16 (Nat.shiftRight (Nat.land w 63) 1))) 65535) (Nat.land (Nat.shiftRight V (Nat.mul 16 (Nat.shiftRight (Nat.land (Nat.shiftRight w 6) 63) 1))) 65535)
          (Nat.land (Nat.shiftRight V (Nat.mul 16 (Nat.shiftRight (Nat.land (Nat.shiftRight w 12) 63) 1))) 65535) (Nat.land (Nat.shiftRight W 40) 268435455) (Nat.land (Nat.shiftRight W 68) 268435455) (Nat.land (Nat.shiftRight W 96) 268435455)
          (Nat.land (Nat.shiftRight W 124) 268435455) (Nat.land (Nat.shiftRight W 152) 268435455) (Nat.land (Nat.shiftRight W 180) 268435455) = true := by
        rw [e1, e2, e3]; exact h1
      exact t
    · refine tpJ_ok hE (r := r) (n := n + 1 + 1 + 1) ?_ h fun C Z Q Y H => k C Z Q Y (by rwa [show n + 3 * (r + 1) = n + 1 + 1 + 1 + 3 * r by omega])
      rw [e1, e2, e3]
      simp only [shl]
      have s (a b c d : ℕ) : Nat.add a (Nat.add b (Nat.add c d)) = a + b + c + d := by show a + (b + (c + d)) = _; ring
      rw [s, s]
      exact G

/-! ### The row -/
theorem rT4_ok {B : Bk} {fd : Vl} {pr : Rows.Sparse.Prices} {lo hi I : ℕ} {ds : List Dg} {r n np ns m z h0 E cw wd gd V Wp Ws Wr Wi wf C T Tq U k : ℕ} (hE : E < 268435456) (HT : Rel E k T Tq) (hk : k + m ≤ 1000)
    (h : rT4 B fd pr lo hi I ds r n np ns m z h0 E cw wd gd (nqB B E) V Wp Ws Wr Wi wf C T U = true) : rR4 B fd pr lo hi I ds r n np ns m z h0 E cw wd gd V Wp Ws Wr Wi wf C T Tq U = true := by
  unfold rT4 at h
  unfold rR4
  have he : EqE E m Wi := (tpI_ok (K' := fun _ _ _ _ => true) hE (Rel.zero E) h fun _ _ _ _ _ _ => rfl).1
  refine (tpI_ok hE (Rel.zero E) h fun R Rq P U' HR h => ?_).2
  simp only [force_eq] at h ⊢
  have HZ : Rel E (k + (0 + m)) (Nat.add T R) (Nat.add Tq Rq) := HT.add HR
  refine lpG_mono (fun D N h => ?_) h
  refine lpC_mono (fun l X Y F U1 V1 h => ?_) h
  refine lpQ_mono (fun S G t h => ?_) h
  refine lpR_mono (fun S G t h => ?_) h
  obtain ⟨h1, h⟩ := and2_iff.mp h
  obtain ⟨h2, h⟩ := and2_iff.mp h
  obtain ⟨h3, h⟩ := and2_iff.mp h
  obtain ⟨f1, f2⟩ := HZ.facts (by omega) hE (beq_iff.mp (and2_iff.mp h2).1)
  refine and2_iff.mpr ⟨h1, and2_iff.mpr ⟨h2, and2_iff.mpr ⟨f2, and2_iff.mpr ⟨h3, vR_mono (fun c w X0 h => ?_) h⟩⟩⟩⟩
  obtain ⟨h4, h⟩ := and2_iff.mp h
  obtain ⟨h5, h6⟩ := and2_iff.mp h
  have hD : Nat.shiftRight (Nat.add (Nat.shiftLeft h0 14) (Nat.sub 8192 z)) 14 = h0 := by
    rw [shr, shl]
    show (h0 * 2 ^ 14 + (8192 - z)) / 2 ^ 14 = h0
    omega
  exact and2_iff.mpr ⟨h4, and2_iff.mpr ⟨tp1_ok he (by rw [hD]; exact h5), tp2_ok f1 he he h6⟩⟩
theorem rT3_ok {B : Bk} {fd : Vl} {pr : Rows.Sparse.Prices} {lo hi I : ℕ} {ds : List Dg} {r n np ns m z h0 E cw wd gd Wm V Wp Ws Wr wf : ℕ} (hE : E < 268435456) (hr : r ≤ 80) (hm : m < 256)
    (h : rT3 B fd pr lo hi I ds r n np ns m z h0 E cw wd gd Wm V Wp Ws Wr wf = true) : rR3 B fd pr lo hi I ds r n np ns m z h0 E cw wd gd Wm V Wp Ws Wr wf = true := by
  unfold rT3 at h
  rw [force_eq] at h
  unfold rR3
  refine tpJ_ok hE (Rel.zero E) h fun C T Tq U HT h => ?_
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  exact and2_iff.mpr ⟨h1, rT4_ok hE HT (by omega) h2⟩
theorem rT2_ok {B : Bk} {fd : Vl} {pr : Rows.Sparse.Prices} {lo hi I : ℕ} {ds : List Dg} {e r n np ns m wd gd Wm V Wp Ws wf : ℕ} (hr : r ≤ 80) (hm : m < 256)
    (h : rT2 B fd pr lo hi I ds e r n np ns m wd gd Wm V Wp Ws wf = true) : rR2 B fd pr lo hi I ds e r n np ns m wd gd Wm V Wp Ws wf = true := by
  unfold rT2 at h
  rw [force_eq, force_eq] at h
  unfold rR2
  exact rT3_ok (l28 _) hr hm h
/-- **One row**: the cheaper test implies the old one. -/
theorem rowT_ok {B : Bk} {fd : Vl} {pr : Rows.Sparse.Prices} {lo hi I : ℕ} {ds : List Dg} {e w W : ℕ} (h : rowT B fd pr lo hi I ds e w W = true) : rowR B fd pr lo hi I ds e w W = true := by
  unfold rowT at h
  obtain ⟨h1, h⟩ := and2_iff.mp h
  obtain ⟨h2, h⟩ := and2_iff.mp h
  unfold rT0 rT1 at h
  unfold rowR rR0 rR1
  exact and2_iff.mpr ⟨h1, and2_iff.mpr ⟨h2, rT2_ok (ble_iff.mp h2) (by rw [mask255]; exact Nat.mod_lt _ (by decide)) h⟩⟩

/-! ### Blocks -/
theorem oneT_ok {B : Bk} {fd : Vl} {pr : Rows.Sparse.Prices} {lo hi I : ℕ} {ds : List Dg} {b E k w W : ℕ} (h : oneT B fd pr lo hi I ds b E k w W = true) : oneR B fd pr lo hi I ds b E k w W = true := by
  unfold oneT at h
  unfold oneR
  rw [brec] at h ⊢
  split_ifs at h ⊢
  · exact h
  · obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨h2, h⟩ := and2_iff.mp h
    refine and2_iff.mpr ⟨h1, ?_⟩
    unfold twoR
    rw [brec, if_neg fun e => by have a := beq_iff.mp e; have b := blt_iff.mp h2; omega]
    exact rowT_ok h
theorem rowsT_ok {B : Bk} {fd : Vl} {pr : Rows.Sparse.Prices} {lo hi I : ℕ} {ds : List Dg} {b E k PT : ℕ} : ∀ {Ws : List ℕ} {a : ℕ}, rowsT B fd pr lo hi I ds b E k PT Ws a = true → rowsR B fd pr lo hi I ds b E k PT Ws a = true
  | [], _, _ => rfl
  | W :: Ws, a, h => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    exact and2_iff.mpr ⟨oneT_ok h1, rowsT_ok h2⟩
/-- **A block**: the cheaper test implies the old one. -/
theorem blkT_ok {B : Bk} {tq : Tq} {fd : Vl} {pr : Rows.Sparse.Prices} {lo hi I : ℕ} {ds : List Dg} {b : ℕ} : ∀ {L : List ℕ}, blkT B tq fd pr lo hi I ds b L = true → blkR B tq fd pr lo hi I ds b L = true
  | [], h => Bool.noConfusion h
  | [_], h => Bool.noConfusion h
  | [_, _], h => Bool.noConfusion h
  | _ :: _ :: _ :: _, h => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    exact and2_iff.mpr ⟨h1, rowsT_ok h2⟩
end Lines.Forbid.G.Rt
end
#print axioms Lines.Forbid.G.Rt.blkT_ok
