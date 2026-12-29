import Lines.Forbid18T2

/-! # The cheaper form of the packed rows with rim layer gives the old one: lanes and loops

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

/-! ### The lanes of the slopes -/
/-- `Tq` has the value `E` in the lanes of `T` -/
def Rel (E n T Tq : ℕ) : Prop := ∃ l : List (ℕ × ℕ), (∀ e ∈ l, e.1 < 4096 ∧ e.2 < 268435456) ∧ l.length ≤ n ∧ T = num 40 Prod.fst lnV l ∧ Tq = num 40 Prod.fst lnV (l.map fun e => (e.1, E))
theorem Rel.zero (E : ℕ) : Rel E 0 0 0 := ⟨[], fun _ h => absurd h List.not_mem_nil, le_refl _, rfl, rfl⟩
theorem Rel.cons {E n T Tq c d T' Tq' : ℕ} (H : Rel E n T Tq) (hc : c < 4096) (hd : d < 268435456) (h1 : T' = T + (268435456 + d) * 2 ^ (40 * c)) (h2 : Tq' = Tq + (268435456 + E) * 2 ^ (40 * c)) : Rel E (n + 1) T' Tq' := by
  obtain ⟨l, a, b, e1, e2⟩ := H
  refine ⟨(c, d) :: l, fun e he => ?_, Nat.succ_le_succ b, ?_, ?_⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hc, hd⟩
    · exact a e he
  · rw [num_cons, h1, e1, Nat.add_comm]; rfl
  · rw [List.map_cons, num_cons, h2, e2, Nat.add_comm]; rfl
theorem Rel.add {E n m T Tq R Rq : ℕ} (H : Rel E n T Tq) (G : Rel E m R Rq) : Rel E (n + m) (T + R) (Tq + Rq) := by
  obtain ⟨l, a, b, e1, e2⟩ := H
  obtain ⟨l', a', b', e1', e2'⟩ := G
  refine ⟨l ++ l', fun e he => ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact a e he
    · exact a' e he
  · rw [List.length_append]; omega
  · rw [num_append, e1, e1']
  · rw [List.map_append, num_append, e2, e2']
theorem low29 {Z : ℕ} (hZ : Z < 2 ^ (40 * 4096)) (t0 : Nat.land Z Mt = 0) (k : ℕ) : dg Z k < 536870912 := by
  have z0 : Nat.land (dg Z k) (dg Mt k) = 0 := by rw [← dg_land, t0, dg_eq, Nat.zero_div, Nat.zero_mod]
  have b (i : ℕ) (h : (dg Mt k).testBit i = true) : (dg Z k).testBit i = false := by
    have e : (dg Z k &&& dg Mt k).testBit i = false := by rw [show dg Z k &&& dg Mt k = 0 from z0, Nat.zero_testBit]
    rw [Nat.testBit_and, h, Bool.and_true] at e
    exact e
  have T : (2 : ℕ) ^ 29 = 536870912 := by norm_num
  have f : (1099511627775 : ℕ) = 2 ^ 40 - 1 := by norm_num
  rcases Nat.lt_or_ge k 4096 with hk | hk
  · rw [← T]
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rcases Nat.lt_or_ge i 40 with h40 | h40
    · refine b i ?_
      rw [Mt_dg hk]
      cases Nat.beq (k / 128) (k % 64 / 2)
      · rw [cond_false]
        have c : ∀ i < 40, 29 ≤ i → Nat.testBit 1098974756864 i = true := by decide
        exact c i h40 hi
      · rw [cond_true, f, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h40
    · rw [dg_bit, decide_eq_false (Nat.not_lt.mpr h40), Bool.false_and]
  · rw [dg_zero hZ hk]; norm_num
theorem dg_inj {A C : ℕ} (h : ∀ k, dg A k = dg C k) : A = C := Nat.eq_of_testBit_eq fun i => by
  have := congrArg (fun x => x.testBit (i % 40)) (h (i / 40))
  rwa [dg_bit, dg_bit, decide_eq_true (Nat.mod_lt i (by norm_num : 0 < 40)), Bool.true_and, Bool.true_and, Nat.div_add_mod] at this
/-- all lanes of `X` are empty or have the value `E` -/
theorem lanE {X E : ℕ} (hE : E < 268435456) (h : ∀ k, dg X k = 0 ∨ dg X k = 268435456 + E) : Nat.land X Ml = E * pre X := by
  have ml (j : ℕ) : dg Ml j = bif ev j then 268435455 else 0 := by unfold Ml; exact mulJ (by norm_num) j
  have o : on (268435456 + E) = 1 := by unfold G.on; omega
  have p (k : ℕ) : dg (pre X) k ≤ 1 := by
    rw [pre_dg]; cases ev k
    · exact Nat.zero_le _
    · rw [cond_true]; unfold G.on; omega
  refine dg_inj fun k => ?_
  rw [dg_land, ml, dg_mul fun j => lt_of_le_of_lt (Nat.mul_le_mul_left E (p j)) (by rw [show (2 : ℕ) ^ 40 = 1099511627776 by norm_num]; omega), pre_dg]
  cases ev k
  · rw [cond_false, cond_false, l_zero, Nat.mul_zero]
  · rw [cond_true, cond_true, mask28]
    rcases h k with e | e
    · rw [e, on0, Nat.zero_mod, Nat.mul_zero]
    · rw [e, o, Nat.mul_one]; omega
theorem Rel.facts {E n Z Q : ℕ} (H : Rel E n Z Q) (hn : n ≤ 1000) (hE : E < 268435456) (t0 : Nat.land Z Mt = 0) :
    (∀ c, dg Z c ≠ 0 → Nat.land (dg Q c) 268435455 = E) ∧ edQ Q E = true := by
  obtain ⟨l, a, b, e1, e2⟩ := H
  have b := b.trans hn
  have hZ : Z < 2 ^ (40 * 4096) := e1 ▸ long_lt a b
  have nd : (l.map Prod.fst).Nodup := (sides_ok fun k => by rw [← long_dg (fun e he => (a e he).2) b, ← e1]; exact low29 hZ t0 k).1
  have LZ : Ln Z l := e1 ▸ ln_of a b nd
  have mf : (l.map fun e => (e.1, E)).map Prod.fst = l.map Prod.fst := by rw [List.map_map]; rfl
  have LQ : Ln Q (l.map fun e => (e.1, E)) := e2 ▸ ln_of (fun e he => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact ⟨(a f hf).1, hE⟩) (by rw [List.length_map]; exact b) (by rw [mf]; exact nd)
  have q (k : ℕ) : dg Q k = 0 ∨ dg Q k = 268435456 + E := by
    by_cases h : k ∈ (l.map fun e => (e.1, E)).map Prod.fst
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact Or.inr (LQ.val he)
    · exact Or.inl (LQ.out h)
  refine ⟨fun c hc => ?_, ?_⟩
  · have h := LZ.ne.mp hc
    rw [← mf] at h
    rcases q c with e | e
    · exact absurd e (LQ.ne.mpr h)
    · rw [e, mask28]; omega
  · have o (k : ℕ) : dg (opp Q) k = 0 ∨ dg (opp Q) k = 268435456 + E := by
      rw [opp_dg]
      cases ev k
      · exact Or.inl rfl
      · rw [cond_true]
        rcases q (k ^^^ 65) with e | e
        · exact Or.inl (by rw [e])
        · exact Or.inr (by rw [e]; omega)
    unfold edQ edQ1
    refine beq_iff.mpr ?_
    show Nat.land Q Ml + pre (opp Q) * E = Nat.land (opp Q) Ml + pre Q * E
    rw [lanE hE q, lanE hE o]; ring

/-! ### The loops -/
theorem lpG_mono {C : ℕ} {K K' : ℕ → ℕ → Bool} (k : ∀ D N, K D N = true → K' D N = true) : ∀ {r W V D N : ℕ}, lpG C r W V D N K = true → lpG C r W V D N K' = true
  | 0, _, _, _, _, h => k _ _ h
  | r + 1, W, V, D, N, h => by
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨h2, h⟩ := and2_iff.mp h
    exact and2_iff.mpr ⟨h1, and2_iff.mpr ⟨h2, lpG_mono k h⟩⟩
theorem lpC_mono {lo hi I N : ℕ} : ∀ {ds : List Dg} {K K' : List CF → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (_ : ∀ l X Y E U V, K l X Y E U V = true → K' l X Y E U V = true) {W X Y E U V : ℕ},
    lpC lo hi I N ds W X Y E U V K = true → lpC lo hi I N ds W X Y E U V K' = true
  | [], _, _, k, _, _, _, _, _, _, h => k _ _ _ _ _ _ h
  | e :: ds, _, _, k, W, X, Y, E, U, V, h => by
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨h2, h⟩ := and2_iff.mp h
    exact and2_iff.mpr ⟨h1, and2_iff.mpr ⟨h2, lpC_mono (fun l => k (_ :: l)) h⟩⟩
theorem lpP_mono {m x : ℕ} {K K' : ℕ → Bool} (k : ∀ S, K S = true → K' S = true) : ∀ {r W a S : ℕ}, lpP m x r W a S K = true → lpP m x r W a S K' = true
  | 0, _, _, _, h => by
    obtain ⟨h1, h⟩ := and2_iff.mp h
    exact and2_iff.mpr ⟨h1, k _ h⟩
  | r + 1, W, a, S, h => lpP_mono (r := r) k h
theorem lpQ_mono {pa : ℕ → ℕ} {K K' : ℕ → ℕ → ℕ → Bool} (k : ∀ S G Z, K S G Z = true → K' S G Z = true) : ∀ {r W S G Z : ℕ}, lpQ pa r W S G Z K = true → lpQ pa r W S G Z K' = true
  | 0, _, _, _, _, h => k _ _ _ h
  | r + 1, W, S, G, Z, h => by
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨h2, h⟩ := and2_iff.mp h
    exact and2_iff.mpr ⟨h1, and2_iff.mpr ⟨h2, lpP_mono (fun S h => lpQ_mono k h) h⟩⟩
theorem lpR_mono {sa : ℕ → ℕ} {C D rf w : ℕ} {K K' : ℕ → ℕ → ℕ → Bool} (k : ∀ S G Z, K S G Z = true → K' S G Z = true) : ∀ {r W S G Z : ℕ}, lpR sa C D rf w r W S G Z K = true → lpR sa C D rf w r W S G Z K' = true
  | 0, _, _, _, _, h => k _ _ _ h
  | r + 1, W, S, G, Z, h => by
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨h2, h⟩ := and2_iff.mp h
    obtain ⟨h3, h⟩ := and2_iff.mp h
    exact and2_iff.mpr ⟨h1, and2_iff.mpr ⟨h2, and2_iff.mpr ⟨h3, lpR_mono k h⟩⟩⟩
theorem fm {x : ℕ} {f g : ℕ → Bool} (h : ∀ x, f x = true → g x = true) (k : force x f = true) : force x g = true := h x k
theorem am {a b c : Bool} (h : b = true → c = true) (k : and2 a b = true) : and2 a c = true := and2_iff.mpr ⟨(and2_iff.mp k).1, h (and2_iff.mp k).2⟩
section
variable {fd : Vl} {lo hi cw Nd : ℕ} {K K' : ℕ → ℕ → ℕ → Bool}
theorem vR4_mono (k : ∀ a b c, K a b c = true → K' a b c = true) {I H Ks S Q L U Qk G T M : ℕ} (h : vR4 fd lo hi cw Nd I H Ks S Q L U Qk G T M K = true) : vR4 fd lo hi cw Nd I H Ks S Q L U Qk G T M K' = true := by
  unfold vR4 at h ⊢
  refine fm (fun X h => ?_) h
  revert h; cases Nat.beq T (Nat.mul 2 G) <;> intro h
  · exact fm (fun X h => k _ _ _ h) h
  · exact k _ _ _ h
theorem vR3_mono (k : ∀ a b c, K a b c = true → K' a b c = true) {I H Ks S Q L U Qk B G : ℕ} (h : vR3 fd lo hi cw Nd I H Ks S Q L U Qk B G K = true) : vR3 fd lo hi cw Nd I H Ks S Q L U Qk B G K' = true := by
  unfold vR3 at h ⊢
  exact am (am (am (am (am (fm fun M => fm fun T => vR4_mono k))))) h
theorem vR1_mono (k : ∀ a b c, K a b c = true → K' a b c = true) {I H Ks S R D B : ℕ} (h : vR1 fd lo hi cw Nd I H Ks S R D B K = true) : vR1 fd lo hi cw Nd I H Ks S R D B K' = true := by
  unfold vR1 vR2 at h ⊢
  exact fm (fun Qk => fm fun Q => fm fun L => fm fun U => fm fun G => vR3_mono k) h
theorem vR_mono {C D Z n V Rv : ℕ} (k : ∀ a b c, K a b c = true → K' a b c = true) (h : vR fd lo hi cw Nd C D Z n V Rv K = true) : vR fd lo hi cw Nd C D Z n V Rv K' = true := by
  unfold vR at h ⊢
  exact am (fm fun I => fm fun H => fm fun Ks => fm fun S => fm fun R => fm fun D => fm fun B => vR1_mono k) h
end
end Lines.Forbid.G.Rt
end
