import Lines.TriStL

/-! # A triangle in all rows, from `Lines/TriStL.lean` -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set
open Tammes.Loc.K.Ps (fc nd ones col mm mn2 HB B pk wo pk_add pk_mul pk_one pk_sub pk_cons pk_nil pk_congr nadd nmul nsub mm_eq mn2_eq ones_eq col_eq wo_lt HB_eq B_eq B_two HB_pos)

variable {l : List ℕ}

/-! ## a triangle, all rows -/

/-- `corr` in the lanes, as an implication -/
theorem corr_sound {H PA PB PC PM PZ xx1 s3 x0 x1 y0 y1 z0 z1 ty tz : ℕ} {A B C M Z : ℕ → ℕ} (eH : H = HB * ones l) (eA : PA = pk l A) (eB : PB = pk l B) (eC : PC = pk l C) (eM : PM = pk l M) (eZ : PZ = pk l Z)
    (hA : ∀ W ∈ l, A W ≤ 8192) (hB : ∀ W ∈ l, B W ≤ 8192) (hC : ∀ W ∈ l, C W ≤ 8192) (hM : ∀ W ∈ l, M W ≤ 2 ^ 62) (hZ : ∀ W ∈ l, Z W ≤ 2 ^ 62) (hx : IvOk x0 x1) (hy : IvOk y0 y1) (hz : IvOk z0 z1)
    (h1 : ty ≤ 2 ^ 34) (h2 : tz ≤ 2 ^ 34) (exx : xx1 = x1 * x1) {k : ℕ → Bool} (h : corr H PA PB PC PM PZ s3 x0 x1 xx1 y0 y1 z0 z1 ty tz k = true) :
    k (pk l fun W => corr1 (A W) (B W) (C W) (M W) (Z W) s3 x0 x1 y0 y1 z0 z1 ty tz) = true := by
  subst eH eA eB eC eM eZ exx
  rwa [corr_eq hA hB hC hM hZ hx hy hz h1 h2] at h

/-- the value of a row at a corner: `o`: the zero of a side, `Lx Ly Lz`: the numbers of the sides plus `o` -/
def vl (C : Bool → Bool → Bool → Corn) (o Wa Wb Wc Lx Ly Lz : ℕ) (i j k : Bool) : ℕ := lin1 Wa Wb Wc (C i j k).a (C i j k).b (C i j k).c + (en i o Lx + (en j o Ly + en k o Lz))

theorem en_ok {x0 x1 : ℕ} (h : IvOk x0 x1) (i : Bool) : 536870912 ≤ en i x0 x1 ∧ en i x0 x1 ≤ 939524096 := by
  obtain ⟨a, b, c⟩ := h; cases i <;> simp only [en, cond] <;> omega

theorem tri2_sound {ra rb rc ra' rb' rc' : Rf} {j1 j2 j3 j4 j5 j6 : ℕ} (k1 : RfOk ra j1) (k2 : RfOk rb j2) (k3 : RfOk rc j3) (k4 : RfOk ra' j4) (k5 : RfOk rb' j5) (k6 : RfOk rc' j6)
    {x0 x1 y0 y1 z0 z1 : ℕ} (hx : IvOk x0 x1) (hy : IvOk y0 y1) (hz : IvOk z0 z1) {fa fb fc' lx ly lz pf nf : ℕ → ℕ} {o : ℕ} (ho : o ≤ 2 ^ 55)
    (la : ∀ W ∈ l, fa W < 16384) (lb : ∀ W ∈ l, fb W < 16384) (lc : ∀ W ∈ l, fc' W < 16384) (bx : ∀ W ∈ l, lx W ≤ 2 ^ 55) (by' : ∀ W ∈ l, ly W ≤ 2 ^ 55) (bz : ∀ W ∈ l, lz W ≤ 2 ^ 55)
    {s : ℕ} {k : Rec → Rec → Rec → ℕ → ℕ → ℕ → Bool}
    (h : tri2 (ones l) 8192 (pk l fa) (pk l fb) (pk l fc') ra rb rc ra' rb' rc' (HB * ones l) (pk l fun _ => o) (pk l fun _ => 1152815951490580480) x0 x1 y0 y1 z0 z1
      (pk l fun W => abs1 (fa W)) (pk l fun W => abs1 (fb W)) (pk l fun W => abs1 (fc' W)) (pk l lx) (pk l ly) (pk l lz) s (pk l pf) (pk l nf) k = true) :
    ∃ (C : Bool → Bool → Bool → Corn) (sm tx ty tz s' : ℕ) (V : ℕ → Vals) (ma mb mc : ℕ → ℕ),
      (∀ W ∈ l, TriNum x0 x1 y0 y1 z0 z1 (fa W) (fb W) (fc' W) C sm tx ty tz (ma W) (mb W) (mc W) ∧ EndsOk (vl C o (fa W) (fb W) (fc' W) (lx W) (ly W) (lz W)) (V W) ∧
        corrT x0 x1 y0 y1 z0 z1 (fa W) (fb W) (fc' W) sm tx ty tz (ma W) (mb W) (mc W) ≤ 2 ^ 125) ∧
      k ⟨pk l fun W => (V W).x0, pk l fun W => (V W).x1⟩ ⟨pk l fun W => (V W).y0, pk l fun W => (V W).y1⟩ ⟨pk l fun W => (V W).z0, pk l fun W => (V W).z1⟩ s' (pk l fun W => pf W + (V W).m)
        (pk l fun W => nf W + (corrT x0 x1 y0 y1 z0 z1 (fa W) (fb W) (fc' W) sm tx ty tz (ma W) (mb W) (mc W) + 85899345920 * (abs1 (fa W) + abs1 (fb W) + abs1 (fc' W)))) = true := by
  unfold tri2 at h
  simp only at h
  have x0' := en_ok hx false
  have x1' := en_ok hx true
  have y0' := en_ok hy false
  have y1' := en_ok hy true
  have z0' := en_ok hz false
  have z1' := en_ok hz true
  simp only [en, cond] at x0' x1' y0' y1' z0' z1'
  have zz : (0:ℕ) = pk l fun _ => 0 := by simpa using pk_mul 0 l fun _ => 0
  have z62 : ∀ W ∈ l, (0:ℕ) ≤ 2 ^ 62 := fun _ _ => Nat.zero_le _
  obtain ⟨C0, c0, a0, b0, d0, ua0, ub0, uc0, h⟩ := corner_lane k1 k2 k3 rfl rfl la lb lc (gf := fun _ => o + (o + o)) (by simp only [nadd, pk_add]) zz zz zz z62 z62 z62 x0' y0' z0' h
  obtain ⟨C1, c1, a1, b1, d1, ua1, ub1, uc1, h⟩ := corner_lane k1 k2 k6 rfl rfl la lb lc (gf := fun W => o + (o + lz W)) (by simp only [nadd, pk_add]) rfl rfl rfl (fun W hW => (ua0 W hW).2.2) (fun W hW => (ub0 W hW).2.2) (fun W hW => (uc0 W hW).2.2) x0' y0' z1' h
  obtain ⟨C3, c3, a3, b3, d3, ua3, ub3, uc3, h⟩ := corner_lane k1 k5 k6 rfl rfl la lb lc (gf := fun W => o + (ly W + lz W)) (by simp only [nadd, pk_add]) rfl rfl rfl (fun W hW => (ua1 W hW).2.2) (fun W hW => (ub1 W hW).2.2) (fun W hW => (uc1 W hW).2.2) x0' y1' z1' h
  obtain ⟨C2, c2, a2, b2, d2, ua2, ub2, uc2, h⟩ := corner_lane k1 k5 k3 rfl rfl la lb lc (gf := fun W => o + (ly W + o)) (by simp only [nadd, pk_add]) rfl rfl rfl (fun W hW => (ua3 W hW).2.2) (fun W hW => (ub3 W hW).2.2) (fun W hW => (uc3 W hW).2.2) x0' y1' z0' h
  obtain ⟨C6, c6, a6, b6, d6, ua6, ub6, uc6, h⟩ := corner_lane k4 k5 k3 rfl rfl la lb lc (gf := fun W => lx W + (ly W + o)) (by simp only [nadd, pk_add]) rfl rfl rfl (fun W hW => (ua2 W hW).2.2) (fun W hW => (ub2 W hW).2.2) (fun W hW => (uc2 W hW).2.2) x1' y1' z0' h
  obtain ⟨C7, c7, a7, b7, d7, ua7, ub7, uc7, h⟩ := corner_lane k4 k5 k6 rfl rfl la lb lc (gf := fun W => lx W + (ly W + lz W)) (by simp only [nadd, pk_add]) rfl rfl rfl (fun W hW => (ua6 W hW).2.2) (fun W hW => (ub6 W hW).2.2) (fun W hW => (uc6 W hW).2.2) x1' y1' z1' h
  obtain ⟨C5, c5, a5, b5, d5, ua5, ub5, uc5, h⟩ := corner_lane k4 k2 k6 rfl rfl la lb lc (gf := fun W => lx W + (o + lz W)) (by simp only [nadd, pk_add]) rfl rfl rfl (fun W hW => (ua7 W hW).2.2) (fun W hW => (ub7 W hW).2.2) (fun W hW => (uc7 W hW).2.2) x1' y0' z1' h
  obtain ⟨C4, c4, a4, b4, d4, ua4, ub4, uc4, h⟩ := corner_lane k4 k2 k3 rfl rfl la lb lc (gf := fun W => lx W + (o + o)) (by simp only [nadd, pk_add]) rfl rfl rfl (fun W hW => (ua5 W hW).2.2) (fun W hW => (ub5 W hW).2.2) (fun W hW => (uc5 W hW).2.2) x1' y0' z0' h
  generalize hsm : min C4.s (min C5.s (min C7.s (min C6.s (min C2.s (min C3.s (min C1.s (min C0.s 1152921504606846976))))))) = sm at h
  have sms : sm ≤ C4.s ∧ sm ≤ C5.s ∧ sm ≤ C7.s ∧ sm ≤ C6.s ∧ sm ≤ C2.s ∧ sm ≤ C3.s ∧ sm ≤ C1.s ∧ sm ≤ C0.s ∧ sm ≤ 1152921504606846976 := by
    rw [← hsm]; simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  clear hsm
  obtain ⟨m4, m5, m7, m6, m2, m3, m1, m0, m60⟩ := sms
  rw [ndE] at h
  obtain ⟨g, h⟩ := h
  have g := Nat.le_of_ble_eq_true g
  have mul {a b : ℕ} (ha : a ≤ 939524096) (hb : b ≤ 939524096) : a * b ≤ 939524096 * 939524096 := Nat.mul_le_mul ha hb
  obtain ⟨tx, tx1, tx2, h⟩ := tmx_sound x1'.2 (mul y1'.2 z1'.2) h
  obtain ⟨ty, ty1, ty2, h⟩ := tmx_sound y1'.2 (mul x1'.2 z1'.2) h
  obtain ⟨tz, tz1, tz2, h⟩ := tmx_sound z1'.2 (mul x1'.2 y1'.2) h
  have eZ : Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add (pk l fa) (pk l fb)) (pk l fc'))) (pk l fun _ => 1152815951490580480) = pk l fun W => zr1 (fa W) (fb W) (fc' W) := by
    simp only [nadd, nmul, pk_add, pk_mul]; rfl
  have qa : ∀ W ∈ l, abs1 (fa W) ≤ 8192 := fun W hW => abs1_le (la W hW)
  have qb : ∀ W ∈ l, abs1 (fb W) ≤ 8192 := fun W hW => abs1_le (lb W hW)
  have qc : ∀ W ∈ l, abs1 (fc' W) ≤ 8192 := fun W hW => abs1_le (lc W hW)
  have qz : ∀ W ∈ l, zr1 (fa W) (fb W) (fc' W) ≤ 2 ^ 62 := fun W hW => zr1_le (la W hW) (lb W hW) (lc W hW)
  have ma4 : ∀ W ∈ l, a4 W ≤ 2 ^ 62 := fun W hW => (ua4 W hW).2.2
  have mb4 : ∀ W ∈ l, b4 W ≤ 2 ^ 62 := fun W hW => (ub4 W hW).2.2
  have mc4 : ∀ W ∈ l, d4 W ≤ 2 ^ 62 := fun W hW => (uc4 W hW).2.2
  have h := corr_sound (s3 := s3N sm) rfl rfl rfl rfl rfl eZ qa qb qc ma4 qz hx hy hz ty2 tz2 rfl h
  have h := corr_sound (s3 := s3N sm) rfl rfl rfl rfl rfl eZ qb qc qa mb4 qz hy hz hx tz2 tx2 rfl h
  have h := corr_sound (s3 := s3N sm) rfl rfl rfl rfl rfl eZ qc qa qb mc4 qz hz hx hy tx2 ty2 rfl h
  set C : Bool → Bool → Bool → Corn := fun i j k => cond i (cond j (cond k C7 C6) (cond k C5 C4)) (cond j (cond k C3 C2) (cond k C1 C0)) with hC
  have ok : ∀ i j k, (C i j k).Ok (en i x0 x1 / 1073741824) (en j y0 y1 / 1073741824) (en k z0 z1 / 1073741824) := by
    rintro (_ | _) (_ | _) (_ | _) <;> assumption
  have bv : ∀ W ∈ l, ∀ i j k, vl C o (fa W) (fb W) (fc' W) (lx W) (ly W) (lz W) i j k ≤ 2 ^ 62 := fun W hW i j k => by
    have u := (ok i j k).le (half_of (en_ok hx i)) (half_of (en_ok hy j)) (half_of (en_ok hz k))
    have v := lin1_le (la W hW) (lb W hW) (lc W hW) u.1.1 u.1.2.1 u.1.2.2
    have e {a : ℕ} (i : Bool) (ha : a ≤ 2 ^ 55) : en i o a ≤ 2 ^ 55 := by cases i <;> assumption
    have := e i (bx W hW)
    have := e j (by' W hW)
    have := e k (bz W hW)
    unfold vl; omega
  obtain ⟨V, hV, h⟩ := ends_lane (v := fun W => vl C o (fa W) (fb W) (fc' W) (lx W) (ly W) (lz W)) bv h
  simp only [fcE, nadd, nmul, pk_add, pk_mul] at h
  refine ⟨C, sm, tx, ty, tz, C4.s, V, a4, b4, d4, fun W hW => ⟨⟨hx, hy, hz, la W hW, lb W hW, lc W hW, ok, lt_of_lt_of_le (by norm_num) g, m60, ?_, tx1, ty1, tz1, ?_, ?_, ?_⟩, hV W hW, ?_⟩, ?_⟩
  · rintro (_ | _) (_ | _) (_ | _) <;> assumption
  · have := ua0 W hW; have := ua1 W hW; have := ua2 W hW; have := ua3 W hW; have := ua4 W hW; have := ua5 W hW; have := ua6 W hW; have := ua7 W hW
    beta_reduce at *
    rintro (_ | _) (_ | _) (_ | _) <;> simp only [hC, cond] <;> omega
  · have := ub0 W hW; have := ub1 W hW; have := ub2 W hW; have := ub3 W hW; have := ub4 W hW; have := ub5 W hW; have := ub6 W hW; have := ub7 W hW
    beta_reduce at *
    rintro (_ | _) (_ | _) (_ | _) <;> simp only [hC, cond] <;> omega
  · have := uc0 W hW; have := uc1 W hW; have := uc2 W hW; have := uc3 W hW; have := uc4 W hW; have := uc5 W hW; have := uc6 W hW; have := uc7 W hW
    beta_reduce at *
    rintro (_ | _) (_ | _) (_ | _) <;> simp only [hC, cond] <;> omega
  · have s3 := s3N_le g
    have r1 := corr1_le (qa W hW) (qb W hW) (qc W hW) (ma4 W hW) (qz W hW) hx hy hz ty2 tz2 s3
    have r2 := corr1_le (qb W hW) (qc W hW) (qa W hW) (mb4 W hW) (qz W hW) hy hz hx tz2 tx2 s3
    have r3 := corr1_le (qc W hW) (qa W hW) (qb W hW) (mc4 W hW) (qz W hW) hz hx hy tx2 ty2 s3
    unfold corrT; omega
  · exact h

end Lines.TriS
