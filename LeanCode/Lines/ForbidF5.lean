import Lines.ForbidF4

/-! # The loops of the fast test: vertices -/

noncomputable section
open Finset
namespace Lines.Forbid
open Lines.Gen (anti distinct)

theorem mx_eq (x y : ℕ) : mx x y = max x y := by unfold mx; rw [brec]; split_ifs with h <;> rw [ble_iff] at h <;> omega
theorem mn_eq (x y : ℕ) : mn x y = min x y := by unfold mn; rw [brec]; split_ifs with h <;> rw [ble_iff] at h <;> omega

/-- `corr` with an offset, `l` and `h` the bounds of the angle -/
theorem cor_num {k w P s l h : ℕ} (k8 : k < 256) (m3 : l ≤ h) (m4 : h ≤ 4117748322926592) (hw : w < 65536) :
    ((if w ≤ s then 1237940039285380274899124224 + (k * (P * 10000000000) + (s - w) * l) - k * 5497558138880000000000
      else 1237940039285380274899124224 + k * (P * 10000000000) - (k * 5497558138880000000000 + (w - s) * h) : ℕ) : ℤ) =
    (k : ℤ) * ((P : ℤ) - 549755813888) * 10000000000 + ends ((s : ℤ) - 32768 - ((w : ℤ) - 32768)) l h + 1237940039285380274899124224 := by
  have m5 : (l : ℤ) ≤ h := by exact_mod_cast m3
  have e2 : (k : ℤ) * ((P : ℤ) - 549755813888) = ((k * P : ℕ) : ℤ) - 549755813888 * k := by push_cast; ring
  rw [e2, ← mul_assoc k P]
  generalize k * P = t
  split_ifs with ws
  · rw [ends_pos (by omega) m5]
    generalize hq : (s - w) * l = q
    have e : ((s : ℤ) - 32768 - ((w : ℤ) - 32768)) * l = q := by rw [← hq]; push_cast; rw [Nat.cast_sub ws]; ring
    rw [e]; omega
  · have y1 : (w - s) * h ≤ 65536 * 4117748322926592 := Nat.mul_le_mul (by omega) m4
    rw [ends_neg (by omega) m5]
    generalize hq : (w - s) * h = q at *
    have e : ((s : ℤ) - 32768 - ((w : ℤ) - 32768)) * h = -(q : ℤ) := by rw [← hq]; push_cast; rw [Nat.cast_sub (by omega)]; ring
    rw [e]; omega
theorem cor_mid {a b c e : ℕ} (x1 : a ≤ b) (x2 : c ≤ e) (h1 : a + c ≤ 4117748322926592) (h2 : 4117748322795520 ≤ b + e) :
    max (a : ℤ) (piL - e) = ((max a (4117748322795520 - e) : ℕ) : ℤ) ∧ min (b : ℤ) (piH - c) = ((min b (4117748322926592 - c) : ℕ) : ℤ) ∧ max a (4117748322795520 - e) ≤ min b (4117748322926592 - c) ∧
      min b (4117748322926592 - c) ≤ 4117748322926592 := by
  rw [show piL = 4117748322795520 from rfl, show piH = 4117748322926592 from rfl]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
theorem cor_ok {lo hi k d q w P s : ℕ} (hk : k ≤ d) (k8 : k < 256) (lh : lo ≤ hi) (h1 : d * (lo * 10000000000) ≤ 4117748322926592) (h2 : 4117748322795520 ≤ d * (hi * 10000000000)) (hw : w < 65536) :
    (cor (lo * 10000000000) (hi * 10000000000) k (Nat.sub d k) w (P * 10000000000) s : ℤ) = corr lo hi ((s : ℤ) - 32768) ⟨d, q, (w : ℤ) - 32768, (P : ℤ) - 549755813888⟩ k + 1237940039285380274899124224 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have er : Nat.sub (k + r) k = r := Nat.add_sub_cancel_left k r
  have x1 : k * (lo * 10000000000) ≤ k * (hi * 10000000000) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lh)
  have x2 : r * (lo * 10000000000) ≤ r * (hi * 10000000000) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lh)
  rw [add_mul] at h1 h2
  have l1 : (k : ℤ) * lo * scl = ((k * (lo * 10000000000) : ℕ) : ℤ) := by unfold scl; push_cast; ring
  have l2 : (k : ℤ) * hi * scl = ((k * (hi * 10000000000) : ℕ) : ℤ) := by unfold scl; push_cast; ring
  have l3 : (((k + r : ℕ) : ℤ) - (k : ℤ)) * lo * scl = ((r * (lo * 10000000000) : ℕ) : ℤ) := by unfold scl; push_cast; ring
  have l4 : (((k + r : ℕ) : ℤ) - (k : ℤ)) * hi * scl = ((r * (hi * 10000000000) : ℕ) : ℤ) := by unfold scl; push_cast; ring
  have ec : corr lo hi ((s : ℤ) - 32768) ⟨k + r, q, (w : ℤ) - 32768, (P : ℤ) - 549755813888⟩ k = k * ((P : ℤ) - 549755813888) * scl +
      ends ((s : ℤ) - 32768 - ((w : ℤ) - 32768)) (max ((k : ℤ) * lo * scl) (piL - (((k + r : ℕ) : ℤ) - (k : ℤ)) * hi * scl)) (min ((k : ℤ) * hi * scl) (piH - (((k + r : ℕ) : ℤ) - (k : ℤ)) * lo * scl)) := rfl
  have ef : cor (lo * 10000000000) (hi * 10000000000) k r w (P * 10000000000) s =
      if Nat.ble w s = true then 1237940039285380274899124224 + (k * (P * 10000000000) + (s - w) * mx (k * (lo * 10000000000)) (4117748322795520 - r * (hi * 10000000000))) - k * 5497558138880000000000
      else 1237940039285380274899124224 + k * (P * 10000000000) - (k * 5497558138880000000000 + (w - s) * mn (k * (hi * 10000000000)) (4117748322926592 - r * (lo * 10000000000))) := by
    unfold cor; rw [brec]; rfl
  rw [er, ef, ec, l1, l2, l3, l4, mx_eq, mn_eq]
  obtain ⟨m1, m2, m3, m4⟩ := cor_mid x1 x2 h1 h2
  rw [m1, m2, show scl = 10000000000 from rfl]
  simp only [ble_iff]
  exact cor_num k8 m3 m4 hw

/-! ### The smallest value over the degrees -/
/-- `corr` for the vertex `i`, the smallest over the degrees with `t` -/
def lowT (lo hi : ℤ) (t : Cl → Bool) (s : ℤ) (k : ℕ) (l : List Cl) : ℤ := l.foldr (fun c ih => bif t c then min (corr lo hi s c k) ih else ih) (10 ^ 60)
theorem lpK_ok {lo hi N k s : ℕ} (k8 : k < 256) (lh : lo ≤ hi) (t : CF → Bool) (t' : Cl → Bool) : ∀ {ds : List (ℕ × ℕ)} {W v : ℕ} {K : ℕ → Bool},
    (∀ e ∈ ds, e.1 * (lo * 10000000000) ≤ 4117748322926592 ∧ 4117748322795520 ≤ e.1 * (hi * 10000000000)) → (∀ e ∈ ds, ∀ w P w' P', t ⟨e.1, Nat.sub e.2 (dig 8 255 N e.1), w, P⟩ = t' ⟨e.1, e.2, w', P'⟩) →
    (v : ℤ) ≤ 10 ^ 60 + 1237940039285380274899124224 → lpK (lo * 10000000000) (hi * 10000000000) k s t (cfS N ds W) v K = true →
    ∃ v', K v' = true ∧ v' ≤ v ∧ (v' : ℤ) ≤ lowT lo hi t' ((s : ℤ) - 32768) k (clsS ds W) + 1237940039285380274899124224
  | [], W, v, K, _, _, hv, h => ⟨v, h, le_rfl, hv⟩
  | e :: l, W, v, K, hd, ht, hv, h => by
    have ew : Nat.land W 65535 < 65536 := by rw [mask16]; exact Nat.mod_lt _ (by decide)
    have te := ht e List.mem_cons_self (Nat.land W 65535) (Nat.mul (Nat.land (Nat.shiftRight W 16) 1099511627775) 10000000000) ((Nat.land W 65535 : ℕ) - 32768) ((Nat.land (Nat.shiftRight W 16) 1099511627775 : ℕ) - 549755813888)
    have hd' : ∀ q ∈ l, _ := fun q hq => hd q (List.mem_cons_of_mem _ hq)
    have ht' : ∀ q ∈ l, _ := fun q hq => ht q (List.mem_cons_of_mem _ hq)
    obtain ⟨d1, d2⟩ := hd e List.mem_cons_self
    have ec : clsS (e :: l) W = ⟨e.1, e.2, (Nat.land W 65535 : ℕ) - 32768, (Nat.land (Nat.shiftRight W 16) 1099511627775 : ℕ) - 549755813888⟩ :: clsS l (Nat.shiftRight W 56) := rfl
    have h : (Bool.rec (motive := fun _ => Bool) (lpK (lo * 10000000000) (hi * 10000000000) k s t (cfS N l (Nat.shiftRight W 56)) v K)
      (Tammes.FaceK.and2 (Nat.ble k e.1) (lpK (lo * 10000000000) (hi * 10000000000) k s t (cfS N l (Nat.shiftRight W 56))
        (mn v (cor (lo * 10000000000) (hi * 10000000000) k (Nat.sub e.1 k) (Nat.land W 65535) (Nat.land (Nat.shiftRight W 16) 1099511627775 * 10000000000) s)) K))
      (t ⟨e.1, Nat.sub e.2 (dig 8 255 N e.1), Nat.land W 65535, Nat.mul (Nat.land (Nat.shiftRight W 16) 1099511627775) 10000000000⟩) : Bool) = true := h
    rw [ec]
    unfold lowT
    rw [List.foldr_cons]
    rw [brec, te] at h
    generalize Nat.land W 65535 = w at *
    generalize Nat.land (Nat.shiftRight W 16) 1099511627775 = P at *
    cases b : t' ⟨e.1, e.2, (w : ℤ) - 32768, (P : ℤ) - 549755813888⟩ with
    | false =>
      rw [b, if_neg Bool.false_ne_true] at h
      exact lpK_ok k8 lh t t' hd' ht' hv h
    | true =>
      rw [b, if_pos rfl] at h
      obtain ⟨h1, h⟩ := and2_iff.mp h
      have co := cor_ok (q := e.2) (P := P) (s := s) (ble_iff.mp h1) k8 lh d1 d2 ew
      rw [mn_eq] at h
      generalize cor (lo * 10000000000) (hi * 10000000000) k (Nat.sub e.1 k) w (P * 10000000000) s = x at *
      obtain ⟨v', i1, i2, i3⟩ := lpK_ok k8 lh t t' hd' ht' (le_trans (by exact_mod_cast min_le_left v x) hv) h
      refine ⟨v', i1, i2.trans (min_le_left _ _), ?_⟩
      have i4 : (v' : ℤ) ≤ x := by exact_mod_cast i2.trans (min_le_right v x)
      rw [cond_true, ← sub_le_iff_le_add]
      exact le_min (by rw [co] at i4; linarith) (by unfold lowT at i3; linarith)
end Lines.Forbid
end
