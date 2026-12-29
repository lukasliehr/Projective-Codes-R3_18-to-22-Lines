import Lines.ForbidG8

/-! # The cheaper rows: a block of rows

`blkG_sound`: a block that passes `blkG` (`Lines/ForbidGK.lean`) proves that its small maps do not occur, for every class of the family. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Forbid.G
open Tammes Hull27 Hull27.Atlas
open Tammes.CertK.Blk (Bk Sd)
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {B : Bk} {tq : Tq} {mnF : Vr} {bs : ℕ} {pr : Rows.Sparse.Prices} {lo hi : ℕ} {I k : ℕ} {Ds : List Dg}

/-- the known degrees belong to different vertices of the small map -/
theorem rG3_deg (hB : TabS B) {l h' : ℕ} {r n np ns z h0 nn qq cw wd gd Wm V Wp Ws wf : ℕ} (hr : r ≤ 80) (hnn : nn < 16384) (hqq : qq < 16384)
    (h : rG3 (blT B) mnF bs pr l h' I Ds r n np ns z h0 (nQ (blT B) nn qq) cw wd gd Wm V Wp Ws wf = true) :
    (∀ q ∈ degsK gd wd, 1 ≤ nc (facesK r wf) (q.1 / 2)) ∧ ((degsK gd wd).map fun q => q.1 / 2).Nodup := by
  unfold rG3 at h
  obtain ⟨-, h⟩ := lpH_ok hB hnn hqq h
  obtain ⟨-, h⟩ := and2_iff.mp h
  obtain ⟨G1, G2, -, -⟩ := lpG_ok h
  refine ⟨fun q hq => ?_, G2⟩
  exact nc_dig hr _ ▸ (G1 q hq).2
theorem l14' (x : ℕ) : Nat.land x 16383 < 16384 := by rw [mask14]; exact Nat.mod_lt _ (by decide)
theorem polE (e : ℕ) : polN (Nat.land (Nat.shiftRight e 16) 4398046511103) = (((Nat.land (Nat.shiftRight e 16) 16383 : ℕ) : ℤ), ((Nat.land (Nat.shiftRight e 30) 16383 : ℕ) : ℤ), ((Nat.land (Nat.shiftRight e 44) 16383 : ℕ) : ℤ)) := by
  unfold polN
  rw [mask42, mask14, mask14, mask14, shr, shr, shr]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> norm_num <;> omega
/-- **One row excludes the small map for every class of the family.** -/
theorem rowG_sound (hB : TabS B) (K : Case c N [B] pr lo hi) (lh : lo ≤ hi) (hlo : lo * 10000000000 ≤ 1152921504606846976) (VV : Vrs mnF bs Ds) (Fm : Fam I k Ds) (ht : Tqs tq Ds) (H : IsHullA τ T c Y R g) (sep : Sep c Y) {j : ℕ} (hj : j < k)
    (C : Cls T (dsF Ds j)) {e w W : ℕ} (co : comG (blT B) tq e = true) (ok : rowG (blT B) mnF bs pr (lo * 10000000000) (hi * 10000000000) I Ds e w W = true) : None T τ (patK w) := by
  unfold rowG at ok
  obtain ⟨-, ok⟩ := and2_iff.mp ok
  obtain ⟨r8, ok⟩ := and2_iff.mp ok
  have r8 := ble_iff.mp r8
  unfold rG1 rG2 at ok
  have g8 : Nat.land (Nat.shiftRight w 8) 255 < 256 := by rw [mask255]; exact Nat.mod_lt _ (by decide)
  have pw : patK w = ⟨facesK (Nat.land w 255) (Nat.shiftRight w 24), degsK (Nat.land (Nat.shiftRight w 8) 255) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 (Nat.land w 255))))⟩ := by
    rw [mask255, mask255]; rfl
  have dg := rG3_deg hB r8 (l14' _) (l14' _) ok
  have hz := ble_iff.mp (and2_iff.mp co).1
  rw [pw]
  by_cases en : ∀ e ∈ Ds, ndg (degsK (Nat.land (Nat.shiftRight w 8) 255) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 (Nat.land w 255))))) e.d ≤ qf e.A j
  · have one := rG3_ok hB lh hlo VV Fm r8 g8 hz (l14' _) (l14' _) (l14' _) (polE e) ok hj en
    obtain ⟨n, s, d, good⟩ := K.good
    exact rowOK_sound good K.lo K.hi H sep K.c0 K.c1 K.c2 (K.len H sep) C (comG_ok hB Fm ht co hj) one
  · push Not at en
    obtain ⟨q, hq, lt⟩ := en
    intro ψ E
    exact absurd (ndg_le E H C dg.1 dg.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)) (not_le.mpr lt)
theorem comsG_ok {B : Bk} {b E : ℕ} : ∀ {m : ℕ}, comsG B tq b E m = true → ∀ i < m, comG B tq (dig b (Nat.sub (Nat.pow 2 b) 1) E i) = true
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | m + 1, h, i, hi => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with q | rfl
    · exact comsG_ok h2 i q
    · exact h1
/-- **A list of rows** -/
theorem rowsG_sound (hB : TabS B) (K : Case c N [B] pr lo hi) (lh : lo ≤ hi) (hlo : lo * 10000000000 ≤ 1152921504606846976) (VV : Vrs mnF bs Ds) (Fm : famOK I k Ds = true) (ht : Tqs tq Ds) (H : IsHullA τ T c Y R g) (sep : Sep c Y) {j : ℕ} (hj : j < k)
    (C : Cls T (dsF Ds j)) {b E m PT : ℕ} (co : comsG (blT B) tq b E m = true) :
    ∀ {Ws : List ℕ} {a : ℕ}, rowsG (blT B) mnF bs pr (lo * 10000000000) (hi * 10000000000) I Ds b E m PT Ws a = true → Part T τ PT a (a + Ws.length)
  | [], a, _ => fun i h h' => absurd h' (by simpa using h)
  | W :: Ws, a, ok => by
    obtain ⟨h1, ok⟩ := and2_iff.mp ok
    have rest := rowsG_sound hB K lh hlo VV Fm ht H sep hj C co ok
    have one : None T τ (patK (codeK PT a)) := by
      unfold oneG at h1
      rw [brec] at h1
      split_ifs at h1
      · exact exF_sound (famOK_ok Fm) H hj C h1
      · obtain ⟨h1, h2⟩ := and2_iff.mp h1
        exact rowG_sound hB K lh hlo VV (famOK_ok Fm) ht H sep hj C (comsG_ok co _ (blt_iff.mp h1)) h2
    intro i h h'
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact one
    · exact rest i h (by rw [List.length_cons] at h'; show i < a + 1 + _; omega)
/-- **A block**: its small maps do not occur, for every class of the family. -/
theorem blkG_sound (hB : TabS B) (K : Case c N [B] pr lo hi) (lh : lo ≤ hi) (hlo : lo * 10000000000 ≤ 1152921504606846976) (VV : Vrs mnF bs Ds) (Fm : famOK I k Ds = true) (ht : Tqs tq Ds) (H : IsHullA τ T c Y R g) (sep : Sep c Y) {j : ℕ} (hj : j < k)
    (C : Cls T (dsF Ds j)) {b : ℕ} : ∀ {L : List ℕ}, blkG (blT B) tq mnF bs pr (lo * 10000000000) (hi * 10000000000) I Ds b L = true → Part T τ (blkPT L) 0 (L.length - 3)
  | [], h => Bool.noConfusion h
  | [_], h => Bool.noConfusion h
  | [_, _], h => Bool.noConfusion h
  | m :: PT :: E :: Ws, h => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    have := rowsG_sound hB K lh hlo VV Fm ht H sep hj C h1 h2
    rw [zero_add] at this
    exact this
end Lines.Forbid.G
end
#print axioms Lines.Forbid.G.blkG_sound
