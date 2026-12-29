import Lines.ForbidRimP3
import Lines.ForbidH4
import Lines.Forbid18B
import Lines.RimBlkK

/-! # A block of rows with rim layer

`rowR_sound`: a row that passes the packed test `rowR` (`Lines/ForbidRimGK.lean`) proves that its small map does not occur. `blkR_sound`: the same for a block of `Lines/RimBlkK.lean`. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Forbid.G.Rr
open Tammes Hull27 Hull27.Atlas
open Tammes.CertK.Blk (Bk Sd)
open Lines.Forbid.G.Pe (lpJ_ok polF l28')
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {B : Bk} {tq : Tq} {fd : V18.Vl} {pr : Rows.Sparse.Prices} {lo hi : ℕ} {I k : ℕ} {Ds : List Dg}

theorem lpI_K {K : ℕ → ℕ → ℕ → ℕ → Bool} {r W Z Q P Y : ℕ} (h : lpI K r W Z Q P Y = true) : ∃ Z Q P Y, K Z Q P Y = true := by
  rw [lpI_ok] at h; exact ⟨_, _, _, _, h⟩
/-- the known degrees belong to different vertices of the small map -/
theorem rR3_deg (hB : TabS B) {l h' : ℕ} {r n np ns m z h0 nq cw wd gd Wm V Wp Ws Wr wf : ℕ} (hr : r ≤ 80)
    (h : rR3 (blT B) fd pr l h' I Ds r n np ns m z h0 nq cw wd gd Wm V Wp Ws Wr wf = true) :
    (∀ q ∈ degsK gd wd, 1 ≤ nc (facesK r wf) (q.1 / 2)) ∧ ((degsK gd wd).map fun q => q.1 / 2).Nodup := by
  unfold rR3 at h
  obtain ⟨-, h⟩ := lpJ_ok hB h
  obtain ⟨-, h⟩ := and2_iff.mp h
  unfold rR4 at h
  obtain ⟨_, _, _, _, h⟩ := lpI_K h
  rw [force_eq, force_eq] at h
  obtain ⟨G1, G2, -, -⟩ := lpG_ok h
  refine ⟨fun q hq => ?_, G2⟩
  exact nc_dig hr _ ▸ (G1 q hq).2
/-- **One row with rim layer excludes the small map for every class of the family.** -/
theorem rowR_sound (hB : TabS B) (K : Case c N [B] pr lo hi) (lh : lo ≤ hi) (hlo : lo * 10000000000 ≤ 1152921504606846976) (hhi : hi * 10000000000 ≤ 4611686018427387904) (VV : V18.Vls fd Ds) (d16 : ∀ e ∈ Ds, e.d < 16) (Fm : Fam I k Ds) (ht : Tqs tq Ds)
    (H : IsHullA τ T c Y R g) (sep : Sep c Y) {j : ℕ} (hj : j < k) (C : Cls T (dsF Ds j)) {e w W : ℕ} (co : comG (blT B) tq e = true) (ok : rowR (blT B) fd pr (lo * 10000000000) (hi * 10000000000) I Ds e w W = true) : None T τ (patK w) := by
  unfold rowR at ok
  obtain ⟨-, ok⟩ := and2_iff.mp ok
  obtain ⟨r8, ok⟩ := and2_iff.mp ok
  have r8 := ble_iff.mp r8
  unfold rR0 rR1 rR2 at ok
  have g8 (x : ℕ) : Nat.land x 255 < 256 := by rw [mask255]; exact Nat.mod_lt _ (by decide)
  have pw : patK w = ⟨facesK (Nat.land w 255) (Nat.shiftRight w 24), degsK (Nat.land (Nat.shiftRight w 8) 255) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 (Nat.land w 255))))⟩ := by
    rw [mask255, mask255]; rfl
  have dg := rR3_deg hB r8 ok
  have hz := ble_iff.mp (and2_iff.mp co).1
  rw [pw]
  by_cases en : ∀ e ∈ Ds, ndg (degsK (Nat.land (Nat.shiftRight w 8) 255) (Nat.shiftRight w (Nat.add 24 (Nat.mul 18 (Nat.land w 255))))) e.d ≤ qf e.A j
  · have one := rR3_ok hB lh hlo hhi VV d16 Fm r8 (g8 _) (g8 _) hz (l14' _) (l28' _) (polF e) ok hj en
    obtain ⟨n, s, d, good⟩ := K.good
    exact Rim.rimOK_sound good K.lo K.hi H sep K.c0 K.c1 K.c2 (K.len H sep) C (comG_ok hB Fm ht co hj) one
  · push Not at en
    obtain ⟨q, hq, lt⟩ := en
    intro ψ E
    exact absurd (ndg_le E H C dg.1 dg.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)) (not_le.mpr lt)
/-- **A list of rows** -/
theorem rowsR_sound (hB : TabS B) (K : Case c N [B] pr lo hi) (lh : lo ≤ hi) (hlo : lo * 10000000000 ≤ 1152921504606846976) (hhi : hi * 10000000000 ≤ 4611686018427387904) (VV : V18.Vls fd Ds) (d16 : ∀ e ∈ Ds, e.d < 16) (Fm : famOK I k Ds = true) (ht : Tqs tq Ds)
    (H : IsHullA τ T c Y R g) (sep : Sep c Y) {j : ℕ} (hj : j < k) (C : Cls T (dsF Ds j)) {b E m PT : ℕ} (co : comsG (blT B) tq b E m = true) :
    ∀ {Ws : List ℕ} {a : ℕ}, rowsR (blT B) fd pr (lo * 10000000000) (hi * 10000000000) I Ds b E m PT Ws a = true → Part T τ PT a (a + Ws.length)
  | [], a, _ => fun i h h' => absurd h' (by simpa using h)
  | W :: Ws, a, ok => by
    obtain ⟨h1, ok⟩ := and2_iff.mp ok
    have rest := rowsR_sound hB K lh hlo hhi VV d16 Fm ht H sep hj C co ok
    have one : None T τ (patK (codeK PT a)) := by
      unfold oneR at h1
      rw [brec] at h1
      split_ifs at h1
      · exact exF_sound (famOK_ok Fm) H hj C h1
      · obtain ⟨h1, h2⟩ := and2_iff.mp h1
        have co := comsG_ok co _ (blt_iff.mp h1)
        unfold twoR at h2
        rw [brec] at h2
        split_ifs at h2
        · exact rowGv_sound hB K lh hlo hhi VV (famOK_ok Fm) ht H sep hj C co h2
        · exact rowR_sound hB K lh hlo hhi VV d16 (famOK_ok Fm) ht H sep hj C co h2
    intro i h h'
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact one
    · exact rest i h (by rw [List.length_cons] at h'; show i < a + 1 + _; omega)
/-- **A block**: its small maps do not occur, for every class of the family. -/
theorem blkR_sound (hB : TabS B) (K : Case c N [B] pr lo hi) (lh : lo ≤ hi) (hlo : lo * 10000000000 ≤ 1152921504606846976) (hhi : hi * 10000000000 ≤ 4611686018427387904) (VV : V18.Vls fd Ds) (d16 : ∀ e ∈ Ds, e.d < 16) (Fm : famOK I k Ds = true) (ht : Tqs tq Ds)
    (H : IsHullA τ T c Y R g) (sep : Sep c Y) {j : ℕ} (hj : j < k) (C : Cls T (dsF Ds j)) {b : ℕ} : ∀ {L : List ℕ}, blkR (blT B) tq fd pr (lo * 10000000000) (hi * 10000000000) I Ds b L = true → Part T τ (blkPT L) 0 (L.length - 3)
  | [], h => Bool.noConfusion h
  | [_], h => Bool.noConfusion h
  | [_, _], h => Bool.noConfusion h
  | m :: PT :: E :: Ws, h => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    have := rowsR_sound hB K lh hlo hhi VV d16 Fm ht H sep hj C h1 h2
    rw [zero_add] at this
    exact this
end Lines.Forbid.G.Rr
end
#print axioms Lines.Forbid.G.Rr.blkR_sound
