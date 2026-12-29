import Tammes.FaceCovN
import Lines.CtfSndF

/-! # The facts about the tables for the test from coarse to fine

`Tab.cells`: a table with its kernel checks satisfies the statement `Grid.Cells`, so `Grid.place_of` applies. `Tab.lastU`: the last level is beyond the largest circumradius, as a statement on `U = K m u`.
`gok_of`: all facts `GOk` about one table. -/

noncomputable section
namespace Tammes.FaceK
open Tammes.Face Real

theorem Tab.cells {G : Par} {l : List ℕ} (T : Tab G l) {c0 : ℝ} (hc : c0 = (G.cn : ℝ) / G.cd) : Grid.Cells c0 G.K G.m (ur G) l := by
  have d0 : (0 : ℝ) < G.cd := by exact_mod_cast T.par.hd
  have hS : Sr G = (1 - c0) / 2 := by unfold Sr; rw [hc, Nat.cast_sub T.cn.le]; field_simp
  intro k hk lam a0 a1 i hi be h0 h1 j
  have w := cell_bd T.par hk hi (T.node k hk.le) (T.node (k + 1) hk) (T.level k hk.le) (T.level (k + 1) hk) (T.strip k hk) h0 h1 a0 a1 j
  rw [mul_comm] at w
  have e : ff G j (i + be) ((k + lam) * ur G) = Face.fn ((1 - c0) / 2) (cos (π / 3 + (3 * (i + be) - G.m) * ((k + lam) * ur G)) / sin (π / 3 + (3 * (i + be) - G.m) * ((k + lam) * ur G)))
      (cos (π / 3 - G.m * ((k + lam) * ur G)) / sin (π / 3 - G.m * ((k + lam) * ur G))) j := by rw [← hS]; rfl
  rw [e] at w
  exact ⟨w.2, w.1⟩

/-- the last level is beyond the largest circumradius -/
theorem Tab.lastU {G : Par} {l : List ℕ} (T : Tab G l) {c0 U : ℝ} (hc : c0 = (G.cn : ℝ) / G.cd) (hU : (G.K : ℝ) * G.m * ur G = U) :
    0 ≤ cos (π / 3 - U) / sin (π / 3 - U) ∧ 1 + 2 * c0 ≤ (cos (π / 3 - U) / sin (π / 3 - U)) ^ 2 := by
  have d0 : (0 : ℝ) < G.cd := by exact_mod_cast T.par.hd
  have L := T.last
  unfold lastOK at L
  rw [forceI_eq, and2_iff, leI_iff, leI_iff] at L
  obtain ⟨L1, L2⟩ := L
  have L1' : (0 : ℝ) ≤ (nd (l.getD G.K 0) 0 0 : ℝ) - 2 := by
    have : (0 : ℤ) ≤ nd (l.getD G.K 0) 0 0 - 2 := L1
    exact_mod_cast this
  have L2' : ((G.cd : ℝ) + 2 * G.cn) * 1152921504606846976 ≤ ((nd (l.getD G.K 0) 0 0 : ℝ) - 2) * ((nd (l.getD G.K 0) 0 0 : ℝ) - 2) * G.cd := by
    have : (((G.cd + 2 * G.cn) * 1152921504606846976 : ℕ) : ℤ) ≤ (nd (l.getD G.K 0) 0 0 - 2) * (nd (l.getD G.K 0) 0 0 - 2) * (G.cd : ℕ) := L2
    exact_mod_cast this
  have N := (abs_le.mp (T.node G.K le_rfl).Q).1
  have e : ct (thr G (G.K * ur G)) = cos (π / 3 - U) / sin (π / 3 - U) := by
    unfold ct thr; rw [show (G.m : ℝ) * (G.K * ur G) = U by rw [← hU]; ring]
  rw [e] at N
  generalize (nd (l.getD G.K 0) 0 0 : ℝ) = q at *
  generalize cos (π / 3 - U) / sin (π / 3 - U) = X at *
  have x2 : (1 + 2 * c0) * 2 ^ 60 ≤ (q - 2) * (q - 2) := by
    rw [hc]
    rw [show (1 + 2 * ((G.cn : ℝ) / G.cd)) * 2 ^ 60 = ((G.cd : ℝ) + 2 * G.cn) * 1152921504606846976 / G.cd by field_simp; norm_num, div_le_iff₀ d0]
    exact L2'
  have x3 : q - 2 ≤ X * 2 ^ 30 := by linarith
  have x4 : (q - 2) * (q - 2) ≤ (X * 2 ^ 30) * (X * 2 ^ 30) := mul_le_mul x3 x3 L1' (by linarith)
  constructor
  · nlinarith
  · nlinarith
theorem Tab.Upos {G : Par} {l : List ℕ} (T : Tab G l) : 0 < (G.K : ℝ) * G.m * ur G :=
  mul_pos (mul_pos (by exact_mod_cast T.K0) (by exact_mod_cast T.m0)) T.par.u0
end Tammes.FaceK

namespace Lines.Ctf
open Tammes Tammes.CertK
/-- **all facts about one table** -/
theorem gok_of {c0 U : ℝ} {G : FaceK.Par} {l d : List ℕ} (T : FaceK.Tab G l) (hc : c0 = (G.cn : ℝ) / G.cd) (hU : (G.K : ℝ) * G.m * FaceK.ur G = U) (sl : Small (G.m + 1) l) (dl : Dil (G.m + 1) l d) :
    GOk c0 U ⟨G.K, G.m, l, d⟩ := ⟨⟨_, hU, T.cells hc⟩, T.len, sl, dl⟩
end Lines.Ctf
#print axioms Tammes.FaceK.Tab.cells
#print axioms Tammes.FaceK.Tab.lastU
#print axioms Lines.Ctf.gok_of
