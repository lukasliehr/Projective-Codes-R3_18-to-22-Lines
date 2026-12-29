import L20.ForbidFK
import L20.Forbid
import Lines.ForbidL
import Lines.SrchJoin
import Lines.GenForbid

/-! # Small forbidden maps for 20 lines: the fast test

`partF`: a list of fast rows excludes its small maps for every class of a family. -/

noncomputable section
namespace L20.Fb
open Lines Lines.Forbid Tammes Hull27

theorem bk_eq : L20.LB16x16.L = [bk] := by rfl
theorem caseN : Case (841442768 / 1000000000) 40 [bk] pr ((35846 : ℕ) : ℤ) ((143794 : ℕ) : ℤ) := bk_eq ▸ case

theorem partF {τ : Equiv.Perm (Fin 40)} {T : Atlas 40} {Y : Fin 40 → V} {R g : Fin 40 → Fin 40 → ℝ} (H : IsHullA τ T (841442768 / 1000000000) Y R g) (s : Sep (841442768 / 1000000000) Y) {I k : ℕ} {ds : List Dg} {tr : Tr} (F : famOK I k ds = true) (ht : Trs tr ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b E m PT a : ℕ} {Ws : List ℕ} (co : comsF tr b E m = true) (ok : rowsF I ds b E m PT a Ws = true) : Part T τ PT a (a + Ws.length) :=
  rowsF_sound caseN (by decide) F ht H s hj C co ok
/-- a block of rows excludes its small maps -/
theorem blkF_ok {τ : Equiv.Perm (Fin 40)} {T : Atlas 40} {Y : Fin 40 → V} {R g : Fin 40 → Fin 40 → ℝ} (H : IsHullA τ T (841442768 / 1000000000) Y R g) (s : Sep (841442768 / 1000000000) Y) {I k : ℕ} {ds : List Dg} {tr : Tr} (F : famOK I k ds = true) (ht : Trs tr ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b : ℕ} {B : List ℕ} (ok : blkF tr I ds b B = true) : Part T τ (blkPT B) 0 (B.length - 3) :=
  blkF_sound caseN (by decide) F ht H s hj C ok
end L20.Fb
end
#print axioms L20.Fb.partF
#print axioms L20.Fb.blkF_ok
