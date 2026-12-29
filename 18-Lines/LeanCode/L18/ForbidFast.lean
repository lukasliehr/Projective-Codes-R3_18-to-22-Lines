import L18.ForbidFK
import L18.Forbid
import Lines.ForbidL
import Lines.SrchJoin
import Lines.GenForbid

/-! # Small forbidden maps for 18 lines: the fast test

`partF`: a list of fast rows excludes its small maps for every class of a family. -/

noncomputable section
namespace L18.Fb
open Lines Lines.Forbid Tammes Hull27

theorem bk_eq : L18.LB16x16.L = [bk] := by rfl
theorem caseN : Case (825026957 / 1000000000) 36 [bk] pr ((36017 : ℕ) : ℤ) ((144524 : ℕ) : ℤ) := bk_eq ▸ case

theorem partF {τ : Equiv.Perm (Fin 36)} {T : Atlas 36} {Y : Fin 36 → V} {R g : Fin 36 → Fin 36 → ℝ} (H : IsHullA τ T (825026957 / 1000000000) Y R g) (s : Sep (825026957 / 1000000000) Y) {I k : ℕ} {ds : List Dg} {tr : Tr} (F : famOK I k ds = true) (ht : Trs tr ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b E m PT a : ℕ} {Ws : List ℕ} (co : comsF tr b E m = true) (ok : rowsF I ds b E m PT a Ws = true) : Part T τ PT a (a + Ws.length) :=
  rowsF_sound caseN (by decide) F ht H s hj C co ok
end L18.Fb
end
#print axioms L18.Fb.partF
