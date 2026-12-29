import L21.ForbidFK
import L21.Forbid
import Lines.ForbidL
import Lines.SrchJoin
import Lines.GenForbid

/-! # Small forbidden maps for 21 lines: the fast test

`partF`: a list of fast rows excludes its small maps for every class of a family. -/

noncomputable section
namespace L21.Fb
open Lines Lines.Forbid Tammes Hull27

theorem bk_eq : L21.LB16x16.L = [bk] := by rfl
theorem caseN : Case (846043766 / 1000000000) 42 [bk] pr ((35800 : ℕ) : ℤ) ((143592 : ℕ) : ℤ) := bk_eq ▸ case

theorem partF {τ : Equiv.Perm (Fin 42)} {T : Atlas 42} {Y : Fin 42 → V} {R g : Fin 42 → Fin 42 → ℝ} (H : IsHullA τ T (846043766 / 1000000000) Y R g) (s : Sep (846043766 / 1000000000) Y) {I k : ℕ} {ds : List Dg} {tr : Tr} (F : famOK I k ds = true) (ht : Trs tr ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b E m PT a : ℕ} {Ws : List ℕ} (co : comsF tr b E m = true) (ok : rowsF I ds b E m PT a Ws = true) : Part T τ PT a (a + Ws.length) :=
  rowsF_sound caseN (by decide) F ht H s hj C co ok
/-- a block of rows excludes its small maps -/
theorem blkF_ok {τ : Equiv.Perm (Fin 42)} {T : Atlas 42} {Y : Fin 42 → V} {R g : Fin 42 → Fin 42 → ℝ} (H : IsHullA τ T (846043766 / 1000000000) Y R g) (s : Sep (846043766 / 1000000000) Y) {I k : ℕ} {ds : List Dg} {tr : Tr} (F : famOK I k ds = true) (ht : Trs tr ds)
    {j : ℕ} (hj : j < k) (C : Cls T (dsF ds j)) {b : ℕ} {B : List ℕ} (ok : blkF tr I ds b B = true) : Part T τ (blkPT B) 0 (B.length - 3) :=
  blkF_sound caseN (by decide) F ht H s hj C ok
end L21.Fb
end
#print axioms L21.Fb.partF
#print axioms L21.Fb.blkF_ok
