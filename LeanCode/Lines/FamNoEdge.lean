import Lines.FamHub
import Lines.FamLev
import Lines.NeckPair
import Lines.NeckCut
import Lines.FamCut

/-! # A family in which no line of degree `d` touches a line of degree `a`

The second case of the cut at the edges between the degrees `a` and `d` (`Neck.NoEdge`). The stars of degree `a` with a letter `d` are assumed stars of the family (`famOkLev`). Here: the stars of degree `d` with a KNOWN letter `a`, the
other letters open. These `m` entries `P` stand in front of the dictionary of every level; `FamOkE.edge`: the family stays right for the triangulations with `NoEdge T d a`. The proof is that of `FamOk.few`. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price Lines.Forbid Lines.Count

/-- the `m` entries of `P` are stars of degree `d` with a known letter `a` -/
def edgeE (P m a d : ℕ) : Bool :=
  decide (0 < a) && (P >>> (64 * m) == 0 && (dictHead P m && (List.range m).all fun e => Tammes.FaceK.force (P >>> (64 * e) % 2 ^ 40) fun key => key / 16 ^ d == d && (List.range d).any fun i => key / 16 ^ i % 16 == a))

section
variable {N : ℕ} {T : Atlas N}
theorem noEdge_symm (r : T.Regular) {a d : ℕ} (q : Neck.NoEdge T a d) : Neck.NoEdge T d a := by
  intro v u e hv h
  obtain ⟨y, ed, hy⟩ := Neck.letter r e h
  exact q y v (r.rev ed) hy (hv ▸ Neck.head_mem r (r.rev ed))
/-- the entries `P` never fit -/
theorem edge_fit (r : T.Regular) {P m a d : ℕ} (e : edgeE P m a d = true) (w : Neck.NoEdge T d a) : ∀ v u, T.edge v u → ∀ i, Price.Fit (Price.ent P i % 2 ^ 40) (T.nbr v).card (T.word v u) → Price.ent P i / 2 ^ 40 ≤ (fun _ => 0 : Fin N → ℕ) v := by
  unfold edgeE at e
  simp only [forceB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at e
  obtain ⟨a0, z, -, e⟩ := e
  intro v u ed i fit
  exfalso
  have q : Price.ent P i % 2 ^ 40 = P >>> (64 * i) % 2 ^ 40 := by
    show P >>> (64 * i) % 18446744073709551616 % 2 ^ 40 = _
    rw [show (18446744073709551616 : ℕ) = 2 ^ 40 * 2 ^ 24 by norm_num, Nat.mod_mul_right_mod]
  rw [q] at fit
  by_cases hi : i < m
  · obtain ⟨h1, k, hk, b⟩ := e i hi
    have L := deg_unique h1 fit.1
    rw [← L] at fit
    have g := (fit.2 k hk).resolve_left (by rw [b]; omega)
    rw [b] at g
    have l : (T.word v u).length = d := (word_length v u).trans L.symm
    refine w v u ed L.symm ?_
    rw [g, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  · rw [show 64 * i = 64 * m + 64 * (i - m) by omega, Nat.shiftRight_add, z, Nat.zero_shiftRight, Nat.zero_mod] at fit
    exact noStar_zero r v u ed fit
end

end Lines.Gen
end
