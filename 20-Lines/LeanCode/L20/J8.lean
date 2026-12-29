import L20.D4hE
import L20.D4iE
import L20.D4nE
import L20.Hub8
import Lines.CutPair2

/-! # 20 lines: largest degree 8, a line of degree 4: stars of degree 4 (family 4h), rims of degree 8 (family 4i), and the rims without a 4 in the case that no line of degree 4 touches a line of degree 8 (family 4n). -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L20.J8
open Tammes Tammes.Hull27 Lines Lines.Gen
/-- the pairs of neighbours -/
def S : List (ℕ × ℕ) := [(4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (6, 4), (6, 5), (6, 8), (7, 4), (7, 5), (7, 8), (8, 4), (8, 5), (8, 6), (8, 7), (8, 8)]
theorem stars : Count.Neck.pairsOK D4h.F.ds 4 8 D4h.Ws S = true := by decide +kernel
theorem len : (L20.Hub8.Ws.all fun W => W.length == 8) = true := by decide +kernel
/-- every rim of the cover has a 4 between a pair of `S`, or is one of the rims of the two families -/
theorem rims : split2 4 S L20.Hub8.Ws D4i.Rs D4n.Rs = true := by decide +kernel
theorem lists : (D4i.qs.all fun q => D4h.qs.contains q && (L20.Hub8.qs.contains q && D4n.qs.contains q)) = true := by decide +kernel
/-- the stars that the family 4i assumes not to occur are finished in the family 4h -/
theorem assumed : (D4i.Ws.all fun W => D4h.Ws.contains W) = true := by decide +kernel
/-- the stars that the family 4n assumes not to occur are finished in the family 4h, or have a letter 8 -/
theorem assumed2 : (D4n.Ws.all fun W => D4h.Ws.contains W || (W.length == 4 && W.contains 8)) = true := by decide +kernel
theorem drop {T : Atlas 40} (q : Count.Neck.NoEdge T 4 8) : Some1 D4n.Ws T → Some1 D4h.Ws T := fun ⟨W, m, o⟩ => by
  rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp assumed2 W m) with t | t
  · exact ⟨W, List.contains_iff_mem.mp t, o⟩
  · rw [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at t
    exact absurd o (q.star t.1 t.2)
/-- **Every triangulation of these lists is one of the maps of the three registers.** -/
theorem result (t1 : D4h.Tabs D4h.No) (t2 : D4i.Tabs D4i.No) (t3 : D4n.Tabs D4n.No) {T : Atlas 40} (I : D4i.Is T) : OneOf (F := L20.D4h.F) hN L20.D4h.reg T ∨ OneOf (F := L20.D4i.F) hN L20.D4i.reg T ∨ OneOf (F := L20.D4n.F) hN L20.D4n.reg T := by
  have I' := I
  obtain ⟨Y, R, g, H, s, K, q, hq, D⟩ := I'
  have m := (Bool.and_eq_true ..).mp (List.all_eq_true.mp lists q hq)
  have m2 := (Bool.and_eq_true ..).mp m.2
  have J : D4h.Is T := ⟨Y, R, g, H, s, K, q, List.contains_iff_mem.mp m.1, D⟩
  have E : Quo T (tau hN) := ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau c0_nonneg D4h.c0_two, fun e => H.not_both c0_nonneg D4h.c0_two e⟩
  have st : Some1 D4h.Ws T → OneOf (F := L20.D4h.F) hN L20.D4h.reg T := D4h.result t1 J
  rcases cut_pair2 (A := OneOf (F := L20.D4h.F) hN L20.D4h.reg T) (B := OneOf (F := L20.D4i.F) hN L20.D4i.reg T ∨ OneOf (F := L20.D4h.F) hN L20.D4h.reg T) (C := OneOf (F := L20.D4n.F) hN L20.D4n.reg T ∨ OneOf (F := L20.D4h.F) hN L20.D4h.reg T) E (D4h.ok.degs J) len stars rims
    (L20.Hub8.cov T ⟨Y, R, g, H, s, K, q, List.contains_iff_mem.mp m2.1, D⟩) (L20.Hub8.every T ⟨Y, R, g, H, s, K, q, List.contains_iff_mem.mp m2.1, D⟩) st
    (fun x => (D4i.result t2 I (Or.inl x)).imp id fun y => st (Some1.mono assumed y))
    (fun no x => (D4n.result t3 ⟨⟨Y, R, g, H, s, K, q, List.contains_iff_mem.mp m2.2, D⟩, noEdge_symm H.reg no⟩ (Or.inl x)).imp id fun y => st (drop no y)) with h | h | h
  · exact Or.inl h
  · exact h.elim (fun h => Or.inr (Or.inl h)) Or.inl
  · exact h.elim (fun h => Or.inr (Or.inr h)) Or.inl
end L20.J8
#print axioms L20.J8.result
