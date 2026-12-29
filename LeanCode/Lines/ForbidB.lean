import Lines.ForbidBK
import Lines.ForbidFast

/-! # Small forbidden maps: blocks of rows and local tables -/

noncomputable section
open scoped Classical
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas
open Tammes.CertK.Blk (Bk)
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {Bl : Bk} {tr : Tr} {pr : Rows.Sparse.Prices} {lo hi : ℕ} {I k : ℕ} {Ds : List Dg}
/-- **A block**: its small maps do not occur, for every class of the family. -/
theorem blkF_sound (K : Case c N [Bl] pr lo hi) (lh : lo ≤ hi) (Fm : famOK I k Ds = true) (ht : Trs tr Ds) (H : IsHullA τ T c Y R g) (sep : Sep c Y) {j : ℕ} (hj : j < k) (C : Cls T (dsF Ds j)) {b : ℕ} :
    ∀ {B : List ℕ}, blkF Bl tr pr (lo * 10000000000) (hi * 10000000000) I Ds b B = true → Part T τ (blkPT B) 0 (B.length - 3)
  | [], h => Bool.noConfusion h
  | [_], h => Bool.noConfusion h
  | [_, _], h => Bool.noConfusion h
  | m :: PT :: E :: Ws, h => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    have := rowsF_sound K lh Fm ht H sep hj C h1 h2
    rw [zero_add] at this
    exact this
theorem segF_ok {P Q : ℕ} : ∀ {ix : List ℕ} {a : ℕ}, segF P Q ix a = true → ∀ i < ix.length, codeK P (a + i) = codeK Q (ix.getD i 0)
  | [], _, _, i, h => absurd h (Nat.not_lt_zero i)
  | x :: ix, a, h, i, hi => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    cases i with
    | zero => exact beq_iff.mp h1
    | succ i =>
      have := segF_ok h2 i (Nat.lt_of_succ_lt_succ hi)
      rw [show a + (i + 1) = a + 1 + i by ring]
      exact this
theorem ltF_ok {n : ℕ} : ∀ {ix : List ℕ}, ltF n ix = true → ∀ i ∈ ix, i < n
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: ix, h, i, hi => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rcases List.mem_cons.mp hi with rfl | hi
    · exact blt_iff.mp h1
    · exact ltF_ok h2 i hi
/-- a part of a local table with small maps of one block -/
theorem Part.seg {P Q n a e : ℕ} (h : Part T τ Q 0 n) {ix : List ℕ} (h1 : segF P Q ix a = true) (h2 : ltF n ix = true) (he : a + ix.length = e) : Part T τ P a e := by
  intro j ha hb
  have k := segF_ok h1 (j - a) (by omega)
  rw [show a + (j - a) = j by omega] at k
  show None T τ (patK (codeK P j))
  rw [k]
  refine h _ (Nat.zero_le _) (ltF_ok h2 _ ?_)
  rw [List.getD_eq_getElem _ _ (by omega : j - a < ix.length)]
  exact List.getElem_mem _
end Lines.Forbid
end
#print axioms Lines.Forbid.blkF_sound
#print axioms Lines.Forbid.Part.seg
