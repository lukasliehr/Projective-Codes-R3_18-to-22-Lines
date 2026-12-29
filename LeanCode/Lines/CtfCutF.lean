import Lines.CtfTabF

/-! # The kernel check of a tree in several parts

`wf_nd`, `wf_st`: the check `wf` of a tree follows from those of its subtrees and the check of its first number, so that every kernel evaluation is short and needs little memory. -/

namespace Lines.Ctf
open Tammes.FaceK (force and2 and2_iff)
theorem wf_nd {KK MM : ℕ} {Gs : List Gd} {a c m m' : ℕ} {l r : Sh} {L R : Tr} {G : Gd} {b : Bs} {w : Rg}
    (h : and2 (and2 (alK KK MM G b (w.low a c)) (mskK KK MM G b (w.low a c) m)) (and2 (alK KK MM G b (w.upp a c)) (mskK KK MM G b (w.upp a c) m')) = true)
    (x : wf KK MM Gs l L G b (w.low a c) = true) (y : wf KK MM Gs r R G b (w.upp a c) = true) : wf KK MM Gs (.nd a c l r) (.nd m m' L R) G b w = true := by
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  exact and2_iff.mpr ⟨h1, and2_iff.mpr ⟨h2, and2_iff.mpr ⟨x, y⟩⟩⟩
theorem wf_st {KK MM : ℕ} {Gs : List Gd} {g : ℕ} {s : Sh} {B : Tammes.CertK.Blk.Bk} {L : Tr} {G G' : Gd} {b b' : Bs} {w : Rg} (e : ∀ f, gd Gs g f = f G')
    (h : and2 (alK KK MM G' b' w) (and2 (and2 (Nat.ble (Nat.add b'.k b'.q) G'.K) (and2 (Nat.ble (Nat.add b'.i b'.p) G'.m) (Nat.ble (Nat.add b'.j b'.r) G'.m)))
      (bkK G'.m G'.l G'.d b'.k b'.i b'.j b'.q b'.p b'.r B)) = true) (x : wf KK MM Gs s L G' b' w = true) : wf KK MM Gs (.st g b' s) (.st B L) G b w = true := by
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  obtain ⟨h2, h3⟩ := and2_iff.mp h2
  exact (e _).trans (and2_iff.mpr ⟨h1, and2_iff.mpr ⟨h2, and2_iff.mpr ⟨h3, x⟩⟩⟩)
end Lines.Ctf
#print axioms Lines.Ctf.wf_nd
#print axioms Lines.Ctf.wf_st
