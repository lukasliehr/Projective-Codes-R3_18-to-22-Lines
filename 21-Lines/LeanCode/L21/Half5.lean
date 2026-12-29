import L21.End
import L21.Out5
import L21.F5End
import L21.F2End
import L21.F3End
import L21.F1End
import L21.F4End
import L21.F6End
import L21.BestEnd

/-! # 21 lines: the theorem from the search with a vertex of degree 4

`SReg5.reg` (446 maps) is the result of the search with least degree 5 (`F5.result5`). 439 of them are excluded (`out5`), the other seven are the map of the best configuration and its six flipped maps (`ends5`).
`lines21_of_root4`: the theorem for 21 lines from the search theorem with ANY list `R4` for the triangulations with a vertex of degree 4, and the exclusion of the maps `R4`. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L21.Half5
open Tammes Hull27 Lines Lines.Price Lines.Pair
/-- the maps of `SReg5.reg` with an end -/
def W : List ℕ := [0xa294a798d3242e494b8d129188aa6826840942024b7887601e084784d1cd7c77dd1cc886892192a4621e15e50551b1632842881081444280e84834910d18c33980989429640856c16e10613c13d7056680699019380382002580, 0x4a634c90b9252e344a4622924c94e92692c92e524ba487601e084784d1cd7c77dd1cc8868a71a7a062291694c54db16328428810814441e0de9c39d10d18c33980989429640856c16e10613c13d7056680699019380382002580, 0x4e63a694e50f36990c9e12e844b8a92914094242648894ce21da07a0b1cb8478541d47c77dd1cc9069101908c620e14e6c569d11d7c411f0df34335e0e72c22d10912422580923013060466815a7027080098018640645005580, 0x4a63503cb3e12cd98a98e2924c98252548088092094c82a91e92c72e11e134734a1cc8868a71a7a062131536c58df11f50450810814441e0de9c39d10d18c33980989429640856c16e10613c13d7056680699019380382002580, 0x8a72674c94d42697882a121f3073201d39c69dc19c2862a61a388588914974568e10e3c43e61262842881086845130d31831a60e63c33e50d8a42a4808884284b08b40241808d4814870478015a20228c08e402440040b00b580, 0xa6736798da4d32190b9252e344a46228b94995324b2487601e030730d1cd7c77dd1d44864a81a87862091496c58ca10a204205110a03a120d24434630ce6026250a590215b05ba41a4c04c3c13d7056680699019380382002580, 0x98f3a734c3d02d440940f24f989a292299482251e580780c1cc34735f1df20745e1928864d415424525b15b9c5a081087c46630e34434460c688388a0ca64338f08f2c22e1093141167067301317056a00a04004380382002580]
theorem cover : Cover SReg5.reg W (pick 79497985384163281698421012117325721494557601882413093460385671273712467324810372355771422698784775742786548104967839578112476212887551 SReg5.reg) := Cover.of_masks (k := 446) (w := 102211695689738440938909939854675412093852738289416421609986878521447354703539108475776339979656115647404082296598704905271174194266112) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- **The seven maps with an end**: every realization with coherence at most that of the best configuration is congruent to it. -/
theorem ends5 (c : ℝ) (X : Fin 21 → V) (r : IsX c X) : ∀ F ∈ W, SEndL hN c0 c (mapL hN F) fun Y => CongruentL Y X :=
  List.forall_mem_cons.mpr ⟨F5End.fin c X r, List.forall_mem_cons.mpr ⟨F2End.fin c X r, List.forall_mem_cons.mpr ⟨F3End.fin c X r, List.forall_mem_cons.mpr ⟨F1End.fin c X r, List.forall_mem_cons.mpr ⟨F4End.fin c X r, List.forall_mem_cons.mpr ⟨F6End.fin c X r, List.forall_mem_cons.mpr ⟨BestEnd.fin c X r, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
/-- **21 lines, from the search and the exclusion of its maps with a vertex of degree 4.** -/
theorem lines21_of_root4 {R4 : List ℕ} (search : SSearchL hN c0 Known ((SReg5.reg ++ R4).map (mapL hN))) (out4 : ∀ F ∈ R4, SOutL hN c0 (mapL hN F)) : Lines21 :=
  lines21_of_search (SSearchL.cover search (cover.append Cover.none)) (List.forall_mem_map.mpr (SOutL.either out5.out out4))
    fun c X r => SEndL.all (List.forall_mem_append.mpr ⟨ends5 c X r, List.forall_mem_nil _⟩)
end L21.Half5
end
#print axioms L21.Half5.ends5
#print axioms L21.Half5.lines21_of_root4
