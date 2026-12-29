import L20.End
import L20.SReg5
import Lines.RegCover
import L20.F6End
import L20.Best0End
import L20.Best1End
import L20.F3End
import L20.F4ZEnd
import L20.F5End
import L20.F2End

/-! # 20 lines: the seven maps with an end

`SReg5.reg` (1496 maps) is the result of the search with least degree 5. Seven of them (numbers 844, 862, 866, 1321, 1325, 1459, 1460) are the two maps of the best configuration and five neighbours of them (`ends5`).
`lines20_of_cover`: the theorem for 20 lines from the search theorem with ANY register `R` whose maps are maps of `SReg5.reg` or of a list `R4`, from `out5` and the exclusion of the maps `R4`. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L20.Half5
open Tammes Hull27 Lines Lines.Price Lines.Pair
/-- the maps of `SReg5.reg` with an end -/
def W : List ℕ := [0x4e63d190e4a336748c9502e198a2d02503c93e12513887251e52c72cc1cc48749e1de7074cf18f40642218838539a15970471e10478378d0cd7430dd09d7c27e00856816a70673013160556406440040c00c2002540, 0x4a234d88c3232cb8c98d125d7c821f1df8078211e17877881d234634a18a4064251a57464dc15c24525a15a9859c81087847a41049039110d18c30e30a33023220931411660663813960559c09c40040c00c2002540, 0x4273d188d36230c3cb2cf24f9c975f2087c77e01e084785e1de2074dd19134634a1927057091496856a516620421e1244c34c60c62832980d03c23cc08c88248504594194e04e581566026100117017400402002540, 0x9903cf40d8212e18cb42624b8c871f1df3073271e738739e1de7074e21a22462661a51851a61663c53dc16514415c11c78411e0de38339d0c37427640a484245a05a9c19cc04c3413560559409440040c00c2002540, 0x9d03cf40d8212e18cb42724b8c839e1de70771f1df3074dd19d3863871873063121a598599a15a9c59cf14f70594510570471e10478378e0ce7430dd09d90292109148148c04c3413560559409440040c00c2002540, 0x9903cf40d8212e18cb42624b8c89e01e02c72c81c82872a21d274674e18e6c66d319344695a15a98598f14f70594510570471e10478378e0ce7430dd09d9029210914c14cc04c3413560559409440040c00c2002540, 0x4523cf48e8212d334935f25f4094252659892e422280780b1cb20720a1d32462661a68868871872868e516540541c14570471e10478379a0da9c30e70a78423ce04e30130d04d5815630231401440040c00c2002540]
/-- the numbers of the other maps, as a bit mask -/
def M : ℕ := 2192166381854277092692851099770334923024776763627780448527808028952943316672128965022595817252980371635326374058909781665612628867558981592426474285067170173584666560334707068038171439398721338448707507000275000094075052908145534303064388125805308811594719133889299608013474421890025451216175641386146922983968803490201615644230294342608134982654151431453076201511314159570941467913997234167165736285426875349452212615816403524717624019819447403413503
theorem cover : Cover SReg5.reg W (pick M SReg5.reg) := Cover.of_masks (k := 1496) (w := 47850329033873147747218701570474228892896352976929347596491923988078672705971738158580207217995526365805063171843280441282890892209215647308123629408455719998361510992253730075245095709835129520983664246634663233413612104772088086026876228696846650595165537955853651445045196021081215481701869160653334648401999820308878203204662097053173076901592771199484796494183108776794224187116135714584065485268353564210732883931545700410784672120832) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- **The seven maps with an end**: every realization with coherence at most that of the best configuration is congruent to it. -/
theorem ends5 (c : ℝ) (X : Fin 20 → V) (r : IsX c X) : ∀ F ∈ W, SEndL hN c0 c (mapL hN F) fun Y => CongruentL Y X :=
  List.forall_mem_cons.mpr ⟨F6End.fin c X r, List.forall_mem_cons.mpr ⟨Best0End.fin c X r, List.forall_mem_cons.mpr ⟨Best1End.fin c X r, List.forall_mem_cons.mpr ⟨F3End.fin c X r, List.forall_mem_cons.mpr ⟨F4End.fin c X r, List.forall_mem_cons.mpr ⟨F5End.fin c X r, List.forall_mem_cons.mpr ⟨F2End.fin c X r, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
/-- **20 lines, from the search and the exclusion of its maps.** -/
theorem lines20_of_cover {R R4 : List ℕ} (search : SSearchL hN c0 Known (R.map (mapL hN))) (k : Cover R SReg5.reg R4) (out5 : Done hN c0 SReg5.reg M) (out4 : ∀ F ∈ R4, SOutL hN c0 (mapL hN F)) : Lines20 :=
  have s : SSearchL hN c0 Known ((SReg5.reg ++ R4).map (mapL hN)) := by rw [List.map_append]; exact search.cover k
  lines20_of_search (SSearchL.cover s (cover.append Cover.none)) (List.forall_mem_map.mpr (SOutL.either out5.out out4))
    fun c X r => SEndL.all (List.forall_mem_append.mpr ⟨ends5 c X r, List.forall_mem_nil _⟩)
end L20.Half5
end
#print axioms L20.Half5.ends5
#print axioms L20.Half5.lines20_of_cover
