import L18.COut5
import L18.CT139Out
import L18.CT160Out
import L18.CT161Out
import L18.COut5S
import L18.CT251Out
import L18.CT253Out
import L18.CT325Out
import L18.CT328Out
import L18.CT330Out
import L18.CT331Out
import L18.COut5V
import L18.CT262Out
import L18.CT366Out
import L18.CF116Out
import L18.CF367Out
import L18.CF140Out
import L18.CF175Out
import L18.CF263Out
import L18.CF329Out
import L18.CF277Out
import L18.CF368Out
import L18.CT337Out
import L18.GenL
import Lines.OutCover18

/-! # 18 lines: the maps of the search with least degree 5 are excluded, except that of the best configuration

`d..`: a set of certificates, as a bit mask for the numbers in `GenL.left5`. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L18
open Tammes Lines Lines.Pair
namespace Out5
theorem d0 : Done hN c0 GenL.left5 676086695871761153271134770826232205112437173777570633648390355674601130777488029444684175089127232813339246591 := Done.pick (A := COut5.left) COut5.all (by decide +kernel)
theorem d1 : Done hN c0 GenL.left5 696898287454081973172991196020261297061888 := Done.pick (A := CT139Out.one) CT139Out.all (by decide +kernel)
theorem d2 : Done hN c0 GenL.left5 1461501637330902918203684832716283019655932542976 := Done.pick (A := CT160Out.one) CT160Out.all (by decide +kernel)
theorem d3 : Done hN c0 GenL.left5 2923003274661805836407369665432566039311865085952 := Done.pick (A := CT161Out.one) CT161Out.all (by decide +kernel)
theorem d4 : Done hN c0 GenL.left5 1202747370203186111752794061404452581378505022435060117230517494312404650902008933359217967372900930218939645952 := Done.pick (A := COut5S.left) COut5S.all (by decide +kernel)
theorem d5 : Done hN c0 GenL.left5 1809251394333065553493296640760748560207343510400633813116524750123642650624 := Done.pick (A := CT251Out.one) CT251Out.all (by decide +kernel)
theorem d6 : Done hN c0 GenL.left5 7237005577332262213973186563042994240829374041602535252466099000494570602496 := Done.pick (A := CT253Out.one) CT253Out.all (by decide +kernel)
theorem d7 : Done hN c0 GenL.left5 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985216 := Done.pick (A := CT325Out.one) CT325Out.all (by decide +kernel)
theorem d8 : Done hN c0 GenL.left5 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881728 := Done.pick (A := CT328Out.one) CT328Out.all (by decide +kernel)
theorem d9 : Done hN c0 GenL.left5 1093625362391505962186251113558810682676584715446606218212885303204976499599687961611756588511526912 := Done.pick (A := CT330Out.one) CT330Out.all (by decide +kernel)
theorem d10 : Done hN c0 GenL.left5 2187250724783011924372502227117621365353169430893212436425770606409952999199375923223513177023053824 := Done.pick (A := CT331Out.one) CT331Out.all (by decide +kernel)
theorem d11 : Done hN c0 GenL.left5 1684996666696914987166688442938726917102321526408785780068975640576 := Done.pick (A := COut5V.left) COut5V.all (by decide +kernel)
theorem d12 : Done hN c0 GenL.left5 3705346855594118253554271520278013051304639509300498049262642688253220148477952 := Done.pick (A := CT262Out.one) CT262Out.all (by decide +kernel)
theorem d13 : Done hN c0 GenL.left5 75153362648762663292463379097258784876021841565066235862633311089030688803667470190838367948312598497021919232 := Done.pick (A := CT366Out.one) CT366Out.all (by decide +kernel)
theorem d14 : Done hN c0 GenL.left5 83076749736557242056487941267521536 := Done.pick (A := CF116Out.one) CF116Out.all (by decide +kernel)
theorem d15 : Done hN c0 GenL.left5 150306725297525326584926758194517569752043683130132471725266622178061377607334940381676735896625196994043838464 := Done.pick (A := CF367Out.one) CF367Out.all (by decide +kernel)
theorem d16 : Done hN c0 GenL.left5 1393796574908163946345982392040522594123776 := Done.pick (A := CF140Out.one) CF140Out.all (by decide +kernel)
theorem d17 : Done hN c0 GenL.left5 47890485652059026823698344598447161988085597568237568 := Done.pick (A := CF175Out.one) CF175Out.all (by decide +kernel)
theorem d18 : Done hN c0 GenL.left5 7410693711188236507108543040556026102609279018600996098525285376506440296955904 := Done.pick (A := CF263Out.one) CF263Out.all (by decide +kernel)
theorem d19 : Done hN c0 GenL.left5 546812681195752981093125556779405341338292357723303109106442651602488249799843980805878294255763456 := Done.pick (A := CF329Out.one) CF329Out.all (by decide +kernel)
theorem d20 : Done hN c0 GenL.left5 121416805764108066932466369176469931665150427440758720078238275608681517825325531136 := Done.pick (A := CF277Out.one) CF277Out.all (by decide +kernel)
theorem d21 : Done hN c0 GenL.left5 300613450595050653169853516389035139504087366260264943450533244356122755214669880763353471793250393988087676928 := Done.pick (A := CF368Out.one) CF368Out.all (by decide +kernel)
theorem d22 : Done hN c0 GenL.left5 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736 := Done.pick (A := CT337Out.one) CT337Out.all (by decide +kernel)
end Out5
open Out5 in
/-- **No 18 lines with coherence at most `c0` have one of the triangulations `GenL.left5`.** -/
theorem out5 : ∀ F ∈ GenL.left5, SOutL hN c0 (mapL hN F) := Done.all (k := 370) ((((((((((((((((((((((d0.or d1).or d2).or d3).or d4).or d5).or d6).or d7).or d8).or d9).or d10).or d11).or d12).or d13).or d14).or d15).or d16).or d17).or d18).or d19).or d20).or d21).or d22) (by decide +kernel) (by decide +kernel)
end L18
#print axioms L18.out5
