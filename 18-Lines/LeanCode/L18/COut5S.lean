import L18.CTab
import Lines.CertPairEnd
import L18.CS0
import L18.CS1
import L18.CS2
import L18.CS3
import L18.CS4

/-! # 18 lines: 5 triangulations that the search leaves are excluded

The certificates are in the modules CS0 to CS4. `I..` are the renumberings from the labels of the certificates to those of the search: number of the certificate in its module, triangulation, renumbering and its
inverse. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace L18.COut5S
open Tammes Lines Lines.Pair
def I0 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 9349671611949400459088631320659432135254039421224352056461701391507645211630576339823690543526197718661286462157995939191284861900228819760427847575202536158590815984545890458685952064, 1486373390087377480898359138695240273232128, 1486373390087377480898359138695240273232128)]
def I1 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 9175392623127848301267161557116536481503436386678042171768985332541523854698997979454715490501800109291770181594517755179985885707118198512189347433188596210668479131463902143342202944, 1486373390087377480898359138695240273232128, 1486373390087377480898359138695240273232128)]
def I2 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 9349671611955801074941117719446183495912530959037069542963127616114797683753815364979772943505313501807290389633531678146466657408502918536490842097933874555463546946937143486798909504, 1486373390087377480898359138695240273232128, 1486373390087377480898359138695240273232128)]
def I3 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 9175392623127848301267161557116536481549238116467078097041258889580888600340206866236067473343491939695332556543652393888007616678736751673160994170665292856055578043978326282921332800, 1486373390087377480898359138695240273232128, 1486373390087377480898359138695240273232128)]
def I4 : List (ℕ × ℕ × ℕ × ℕ) := [(0, 9353886628773030857069588572810034315286125999638532116563291637795184114041330978115645654344466088569956685433452294200693488768841652700810102827391386451154386307332348051607015488, 1486373390087377480898359138695240273232128, 1486373390087377480898359138695240273232128)]
/-- the maps -/
def left : List ℕ := I0.map (fun d => d.2.1) ++ (I1.map (fun d => d.2.1) ++ (I2.map (fun d => d.2.1) ++ (I3.map (fun d => d.2.1) ++ (I4.map (fun d => d.2.1)))))
theorem iso0 : isosQ 18 (CS0.certs.map fun c => c.c.M.F) I0 = true := by decide +kernel
theorem out0 : ∀ F ∈ I0.map (fun d => d.2.1), SOutL hN c0 (full hN (triQ 36 18 F)) :=
  isos_out hN (fun F hF => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF; exact cert_out hN c) iso0
theorem iso1 : isosQ 18 (CS1.certs.map fun c => c.c.M.F) I1 = true := by decide +kernel
theorem out1 : ∀ F ∈ I1.map (fun d => d.2.1), SOutL hN c0 (full hN (triQ 36 18 F)) :=
  isos_out hN (fun F hF => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF; exact cert_out hN c) iso1
theorem iso2 : isosQ 18 (CS2.certs.map fun c => c.c.M.F) I2 = true := by decide +kernel
theorem out2 : ∀ F ∈ I2.map (fun d => d.2.1), SOutL hN c0 (full hN (triQ 36 18 F)) :=
  isos_out hN (fun F hF => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF; exact cert_out hN c) iso2
theorem iso3 : isosQ 18 (CS3.certs.map fun c => c.c.M.F) I3 = true := by decide +kernel
theorem out3 : ∀ F ∈ I3.map (fun d => d.2.1), SOutL hN c0 (full hN (triQ 36 18 F)) :=
  isos_out hN (fun F hF => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF; exact cert_out hN c) iso3
theorem iso4 : isosQ 18 (CS4.certs.map fun c => c.c.M.F) I4 = true := by decide +kernel
theorem out4 : ∀ F ∈ I4.map (fun d => d.2.1), SOutL hN c0 (full hN (triQ 36 18 F)) :=
  isos_out hN (fun F hF => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hF; exact cert_out hN c) iso4
/-- **No 18 lines with coherence at most `c0` have one of these triangulations.** -/
theorem all : ∀ F ∈ left, SOutL hN c0 (full hN (triQ 36 18 F)) := fun F hF => by
  unfold left at hF
  rcases List.mem_append.mp hF with h | hF
  · exact out0 F h
  rcases List.mem_append.mp hF with h | hF
  · exact out1 F h
  rcases List.mem_append.mp hF with h | hF
  · exact out2 F h
  rcases List.mem_append.mp hF with h | hF
  · exact out3 F h
  exact out4 F hF
end L18.COut5S
#print axioms L18.COut5S.all
