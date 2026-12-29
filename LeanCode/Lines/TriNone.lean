import Lines.TriShut
import Lines.HullCut22

/-! # Trees of states with convexity cuts

`cuts_of`: the test `lowQ` gives the cuts for the walk. `noneInC_of_shut`: the form `NoneInC` for an end box without configurations. `goesC_of_shut`: the best configuration, with the cuts as hypothesis. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Tammes.Loc.K Lines.LocK Lines.Pair Set Real
open scoped RealInnerProductSpace

variable {N n : ℕ} {h : N = n + n} {c : ℝ} {M : List (Triple N)} {G : Geo} {Eh : List (Fin N × Fin N)}

/-- **the convexity cuts of a map** -/
theorem cuts_of [NeZero N] {W : List (ℕ × ℕ × ℕ × ℕ)} {qs : List Quad} (low : lowQ n (fun e => (lb Eh).getD e (0, 0)) M W qs = true) {Z : Fin n → V} (cv : Conv M (lift h Z)) :
    ∀ q ∈ qs, CutQ (xs h Eh Z) q := by
  have hZ : ∀ i < n + n, ex (lift h Z) i = lift h Z (Tammes.CertK.fin N i) := fun i hi => by
    have hi' : i < N := by omega
    have e : Tammes.CertK.fin N i = ⟨i, hi'⟩ := Fin.ext (Nat.mod_eq_of_lt hi')
    rw [e]; exact ex_val (lift h Z) ⟨i, hi'⟩
  have hx : ∀ e, xs h Eh Z e = Tammes.Loc.K.ip (ex (lift h Z)) ((fun e => (lb Eh).getD e (0, 0)) e).1 ((fun e => (lb Eh).getD e (0, 0)) e).2 := fun e => rfl
  exact lowQ_sound (Z := ex (lift h Z)) (E := fun e => (lb Eh).getD e (0, 0)) (x := xs h Eh Z) cv hZ (fun i hi => lift_mate h Z hi) hx low

/-- the hypothesis for the cuts -/
abbrev QC (h : N = n + n) (M : List (Triple N)) : (Fin n → V) → Prop := fun Z => Conv M (lift h Z)

/-- **An end box without configurations** -/
theorem noneInC_of_shut {ch : List (ℕ × ℕ × List ℕ)} {Mh : List (Triple N)} {st : List Iv} (s : Shut h c (QC h M) M G Eh st fun _ => False)
    (map : mapOk n G ch (lb Eh) (Mh.map t3) = true) (geo : geoOk G = true) (sb : ∀ f ∈ Mh, f ∈ M) (len : Nat.beq st.length G.E = true) (el : Nat.beq Eh.length G.E = true) (four : fourOk G st = true)
    (c1 : -1 ≤ c) {a d : ℕ} (d0 : 0 < d) (cu : c ≤ (a : ℝ) / d) {q : ℕ} (q0 : 0 < q) {b : List (ℤ × Option ℕ)} (root : rootOk q a d b st = true) : NoneInC h c q M (mkReg (both h Eh) b) := fun Z hZ near cv =>
  none_of_shut s map geo sb len el four c1 d0 cu q0 root Z hZ near cv

/-- `Goes` with the convexity cuts as hypothesis -/
def GoesC (h : N = n + n) (c : ℝ) (X : Fin n → V) (q : ℕ) (M : List (Triple N)) (B : List (Rg N)) : Prop :=
  ∀ Z : Fin n → V, SepL c Z → NearR B q M (prodI fun _ _ => 0) (lift h Z) → Conv M (lift h Z) → CongruentL Z X
theorem Goes.conv {X : Fin n → V} {q : ℕ} {B : List (Rg N)} (g : Goes h c X q M B) : GoesC h c X q M B := fun Z a b _ => g Z a b
/-- **A region with the best configuration** -/
theorem goesC_of_shut {X : Fin n → V} {ch : List (ℕ × ℕ × List ℕ)} {Mh : List (Triple N)} {st : List Iv} (s : Shut h c (QC h M) M G Eh st fun Z => CongruentL Z X)
    (map : mapOk n G ch (lb Eh) (Mh.map t3) = true) (geo : geoOk G = true) (sb : ∀ f ∈ Mh, f ∈ M) (len : Nat.beq st.length G.E = true) (el : Nat.beq Eh.length G.E = true) (four : fourOk G st = true)
    (c1 : -1 ≤ c) {a d : ℕ} (d0 : 0 < d) (cu : c ≤ (a : ℝ) / d) {q : ℕ} (q0 : 0 < q) {b : List (ℤ × Option ℕ)} (root : rootOk q a d b st = true) : GoesC h c X q M (mkReg (both h Eh) b) := fun Z hZ near cv =>
  none_of_shut s map geo sb len el four c1 d0 cu q0 root Z hZ near cv

end Lines.TriS
#print axioms Lines.TriS.cuts_of
#print axioms Lines.TriS.noneInC_of_shut
