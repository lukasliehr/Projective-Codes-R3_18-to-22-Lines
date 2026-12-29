import Lines.FamRK
import Lines.Fam18R
import Lines.Gen18R

/-! # A family of classes with the sharper walk rule: soundness

`FamOk` and `famOk` (Lines/Fam18, Fam18R) do not depend on the engine; here `DvR.sound`, `DvR.family`, `DvR.search`: the same theorems as for `Dv`, with `unitR_ok`. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price Lines.Forbid
variable {N : ℕ} [NeZero N]
variable {F : FamD} {h : N = F.n + F.n} {Is Goal : Atlas N → Prop} {Ws : List (List ℕ)} {No Ok : ℕ → Prop} {r : ℕ} {i : It}
/-- **The meaning of `DvR`** -/
theorem DvR.sound (X : FamOk F h Is Ws) (hNo : ∀ w, No w → ∀ T, Is T → ∀ ψ, ¬ Embeds T (tau h) (patK w) ψ)
    (hOk : ∀ w, Ok w → distinct 0 (dcode (full h (triQ N F.n w))) = true ∧ ∀ T, Is T → ∀ σ, Comm h σ → Shows T σ (full h (triQ N F.n w)) → Goal T) (d : DvR F No Ok r i) :
    i.Mean F h Is fun T => Goal T ∨ Early Ws r T := by
  induction d with
  | @unit r P k M len E cs t A u ms _ _ tb cu =>
    intro T I
    by_cases no : Early Ws r T
    · exact Fd.of (Or.inr no) A
    have x := X.ctx I no (M := M) (len := len) (G := Goal T ∨ Early Ws r T) (fun m hm => (hOk _ (ms m hm)).1) fun m hm σ a b => Or.inl ((hOk _ (ms m hm)).2 T I σ a b)
    unfold FamD.UnR at u
    rw [fc] at u
    exact unitR_ok x.env (X.sphere I) (X.clq I) x.deg x.good x.goal
      (ex_cyc (Goal := fun T => Goal T ∨ Early Ws r T) (X.sphere I) (X.exits I (ex_done X.n30 (X.sphere I).toRegular (fun j hj => tb j hj T I) (X.len I))) E) u fun c hc => cu c hc T I
  | no hw => exact fun T I ψ e => (hNo _ hw T I ψ e).elim
  | @fin r w m c _ ok ih =>
    intro T I ψ e
    by_cases no : Early Ws r T
    · exact Or.inr no
    exact done_tab (X.ctx I no (M := 0) (len := 0) (G := Goal T ∨ Early Ws r T) (fun _ q => absurd q (Nat.not_lt_zero _)) fun _ q => absurd q (Nat.not_lt_zero _)) ok (ih T I) e
  | @up r r' i hr _ ih =>
    cases i with
    | st A => exact fun T I => Fd.imp (fun g => g.imp id (Early.mono hr)) (ih T I)
    | sm w => exact fun T I ψ e => (ih T I ψ e).imp id (Early.mono hr)

/-- **The result of a family**: every root star `Ws[r]` is finished below the number `r`. -/
theorem DvR.family (X : FamOk F h Is Ws) (hNo : ∀ w, No w → ∀ T, Is T → ∀ ψ, ¬ Embeds T (tau h) (patK w) ψ)
    (hOk : ∀ w, Ok w → distinct 0 (dcode (full h (triQ N F.n w))) = true ∧ ∀ T, Is T → ∀ σ, Comm h σ → Shows T σ (full h (triQ N F.n w)) → Goal T)
    (d0 : 0 < F.d) (fullW : (Ws.all fun W => W.all (· != 0)) = true) (st : startWords F.D F.ds Ws F.d F.Z F.G = true)
    (all : ∀ (r : ℕ) (W : List ℕ), Ws[r]? = some W → DvR F No Ok r (.st (root F.D F.Z F.G W))) {T : Atlas N} (I : Is T) : Goal T :=
  famOrd (X.ctx I (not_early_zero (Ws := Ws)) (M := 0) (len := 0) (fun _ q => absurd q (Nat.not_lt_zero _)) fun _ q => absurd q (Nat.not_lt_zero _)) (X.root I) d0 (List.all_eq_true.mp fullW) st
    fun r W e => (all r W e).sound X hNo hOk T I
/-- **The result of a family**: every triangulation is one of the maps `L` -/
theorem DvR.search {Is : Atlas N → Prop} (X : FamOk F h Is Ws) {L : List ℕ} (dis : ∀ w ∈ L, distinct 0 (dcode (full h (triQ N F.n w))) = true) (d0 : 0 < F.d) (fullW : (Ws.all fun W => W.all (· != 0)) = true)
    (st : startWords F.D F.ds Ws F.d F.Z F.G = true) (all : ∀ (r : ℕ) (W : List ℕ), Ws[r]? = some W → DvR F (NoF (F := F) Is h) (· ∈ L) r (.st (root F.D F.Z F.G W))) {T : Atlas N} (I : Is T) : OneOf h L T :=
  DvR.family X (fun _ no => no) (fun w hw => ⟨dis w hw, fun _ _ σ a b => ⟨w, hw, σ, a, b⟩⟩) d0 fullW st all I
end Lines.Gen
end
#print axioms Lines.Gen.DvR.sound
#print axioms Lines.Gen.DvR.search
