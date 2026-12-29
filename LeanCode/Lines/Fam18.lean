import Lines.Fam18K
import Lines.Gen18H
import Lines.Gen18Len
import Lines.SrchStar
import Lines.SrchDone
import Lines.SrchCyc

/-! # A family of classes, the same for all numbers of lines: soundness

`FamOk F h Is Ws`: what the search needs to know about the triangulations `Is` of a family with the root stars `Ws`. `Dv.sound`: a finished state gives the goal, or one of the root stars with a smaller number
occurs. `Dv.family`: if all root stars are finished, every triangulation of the family satisfies the goal. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price Lines.Forbid
variable {N : ℕ} [NeZero N]

structure FamOk (F : FamD) (h : N = F.n + F.n) (Is : Atlas N → Prop) (Ws : List (List ℕ)) : Prop where
  n30 : F.n ≤ 30
  sphere : ∀ {T}, Is T → T.Sphere
  clq : ∀ {T}, Is T → F.clq ≠ 0 → Clq T
  /-- below the root star `r`, for every list of complete maps -/
  ctx : ∀ {T}, Is T → ∀ {r}, ¬ Early Ws r T → ∀ {M len : ℕ} {G : Prop}, (∀ m < len, distinct 0 (dcode (full h (triQ N F.n (mapF F.n M m)))) = true) →
    (∀ m < len, ∀ σ, Comm h σ → Shows T σ (full h (triQ N F.n (mapF F.n M m))) → G) → Ctx h T (F.cl (F.dc r)) (fun _ => 0) M len F.Z F.G G
  root : ∀ {T}, Is T → ∃ v, (T.nbr v).card = F.d
  /-- the exits C and L -/
  exits : ∀ {T}, Is T → ∀ {Goal : Atlas N → Prop} {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}, ExOk h Goal X T F.D (fun _ => 0) → ExOk h Goal (exitF F.w (F.n + 1) F.lo F.rg F.TB F.S X) T F.D fun _ => 0
  len : ∀ {T}, Is T → ∀ {Goal : Atlas N → Prop}, ExOk h Goal (W.exitL F.debt F.bud F.cap) T F.D fun _ => 0

variable {F : FamD} {h : N = F.n + F.n} {Is Goal : Atlas N → Prop} {Ws : List (List ℕ)} {No Ok : ℕ → Prop} {r : ℕ} {i : It}

/-- what a finished item means -/
def It.Mean (F : FamD) (h : N = F.n + F.n) (Is J : Atlas N → Prop) : It → Prop
  | .st A => ∀ T, Is T → Fd h T F.D (J T) A
  | .sm w => ∀ T, Is T → ∀ ψ, Embeds T (tau h) (patK w) ψ → J T

/-- **The meaning of `Dv`** -/
theorem Dv.sound (X : FamOk F h Is Ws) (hNo : ∀ w, No w → ∀ T, Is T → ∀ ψ, ¬ Embeds T (tau h) (patK w) ψ)
    (hOk : ∀ w, Ok w → distinct 0 (dcode (full h (triQ N F.n w))) = true ∧ ∀ T, Is T → ∀ σ, Comm h σ → Shows T σ (full h (triQ N F.n w)) → Goal T) (d : Dv F No Ok r i) :
    i.Mean F h Is fun T => Goal T ∨ Early Ws r T := by
  induction d with
  | @unit r P k M len E cs t A u ms _ _ tb cu =>
    intro T I
    by_cases no : Early Ws r T
    · exact Fd.of (Or.inr no) A
    have x := X.ctx I no (M := M) (len := len) (G := Goal T ∨ Early Ws r T) (fun m hm => (hOk _ (ms m hm)).1) fun m hm σ a b => Or.inl ((hOk _ (ms m hm)).2 T I σ a b)
    unfold FamD.Un at u
    rw [fc] at u
    exact unitH_ok x.env (X.sphere I) (X.clq I) x.deg x.good x.goal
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
theorem Dv.family (X : FamOk F h Is Ws) (hNo : ∀ w, No w → ∀ T, Is T → ∀ ψ, ¬ Embeds T (tau h) (patK w) ψ)
    (hOk : ∀ w, Ok w → distinct 0 (dcode (full h (triQ N F.n w))) = true ∧ ∀ T, Is T → ∀ σ, Comm h σ → Shows T σ (full h (triQ N F.n w)) → Goal T)
    (d0 : 0 < F.d) (fullW : (Ws.all fun W => W.all (· != 0)) = true) (st : startWords F.D F.ds Ws F.d F.Z F.G = true)
    (all : ∀ (r : ℕ) (W : List ℕ), Ws[r]? = some W → Dv F No Ok r (.st (root F.D F.Z F.G W))) {T : Atlas N} (I : Is T) : Goal T :=
  famOrd (X.ctx I (not_early_zero (Ws := Ws)) (M := 0) (len := 0) (fun _ q => absurd q (Nat.not_lt_zero _)) fun _ q => absurd q (Nat.not_lt_zero _)) (X.root I) d0 (List.all_eq_true.mp fullW) st
    fun r W e => (all r W e).sound X hNo hOk T I
end Lines.Gen
end
#print axioms Lines.Gen.Dv.sound
#print axioms Lines.Gen.Dv.family
