import Lines.GenExit
import Lines.GenAny
import Lines.DegWord

/-! # The search over many classes of degrees

`Dn h M len Goal exits C A`: the unit with the start `A` is finished, for every triangulation with the numbers of degrees in `C`. `un` gives this from the evaluation of the kernel, `class_done` puts the
units of a class together: all other hypotheses on the data of the class are the one test `clsOk`. The dictionary holds only stars that do not occur, so one dictionary serves all classes (`dict_bad`). -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price
variable {N n : ℕ} [NeZero N] (h : N = n + n) (M len : ℕ) (Goal : Atlas N → Prop) (exits : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)

/-- a state with an exit does not occur -/
def ExOk (T : Atlas N) (D : ℕ) (cost : Fin N → ℕ) : Prop :=
  ∀ E t o K H Z G s φ, exits E t o K H Z G s = true → Real T (tau h) D cost n K H Z G s φ → Goal T
/-- the unit with the start `A` is finished -/
def Dn (C : Cls) (A : Ag) : Prop :=
  ∀ (T : Atlas N) (cost : Fin N → ℕ) (Z0 G0 : ℕ), Ctx h T C cost M len Z0 G0 (Goal T) → ExOk h Goal exits T C.D cost → Dead T (tau h) C.D cost n (Goal T) A
def DnC (C : Cls) : List Cut → Prop
  | [] => True
  | c :: cs => Dn h M len Goal exits C (cutA c) ∧ DnC C cs
def DnW (C : Cls) (Z0 G0 : ℕ) : List (List ℕ) → Prop
  | [] => True
  | W :: l => Dn h M len Goal exits C (root C.D Z0 G0 W) ∧ DnW C Z0 G0 l
variable {h M len Goal exits}

theorem DnC.mem {C : Cls} : ∀ {cs : List Cut}, DnC h M len Goal exits C cs → ∀ c ∈ cs, Dn h M len Goal exits C (cutA c)
  | [], _, _, hc => absurd hc (by simp)
  | _ :: _, d, c, hc => (List.mem_cons.mp hc).elim (fun e => e ▸ d.1) (DnC.mem d.2 c)

/-- **A unit** -/
theorem un {C : Cls} {E : ℕ} {cs : List Cut} {L : List ℕ} {A : Ag} (u : Gen.unit C (okT n C.full M len E cs (exits E)) L A = true) (d : DnC h M len Goal exits C cs) : Dn h M len Goal exits C A :=
  fun T cost Z0 G0 X ex => unitT_ok X.env X.deg X.good X.goal (ex E) u fun c hc => DnC.mem d c hc T cost Z0 G0 X ex

theorem DnW.ws {C : Cls} {Z0 G0 : ℕ} {T : Atlas N} {cost : Fin N → ℕ} (X : Ctx h T C cost M len Z0 G0 (Goal T)) (ex : ExOk h Goal exits T C.D cost) :
    ∀ {l : List (List ℕ)}, DnW h M len Goal exits C Z0 G0 l → X.Ws l
  | [], _ => trivial
  | _ :: _, d => ⟨d.1 T cost Z0 G0 X ex, DnW.ws X ex d.2⟩

/-- all tests of a class: the numbers `l` of the lines of degree 0, 1, 2, …, the start words `Wl` around a point of degree `d`, which is the letter `j` -/
def clsOk (n : ℕ) (C : Cls) (c dg q Z0 G0 : ℕ) (l : List ℕ) (d j : ℕ) (Wl : List (List ℕ)) : Bool :=
  clsNum c dg q C.D C.ds l && (startOK C.D Z0 G0 l && (every C.D C.ds Wl d 4 (setA C.D 2 d (start d Z0 G0)) [] && (decide (j < c) && (dgr dg j == d && (decide (0 < cnt q j) &&
    (C.p0 == 0 && (C.p3 == 0 && (C.full == (2 ^ (2 * n) - 1) <<< 2 && C.few == 2 ^ (2 * n)))))))))

/-- **A class of the search** -/
theorem class_done {c0 : ℝ} {T : Atlas N} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {C : Cls} {c dg q Z0 G0 lenD d j : ℕ} {l : List ℕ} {Wl : List (List ℕ)}
    (ok : clsOk n C c dg q Z0 G0 l d j Wl = true) (w : DnW h M len Goal exits C Z0 G0 Wl) (k : IsClass T c dg q) (H : IsHullA (tau h) T c0 Y R g) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) (n31 : n ≤ 31)
    (P : DictP (tau h) T C.dict C.B) (hd : dictHead C.dict lenD = true) (ex : ∀ cost, Quo T (tau h) → ExOk h Goal exits T C.D cost)
    (good : ∀ m < len, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true)
    (goal : ∀ m < len, ∀ σ, Comm h σ → Shows T σ (full h (triQ N n (mapF n M m))) → Goal T) : Goal T := by
  unfold clsOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨kn, st, ev, jc, e, qj, hp, p3, hf, hw⟩ := ok
  obtain ⟨cost, X⟩ := ctx_any (C := C) (M := M) (len := len) (Goal := Goal T) H h0 h1 n31 k kn (fun a => absurd p3 a) P hd hp hf hw st good goal
  have pos : 0 < (univ.filter fun v => (T.nbr v).card = d).card := by
    have := k.2 j jc
    rw [e] at this
    rw [this]; omega
  obtain ⟨v, hv⟩ := card_pos.mp pos
  exact X.all ⟨v, (mem_filter.mp hv).2⟩ ev (w.ws X (ex cost X.env.q))

/-- a dictionary that holds only stars that do not occur -/
theorem dict_bad {τ : Equiv.Perm (Fin N)} {T : Atlas N} {F lenF low : ℕ} {tips : List (ℕ × ℕ × ℕ)} {cap : ℕ → ℕ} (r : T.Regular) (S : StarFacts T tips cap low) (deg : ∀ v, (T.nbr v).card ≤ 11)
    (hF : badAll tips cap low F lenF = true) : DictP τ T F 0 := by
  have z : DictP τ T 0 0 := ⟨fun _ => 0, fun _ => rfl, by simp, fun v u _ i _ => by rw [show Price.ent 0 i = 0 by unfold Price.ent; simp]; simp⟩
  have := DictP.join (len := 0) r S deg z (by norm_num) hF
  simpa using this

end Lines.Gen
#print axioms Lines.Gen.class_done
#print axioms Lines.Gen.dict_bad
