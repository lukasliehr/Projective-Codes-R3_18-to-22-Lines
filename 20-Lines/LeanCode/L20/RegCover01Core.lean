import L20.RegFrame01
import Lines.Main

/-! 20 lines: end region of the best configurations -/

namespace Zone.Cover01
open Tammes Lines Lines.LocK L20.V01
open scoped RealInnerProductSpace
noncomputable section
abbrev Edge := Fin 40 × Fin 40
abbrev Region := List (Rg 40)
abbrev tab := Zone.Frame01.inst.T
abbrev bp : Edge := (1,35)
def qfun : Fin 40 → Fin 40 := ![35,8,19,10,37,26,25,27,1,9,3,33,32,31,16,20,14,24,38,2,15,28,39,30,17,6,5,7,21,29,23,13,12,11,36,0,34,4,18,22]
theorem invol : ∀ i, qfun (qfun i) = i := by decide +kernel
def perm : Equiv.Perm (Fin 40) := ⟨qfun,qfun,invol,invol⟩
theorem comm : Comm h40 perm := by change ∀ i, qfun (tau h40 i) = tau h40 (qfun i); decide +kernel
abbrev pid := Equiv.refl (Fin 40)
def act (p : Equiv.Perm (Fin 40)) (e : Edge) : Edge := (p e.1,p e.2)
def mateEdge (e : Edge) : Edge := (tau h40 e.1,tau h40 e.2)
def sameEdge (e f : Edge) : Bool := e == f || e == f.swap || e == mateEdge f || e == (mateEdge f).swap
def val (Z : Fin 20 → V) (e : Edge) : ℝ := ⟪lift h40 Z e.1,lift h40 Z e.2⟫ * 10^24
theorem same_val {e f : Edge} (h : sameEdge e f = true) (Z : Fin 20 → V) : val Z e = val Z f := by
  simp only [sameEdge, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h|h)|h)|h <;> subst e <;> simp [val, mateEdge, lift_tau, real_inner_comm]

def center (e : Edge) : ℤ := Tammes.Loc.K.gr tab e.1 e.2
def band : ℤ := 10518640403625163339991
def threshold : ℤ := center bp + 1143 * 10^18
def window (p : Equiv.Perm (Fin 40)) (L U : List Edge) (r : Rg 40) : Bool :=
  let e := (r.a,r.b)
  let x := act p e
  let l := center e - r.lo * 10^18
  let u := center e + (r.hi : ℤ) * 10^18
  ((edges.any fun f => sameEdge x f && decide (l ≤ center f - band)) ||
    (decide (l ≤ threshold) && L.any (sameEdge x))) &&
  ((edges.any fun f => sameEdge x f && decide (center f + band ≤ u)) ||
    (decide (threshold ≤ u) && U.any (sameEdge x)))

theorem from_window {Z : Fin 20 → V} {p : Equiv.Perm (Fin 40)} {L U : List Edge} {r : Rg 40}
    (h : window p L U r = true)
    (base : ∀ e ∈ edges, (center e : ℝ) - band ≤ val Z e ∧ val Z e ≤ (center e : ℝ) + band)
    (low : ∀ e ∈ L, (threshold : ℝ) ≤ val Z e) (high : ∀ e ∈ U, val Z e ≤ (threshold : ℝ)) :
    -((r.lo : ℝ) / 1000000) ≤ ⟪lift h40 Z (p r.a),lift h40 Z (p r.b)⟫ - prodT tab r.a r.b ∧
    ⟪lift h40 Z (p r.a),lift h40 Z (p r.b)⟫ - prodT tab r.a r.b ≤ (r.hi : ℝ) / 1000000 := by
  simp only [window, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  let e : Edge := (r.a,r.b)
  have t1 : (center e : ℝ) - r.lo * 10^18 ≤ val Z (act p e) := by
    rcases h.1 with ⟨f, hf, he, hd⟩ | ⟨hd,f,hf,he⟩
    · rw [same_val he]; exact le_trans (by exact_mod_cast hd) (base f hf).1
    · rw [same_val he]; exact le_trans (by exact_mod_cast hd) (low f hf)
  have t2 : val Z (act p e) ≤ (center e : ℝ) + r.hi * 10^18 := by
    rcases h.2 with ⟨f,hf,he,hd⟩ | ⟨hd,f,hf,he⟩
    · rw [same_val he]; exact le_trans (base f hf).2 (by exact_mod_cast hd)
    · rw [same_val he]; exact le_trans (high f hf) (by exact_mod_cast hd)
  simp only [e, val, act, center] at t1 t2
  unfold prodT
  constructor <;> linarith

def rot (f : Triple 40) : Triple 40 := (f.2.1,f.2.2,f.1)
def face (p : Equiv.Perm (Fin 40)) (f : Triple 40) : Triple 40 := (p f.1,p f.2.1,p f.2.2)
def cycles (f g : Triple 40) := f == g || f == rot g || f == rot (rot g)
theorem face_check : faces.all (fun f => faces.any (cycles (face perm f))) = true := by decide +kernel

def det (Y : Fin 40 → V) (f : Triple 40) := det3 (Y f.1) (Y f.2.1) (Y f.2.2)
theorem cycle_det (Y : Fin 40 → V) {f g : Triple 40} (h : cycles f g = true) : det Y f = det Y g := by
  simp only [cycles, Bool.or_eq_true, beq_iff_eq] at h
  have hr (m : Triple 40) : det Y (rot m) = det Y m := Tammes.det3_rot _ _ _
  rcases h with (h|h)|h <;> subst f <;> simp only [hr]

def Ori (Y : Fin 40 → V) := ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f ∈ faces, 0 < s * det Y f
theorem perm_ori {Y : Fin 40 → V} (h : Ori Y) : Ori (Y ∘ perm) := by
  obtain ⟨s,h1,h2⟩ := h
  refine ⟨s,h1,fun f hf => ?_⟩
  obtain ⟨g,hg,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp face_check f hf)
  change 0 < s * det Y (face perm f)
  rw [cycle_det Y hc]; exact h2 g hg

theorem to_region {p : Equiv.Perm (Fin 40)} {L U : List Edge} {b : Region} {Z : Fin 20 → V}
    (h : b.all (window p L U) = true) (hp : Comm h40 p)
    (ini : Near edges faces (prodT tab) ((band : ℝ) / 10^24) (lift h40 Z)) (o : Ori (lift h40 Z ∘ p))
    (low : ∀ e ∈ L, (threshold : ℝ) ≤ val Z e) (high : ∀ e ∈ U, val Z e ≤ (threshold : ℝ)) :
    NearR b 1000000 faces (prodT tab) (lift h40 (pull h40 p Z)) := by
  rw [← hp.lift Z]
  refine ⟨fun r hr => ?_, o⟩
  have base (e : Edge) (he : e ∈ edges) : (center e : ℝ) - band ≤ val Z e ∧ val Z e ≤ (center e : ℝ) + band := by
    have hb := abs_le.mp (ini.1 e he)
    unfold prodT at hb
    unfold val center
    constructor <;> linarith [hb.1, hb.2]
  have t := from_window (List.all_eq_true.mp h r hr) base low high
  exact ⟨t.1,fun _ => t.2⟩
end
end Zone.Cover01
