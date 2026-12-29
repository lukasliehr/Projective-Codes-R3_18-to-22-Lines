import Tammes.Model
import Tammes.Lib

/-! # Triangulations of the sphere as combinatorial objects (generic number `N` of vertices)

Every vertex has at least three neighbours. It is NOT assumed that a 3-cycle of edges is a face.

`T.edge x u`: `x u` is an edge; `T.turn x u` is the third vertex of the face left of the dart `x → u`. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Hull27
variable {N : ℕ}

abbrev AdjTable (N : ℕ) := Fin N → Fin N → Bool
def support (G : AdjTable N) : Finset (Fin N) := univ.filter fun i => ∃ j, G i j = true
@[simp] theorem mem_support {G : AdjTable N} {i} : i ∈ support G ↔ ∃ j, G i j = true := by simp [support]
def hood (G : AdjTable N) (i : Fin N) : Finset (Fin N) := univ.filter fun j => G i j = true
@[simp] theorem hood_mem {G : AdjTable N} {i j} : j ∈ hood G i ↔ G i j = true := by simp [hood]
def ClosedOn (G : AdjTable N) (s : Finset (Fin N)) (P : Fin N → Prop) : Prop :=
  ∀ x y, x ∈ s → y ∈ s → G x y = true → P x → P y
/-- `s` is connected in `G`. -/
def Linked (G : AdjTable N) (s : Finset (Fin N)) : Prop :=
  ∀ P, ClosedOn G s P → ∀ x ∈ s, P x → ∀ y ∈ s, P y

structure Atlas (N : ℕ) where
  edge : Fin N → Fin N → Prop
  turn : Fin N → Fin N → Fin N

namespace Atlas
variable {A : Atlas N} {x u y v z a b : Fin N}

def nbr (A : Atlas N) (x : Fin N) := univ.filter (A.edge x)
@[simp] theorem mem_nbr : u ∈ A.nbr x ↔ A.edge x u := by simp [nbr]

structure Arc (A : Atlas N) (x u y : Fin N) : Prop where
  edge : A.edge x u
  next : A.turn x u = y

/-- `x u y` is a face, in this cyclic order. -/
structure Tri (A : Atlas N) (x u y : Fin N) : Prop where
  a : A.Arc x u y
  b : A.Arc u y x
  c : A.Arc y x u

theorem Tri.rot (t : A.Tri x u y) : A.Tri u y x := ⟨t.b, t.c, t.a⟩

/-- The neighbours of a vertex form one cycle under `turn`. -/
def LocalCycle (A : Atlas N) : Prop :=
  ∀ u (P : Fin N → Prop), (∀ x, A.edge x u → P x → P (A.turn x u)) →
    ∀ x, A.edge x u → P x → ∀ y, A.edge y u → P y

/-- Every dart belongs to a triangle. -/
def Pure (A : Atlas N) : Prop := ∀ x u, A.edge x u → ∃ y, A.Tri x u y

structure Regular (A : Atlas N) : Prop where
  rev : ∀ {i j}, A.edge i j → A.edge j i
  ne : ∀ {i j}, A.edge i j → i ≠ j
  degree : ∀ i, 3 ≤ (A.nbr i).card
  cycle : A.LocalCycle
  pure : A.Pure

abbrev Route (N : ℕ) := List (Fin N × Fin N)
def hit (x u : Fin N) : ℝ := if x = u then 1 else 0
def flux (L : Route N) (i : Fin N) := (L.map fun e => hit e.1 i - hit e.2 i).sum
def mark (x u a b : Fin N) : ℝ := hit x a * hit u b - hit x b * hit u a
def wind (L : Route N) (a b : Fin N) := (L.map fun e => mark e.1 e.2 a b).sum
def Fits (A : Atlas N) (L : Route N) : Prop := ∀ e ∈ L, A.edge e.1 e.2

/-- The surface is a sphere: every closed route has a potential, constant on the faces, that jumps by the winding number at every
edge of the route (a form of the Jordan curve theorem). -/
def Fills (A : Atlas N) : Prop :=
  ∀ L : Route N, A.Fits L → (∀ i, flux L i = 0) →
    ∃ p : Fin N → Fin N → ℝ, ∀ a b, A.edge a b → p a b = p b (A.turn a b) ∧ p a b - p b a = wind L a b

structure Sphere (A : Atlas N) : Prop extends A.Regular where
  fill : A.Fills

theorem Regular.corner (h : A.Regular) (e : A.edge x u) : A.Tri x u (A.turn x u) := by
  obtain ⟨y, t⟩ := h.pure _ _ e; rw [t.a.next]; exact t
theorem Regular.pre (h : A.Regular) (e : A.edge u y) : ∃ x, A.Arc x u y := by
  obtain ⟨x, t⟩ := h.pure _ _ e; exact ⟨_, t.c⟩
theorem Regular.post (h : A.Regular) (e : A.edge x u) : A.edge u (A.turn x u) := (h.corner e).b.edge

theorem Regular.inj (h : A.Regular) (e : A.edge x u) (f : A.edge y u) (he : A.turn x u = A.turn y u) : x = y := by
  have a := (h.corner e).b.next
  rw [he, (h.corner f).b.next] at a
  exact a.symm

theorem Regular.no_small (h : A.Regular) (u : Fin N) (s : Finset (Fin N)) (hs : s.card ≤ 2) (hx : x ∈ s) (he : A.edge x u)
    (closed : ∀ i ∈ s, A.turn i u ∈ s) : False :=
  have sub : A.nbr u ⊆ s := fun j hj => h.cycle u (· ∈ s) (fun _ _ hi => closed _ hi) x he hx j (h.rev (mem_nbr.mp hj))
  have hle := (h.degree u).trans ((card_le_card sub).trans hs)
  by omega

theorem Regular.back (h : A.Regular) (e : A.edge x u) : A.turn x u ≠ x := fun he =>
  h.no_small u {x} (by simp) (by simp) e (fun i hi => by simp only [mem_singleton] at hi ⊢; rw [hi, he])

/-- The two faces at an edge have different third vertices. -/
theorem Arc.not_rev (e : A.Arc x u y) (h : A.Regular) (r : A.Arc y u x) : False :=
  h.no_small u {x, y} card_le_two (by simp) e.edge (by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> simp [e.next, r.next])

theorem Regular.sides (h : A.Regular) (e : A.edge x u) : A.turn x u ≠ A.turn u x := fun q =>
  (h.corner e).a.not_rev h (by have s := (h.corner (h.rev e)).c; rwa [← q] at s)

theorem trace_at (h : A.Regular) (p : Fin N → Fin N → ℝ) (turn : ∀ i j, A.edge i j → p i j = p j (A.turn i j))
    (w : Fin N) (s : Fin N → ℝ) (jump : ∀ i, A.edge i w → p w i - p i w = s i - s (A.turn i w))
    (hwx : A.edge w x) (hwy : A.edge w y) : p w x - s x = p w y - s y := by
  refine h.cycle w (fun i => p w x - s x = p w i - s i) ?_ x (h.rev hwx) rfl y (h.rev hwy)
  intro i hi e
  linarith [jump i hi, turn i w hi]

end Atlas

def relation (T : Atlas N) : AdjTable N := fun i j => decide (T.edge i j)
@[simp] theorem relation_hood (T : Atlas N) (i) : hood (relation T) i = T.nbr i := by ext j; simp [relation]
@[simp] theorem relation_edge {T : Atlas N} {i j} : relation T i j = true ↔ T.edge i j := decide_eq_true_iff

theorem relation_support {T : Atlas N} (h : T.Regular) : support (relation T) = univ := by
  refine eq_univ_of_forall (fun i => mem_support.mpr ?_)
  obtain ⟨j, hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (h.degree i))
  exact ⟨j, relation_edge.mpr (Atlas.mem_nbr.mp hj)⟩

end Tammes.Hull27
