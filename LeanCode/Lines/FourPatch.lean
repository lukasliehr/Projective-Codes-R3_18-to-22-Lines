import Lines.Model
import Tammes.DegCase
import Tammes.StarPatch

/-! A finite patch of oriented faces. Labels may coincide in the actual hull.
The checker balances the half-angles and the convexity and transfer terms on
the actual shared darts. No disjointness of the outside faces is required. -/

namespace Lines.Fours
open Tammes Hull27 CertK Star
abbrev Dart := Nat × Nat
abbrev Face := Nat × Nat × Nat
abbrev Link := Nat × List Nat
abbrev Sd := ℤ × ℤ × ℤ × ℤ
abbrev Var := Nat × Nat × Nat
abbrev Form := List (Var × ℤ)

def eval (V : Var → ℝ) : Form → ℝ
  | [] => 0
  | (x,a) :: l => a * V x + eval V l

theorem eval_append (V : Var → ℝ) (l k : Form) :
    eval V (l ++ k) = eval V l + eval V k := by
  induction l with
  | nil => simp [eval]
  | cons a l ih => simp [eval, ih, add_assoc]

def key (x : Var) : Nat := Nat.pair x.1 (Nat.pair x.2.1 x.2.2)

/-- Insert into an ordered coefficient vector, dropping zero entries. -/
def ins (x : Var) (a : ℤ) : Form → Form
  | [] => if a = 0 then [] else [(x,a)]
  | (y,b)::l =>
    if a = 0 then (y,b)::l else
    if x = y then if a+b = 0 then l else (x,a+b)::l
    else if key x < key y then (x,a)::(y,b)::l else (y,b)::ins x a l

theorem eval_ins (V : Var → ℝ) (x : Var) (a : ℤ) (l : Form) :
    eval V (ins x a l) = a * V x + eval V l := by
  induction l with
  | nil => by_cases h : a = 0 <;> simp [ins,h,eval]
  | cons p l ih =>
    obtain ⟨y,b⟩ := p
    by_cases h : a = 0
    · simp [ins,h,eval]
    by_cases k : x = y
    · subst y
      by_cases z : a + b = 0
      · have hb : b = -a := by omega
        simp [ins,h,z,eval,hb]
      · simp [ins,h,z,eval]; ring
    · by_cases j : key x < key y <;> simp [ins,h,k,j,eval,ih] <;> ring

def normal : Form → Form
  | [] => []
  | (x,a)::l => ins x a (normal l)

theorem eval_normal (V : Var → ℝ) (l : Form) : eval V (normal l) = eval V l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [normal,eval_ins,ih,eval]

def sideForm (e : Dart) (s : Sd) : Form :=
  [((0,e.1,e.2),s.1), ((1,e.1,e.2),s.2.1), ((2,e.1,e.2),s.2.2.1),
   ((3,min e.1 e.2,max e.1 e.2),s.2.2.2)]
def faceForm (f : Face) (r : Row) : Form :=
  sideForm (f.1,f.2.1) r.1 ++ sideForm (f.2.1,f.2.2) r.2.1 ++ sideForm (f.2.2,f.1) r.2.2.1
def pairForm (k : Nat) (a : ℤ) (e : Dart) : Form :=
  [((k,e.1,e.2),a), ((k,e.2,e.1),a)]
def starForm (p : Link) (w : ℤ) : Form := p.2.flatMap fun i => pairForm 0 w (p.1,i)

structure Data where
  faces : List (Face × Row)
  stars : List (Link × ℤ)
  convex : List (Dart × Nat × Nat)

def Data.balanced (D : Data) : Bool :=
  normal (D.faces.flatMap fun (f,r) => faceForm f r) ==
  normal ((D.stars.flatMap fun (p,w) => starForm p w) ++
    D.convex.flatMap fun (e,n,q) => pairForm 1 n e ++ pairForm 2 q e)

noncomputable section
open scoped Classical
variable {N : Nat} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}
variable (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Nat → Fin N)

def val (c0 : ℝ) (R g : Fin N → Fin N → ℝ) (v : Nat → Fin N) (k : Var) : ℝ :=
  let rad := R (v k.2.1) (v k.2.2)
  let a := g (v k.2.1) (v k.2.2)
  let o := om rad a
  let x := xs c0 rad a
  match k.1 with
  | 0 => o
  | 1 => x * o
  | 2 => x^2 * o
  | _ => x

local notation "V₀" => val c0 R g v

include H in
theorem eval_side (e : Dart) (a : Sd) (he : T.edge (v e.1) (v e.2)) :
    eval V₀ (sideForm e a) = side c0 a.1 a.2.1 a.2.2.1 a.2.2.2
      (R (v e.1) (v e.2)) (g (v e.1) (v e.2)) := by
  have rev : xs c0 (R (v e.2) (v e.1)) (g (v e.2) (v e.1)) =
      xs c0 (R (v e.1) (v e.2)) (g (v e.1) (v e.2)) := by
    unfold xs; rw [H.toMetric.prd_rev H.reg he]
  rcases le_total e.1 e.2 with h | h
  · simp [sideForm,eval,val,side,min_eq_left h,max_eq_right h]; ring
  · simp [sideForm,eval,val,side,min_eq_right h,max_eq_left h,rev]; ring

include H s in
theorem eval_face (f : Face) (r : Row) (t : T.Tri (v f.1) (v f.2.1) (v f.2.2))
    (ok : Holds c0 r) : eval V₀ (faceForm f r) ≤ (r.2.2.2 : ℝ) / 65536 := by
  have b := ok _ _ _ _ (H.toMetric.tile H.reg s t)
  have r1 := H.toMetric.R_tri t
  have r2 := (H.toMetric.R_tri t.rot).trans r1
  simp only [faceForm,eval_append,eval_side H v (f.1,f.2.1) r.1 t.xu,eval_side H v (f.2.1,f.2.2) r.2.1 t.uy,
    eval_side H v (f.2.2,f.1) r.2.2.1 t.yx,r1,r2]
  convert b using 1 <;> norm_num

include H s in
theorem eval_conv (hc : c0 < 1) (e : Dart) (n q : Nat) (he : T.edge (v e.1) (v e.2)) :
    0 ≤ eval V₀ (pairForm 1 n e ++ pairForm 2 q e) := by
  let K : Hyp T c0 Y R g 0 0 (fun _ => 0) :=
    ⟨H.reg,H.toMetric,s,hc,le_rfl,le_rfl,fun _ => le_rfl,fun _ => zero_le_one⟩
  have a := K.rho_pair (m := 0) (E := ((n : ℤ),(q : ℤ),0)) he
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  simp [rho,Ed.rev,oo,xx] at a
  simp [pairForm,eval_append,eval,val]
  linarith only [a]

def angle (p : Link) : ℝ :=
  (p.2.map fun i => om (R (v p.1) (v i)) (g (v p.1) (v i)) +
    om (R (v i) (v p.1)) (g (v i) (v p.1))).sum

theorem eval_star (p : Link) (w : ℤ) : eval V₀ (starForm p w) = w * angle (R := R) (g := g) v p := by
  obtain ⟨i,l⟩ := p
  induction l with
  | nil => simp [starForm,angle,eval]
  | cons j l ih =>
    simp only [starForm,List.flatMap_cons,eval_append,pairForm,eval,val,angle,
      List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at ih ⊢
    rw [ih]; ring

theorem sum_flat {α} (V : Var → ℝ) (l : List α) (F : α → Form) :
    eval V (l.flatMap F) = (l.map fun a => eval V (F a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [eval_append,ih]

theorem sum_le {α} {f g : α → ℝ} (l : List α) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

include H s in
/-- The arithmetic and geometric premises of a patch contradiction. -/
theorem Data.exclude (D : Data) (hc : c0 < 1) (bal : D.balanced = true)
    (gap : (D.faces.map fun p => (p.2.2.2.2 : ℝ) / 65536).sum <
           (D.stars.map fun p => (p.2 : ℝ) * (2 * Real.pi)).sum)
    (rows : ∀ p ∈ D.faces, Holds c0 p.2)
    (faces : ∀ p ∈ D.faces, T.Tri (v p.1.1) (v p.1.2.1) (v p.1.2.2))
    (stars : ∀ p ∈ D.stars, angle (R := R) (g := g) v p.1 = 2 * Real.pi)
    (edges : ∀ p ∈ D.convex, T.edge (v p.1.1) (v p.1.2)) : False := by
  have eq := congrArg (eval V₀) (beq_iff_eq.mp bal)
  simp only [eval_normal,eval_append,sum_flat] at eq
  have F := sum_le D.faces fun p hp => eval_face H s v p.1 p.2 (faces p hp) (rows p hp)
  have S := sum_le D.stars fun p hp => le_of_eq ((eval_star (c0 := c0) v p.1 p.2).trans
    (congrArg (fun z : ℝ => (p.2 : ℝ) * z) (stars p hp))).symm
  have C := sum_le D.convex fun p hp => eval_conv H s v hc p.1 p.2.1 p.2.2 (edges p hp)
  simp only [List.map_const', List.sum_replicate, nsmul_zero] at C
  simp only [eval_append] at C
  linarith only [eq,F,S,C,gap]

end
end Lines.Fours
