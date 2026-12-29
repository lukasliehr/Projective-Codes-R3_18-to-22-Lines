import Lines.Low3HubK
import Lines.Ess3Cfg
import Lines.DegLab

/-! # Two antipodal vertices of degree 3: classes and codes

`Z`: a vertex of degree 3 and its antipode, `U`: their six neighbours. `fan T U v`: the tiles with the corner `v` whose other corners are in `U`. A vertex outside of `Z` and `U` has at most one such tile, because the
vertices of `U` have degree at least 5; those with one are the six tips behind the rim edges. `HubZ`: the facts about `Z` and `U` that are used. `hub_cfg`: the classes and codes of `Lines/Low3HubK` fit (`Low3.Cfg`).
`hub_sum`: the sum of the bounds `m` of the classes. -/

noncomputable section
namespace Lines.Low3
open Finset Tammes Hull27 Hull27.Atlas
open Lines.Ess3 (fan mem_fan sg_edge sg_inj sg_ne sg_two sg_pre left_iff right_iff shape0 shape1)
open scoped Classical RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {Z U : Finset (Fin N)}

/-- the facts about the two vertices `Z` of degree 3 and their neighbours `U` -/
structure HubZ (T : Atlas N) (Z U : Finset (Fin N)) : Prop where
  reg : T.Regular
  cZ : Z.card = 2
  cU : U.card = 6
  dis : ∀ v ∈ Z, v ∉ U
  nb : ∀ c ∈ Z, ∀ v, T.edge c v → v ∈ U
  deg3 : ∀ c ∈ Z, (T.nbr c).card = 3
  five : ∀ u ∈ U, 5 ≤ (T.nbr u).card
  one : ∀ u ∈ U, ((T.nbr u).filter (· ∈ Z)).card = 1
  two : ∀ u ∈ U, ((T.nbr u).filter (· ∈ U)).card = 2
  rim : ∀ x ∈ U, ∀ u ∈ U, T.edge x u → (T.turn x u ∈ Z ↔ T.turn u x ∉ Z)
  no : ∀ x ∈ U, ∀ u ∈ U, ∀ y ∈ U, T.Tri x u y → False
  tips : ∀ v, v ∉ Z → v ∉ U → (fan T U v).card ≤ 1

/-- the code of an edge between `U` and the rest; `L`, `R`: the tile on the left, on the right has two corners in `U` -/
def tc (L R : Prop) : ℕ := if L then 4 else if R then 5 else 6
def hcl (T : Atlas N) (Z U : Finset (Fin N)) (v : Fin N) : ℕ := if v ∈ Z then 0 else if v ∈ U then 1 else if (fan T U v).card = 1 then 2 else 3
def hco (T : Atlas N) (Z U : Finset (Fin N)) (x u : Fin N) : ℕ :=
  if x ∈ Z ∨ u ∈ Z then 0 else if x ∈ U ∧ u ∈ U then (if T.turn x u ∈ Z then 2 else 3) else if x ∈ U ∨ u ∈ U then tc (T.turn x u ∈ U) (T.turn u x ∈ U) else 6

section tc
variable {L R : Prop}
theorem tc_L (h : L) : tc L R = 4 := by unfold tc; rw [if_pos h]
theorem tc_R (h : ¬ L) (q : R) : tc L R = 5 := by unfold tc; rw [if_neg h, if_pos q]
theorem tc_N (h : ¬ L) (q : ¬ R) : tc L R = 6 := by unfold tc; rw [if_neg h, if_neg q]
theorem tc_mem (L R : Prop) : tc L R = 4 ∨ tc L R = 5 ∨ tc L R = 6 := by unfold tc; split_ifs <;> simp
theorem tc_F (R : Prop) (h : ¬ L) : tc L R = 5 ∨ tc L R = 6 := by unfold tc; rw [if_neg h]; split_ifs <;> simp
theorem tc_swap (nb : ¬ (L ∧ R)) : knd (tc R L) = knd (tc L R) ∧ (hub.un (knd (tc L R)) = false → odd (tc R L) = !odd (tc L R)) := by
  by_cases h : L <;> by_cases q : R
  · exact absurd ⟨h, q⟩ nb
  · rw [tc_L h, tc_R q h]; exact ⟨rfl, by decide⟩
  · rw [tc_R h q, tc_L q]; exact ⟨rfl, by decide⟩
  · rw [tc_N h q, tc_N q h]; exact ⟨rfl, by decide⟩
end tc

theorem co_z {x u : Fin N} (h : x ∈ Z ∨ u ∈ Z) : hco T Z U x u = 0 := by unfold hco; rw [if_pos h]
theorem co_uu {x u : Fin N} (h : ¬ (x ∈ Z ∨ u ∈ Z)) (hx : x ∈ U) (hu : u ∈ U) : hco T Z U x u = if T.turn x u ∈ Z then 2 else 3 := by unfold hco; rw [if_neg h, if_pos ⟨hx, hu⟩]
theorem co_uo {x u : Fin N} (h : ¬ (x ∈ Z ∨ u ∈ Z)) (hx : x ∈ U) (hu : u ∉ U) : hco T Z U x u = tc (T.turn x u ∈ U) (T.turn u x ∈ U) := by
  unfold hco; rw [if_neg h, if_neg fun q => hu q.2, if_pos (Or.inl hx)]
theorem co_ou {x u : Fin N} (h : ¬ (x ∈ Z ∨ u ∈ Z)) (hx : x ∉ U) (hu : u ∈ U) : hco T Z U x u = tc (T.turn x u ∈ U) (T.turn u x ∈ U) := by
  unfold hco; rw [if_neg h, if_neg fun q => hx q.1, if_pos (Or.inr hu)]
theorem co_oo {x u : Fin N} (h : ¬ (x ∈ Z ∨ u ∈ Z)) (hx : x ∉ U) (hu : u ∉ U) : hco T Z U x u = 6 := by
  unfold hco; rw [if_neg h, if_neg fun q => hx q.1, if_neg fun q => q.elim hx hu]

/-- **At a vertex of degree at least 5 the two tips next to a neighbour `c` are different** -/
theorem tip_ne (r : T.Regular) {a c : Fin N} (e : T.edge a c) (h5 : 5 ≤ (T.nbr a).card) : T.turn a (T.turn a c) ≠ T.turn (T.turn c a) a := fun q => by
  have tA := r.corner e
  have tD := r.corner (sg_edge r e)
  have n1 : T.turn (T.turn a (T.turn a c)) a = T.turn a c := tD.rot.rot.a.next
  have n2 : T.turn (T.turn a c) a = c := tA.rot.rot.a.next
  have sub : T.nbr a ⊆ {c, T.turn c a, T.turn a (T.turn a c), T.turn a c} := fun y hy =>
    r.cycle a (· ∈ ({c, T.turn c a, T.turn a (T.turn a c), T.turn a c} : Finset (Fin N))) (fun x _ hx => by
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with h | h | h | h
      · rw [h]; exact Or.inr (Or.inl rfl)
      · rw [h, ← q]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [h, n1]; exact Or.inr (Or.inr (Or.inr rfl))
      · rw [h, n2]; exact Or.inl rfl) c (r.rev e) (mem_insert_self _ _) y (r.rev (mem_nbr.mp hy))
  have := (card_le_card sub).trans card_le_four
  omega

namespace HubZ
variable (B : HubZ T Z U)
include B

set_option linter.unusedSectionVars false in
theorem kinds3 (v : Fin N) : v ∈ Z ∨ (v ∉ Z ∧ v ∈ U) ∨ (v ∉ Z ∧ v ∉ U) := by
  by_cases h : v ∈ Z
  · exact Or.inl h
  · by_cases q : v ∈ U
    · exact Or.inr (Or.inl ⟨h, q⟩)
    · exact Or.inr (Or.inr ⟨h, q⟩)
theorem uz {v : Fin N} (h : v ∈ U) : v ∉ Z := fun q => B.dis v q h

/-- no edge between `U` and the rest has two such tiles -/
theorem not2 {v u : Fin N} (hZ : v ∉ Z) (hU : v ∉ U) (e : T.edge v u) (hu : u ∈ U) : ¬ (T.turn v u ∈ U ∧ T.turn u v ∈ U) := fun h => by
  have a := (left_iff B.reg e hu).mp h.1
  obtain ⟨w, hw, q⟩ := (right_iff B.reg e hu).mp h.2
  have : w = u := card_le_one.mp (B.tips v hZ hU) _ hw _ a
  rw [this] at q
  exact sg_ne B.reg e q

theorem fan_u {v : Fin N} (hv : v ∈ U) : fan T U v = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro u hu
  obtain ⟨e, c, d⟩ := mem_fan.mp hu
  exact B.no _ hv _ c _ d (B.reg.corner e)
theorem fan_z {v : Fin N} (hv : v ∈ Z) : (fan T U v).card = 3 := by
  rw [← B.deg3 v hv]; congr 1
  ext u; rw [mem_fan, mem_nbr]
  exact ⟨fun h => h.1, fun e => ⟨e, B.nb v hv u e, B.nb v hv _ (sg_edge B.reg e)⟩⟩

theorem cases4 (v : Fin N) : (v ∈ Z ∧ hcl T Z U v = 0) ∨ (v ∉ Z ∧ v ∈ U ∧ hcl T Z U v = 1) ∨ (v ∉ Z ∧ v ∉ U ∧ (fan T U v).card = 1 ∧ hcl T Z U v = 2) ∨
    (v ∉ Z ∧ v ∉ U ∧ (fan T U v).card = 0 ∧ hcl T Z U v = 3) := by
  rcases B.kinds3 v with h | ⟨h, q⟩ | ⟨h, q⟩
  · exact Or.inl ⟨h, by unfold hcl; rw [if_pos h]⟩
  · exact Or.inr (Or.inl ⟨h, q, by unfold hcl; rw [if_neg h, if_pos q]⟩)
  · have k := B.tips v h q
    have c : (fan T U v).card = 1 ∨ (fan T U v).card = 0 := by omega
    rcases c with c | c
    · exact Or.inr (Or.inr (Or.inl ⟨h, q, c, by unfold hcl; rw [if_neg h, if_neg q, if_pos c]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, q, c, by unfold hcl; rw [if_neg h, if_neg q, if_neg (by rw [c]; decide)]⟩))

omit B in
theorem nz {x u : Fin N} (hx : x ∉ Z) (hu : u ∉ Z) : ¬ (x ∈ Z ∨ u ∈ Z) := fun h => h.elim hx hu

/-! ### The fields of `Cfg` -/
theorem code_rev {x u : Fin N} (e : T.edge x u) : knd (hco T Z U u x) = knd (hco T Z U x u) ∧ (hub.un (knd (hco T Z U x u)) = false → odd (hco T Z U u x) = !odd (hco T Z U x u)) := by
  rcases B.kinds3 x with hx | ⟨hx, qx⟩ | ⟨hx, qx⟩
  · rw [co_z (Or.inl hx), co_z (Or.inr hx)]; exact ⟨rfl, by decide⟩
  · rcases B.kinds3 u with hu | ⟨hu, qu⟩ | ⟨hu, qu⟩
    · rw [co_z (Or.inl hu), co_z (Or.inr hu)]; exact ⟨rfl, by decide⟩
    · rw [co_uu (nz hx hu) qx qu, co_uu (nz hu hx) qu qx]
      have s := B.rim x qx u qu e
      by_cases h : T.turn x u ∈ Z
      · rw [if_pos h, if_neg (s.mp h)]; exact ⟨rfl, by decide⟩
      · rw [if_neg h, if_pos (by by_contra q; exact h (s.mpr q))]; exact ⟨rfl, by decide⟩
    · rw [co_uo (nz hx hu) qx qu, co_ou (nz hu hx) qu qx]
      exact tc_swap fun h => B.not2 hu qu (B.reg.rev e) qx ⟨h.2, h.1⟩
  · rcases B.kinds3 u with hu | ⟨hu, qu⟩ | ⟨hu, qu⟩
    · rw [co_z (Or.inl hu), co_z (Or.inr hu)]; exact ⟨rfl, by decide⟩
    · rw [co_ou (nz hx hu) qx qu, co_uo (nz hu hx) qu qx]
      exact tc_swap (B.not2 hx qx e qu)
    · rw [co_oo (nz hx hu) qx qu, co_oo (nz hu hx) qu qx]; exact ⟨rfl, by decide⟩

theorem code_mem (x u : Fin N) : hco T Z U x u = 0 ∨ hco T Z U x u = 2 ∨ hco T Z U x u = 3 ∨ hco T Z U x u = 4 ∨ hco T Z U x u = 5 ∨ hco T Z U x u = 6 := by
  rcases B.kinds3 x with hx | ⟨hx, qx⟩ | ⟨hx, qx⟩
  · exact Or.inl (co_z (Or.inl hx))
  · rcases B.kinds3 u with hu | ⟨hu, qu⟩ | ⟨hu, qu⟩
    · exact Or.inl (co_z (Or.inr hu))
    · rw [co_uu (nz hx hu) qx qu]; split_ifs <;> simp
    · rw [co_uo (nz hx hu) qx qu]; rcases tc_mem (T.turn x u ∈ U) (T.turn u x ∈ U) with h | h | h <;> rw [h] <;> simp
  · rcases B.kinds3 u with hu | ⟨hu, qu⟩ | ⟨hu, qu⟩
    · exact Or.inl (co_z (Or.inr hu))
    · rw [co_ou (nz hx hu) qx qu]; rcases tc_mem (T.turn x u ∈ U) (T.turn u x ∈ U) with h | h | h <;> rw [h] <;> simp
    · rw [co_oo (nz hx hu) qx qu]; simp
theorem code_lt (x u : Fin N) : knd (hco T Z U x u) < 4 := by rcases B.code_mem x u with h | h | h | h | h | h <;> rw [h] <;> decide

omit B in
theorem hcod_comm (a b : ℕ) : hcod a b = hcod b a := by rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> rfl

/-- an edge from a vertex `v` outside to `u` in `U` -/
theorem tc_cod {v u : Fin N} (hZ : v ∉ Z) (hU : v ∉ U) (e : T.edge v u) (hu : u ∈ U) :
    tc (T.turn v u ∈ U) (T.turn u v ∈ U) ∈ hcod (hcl T Z U v) 1 ∧ tc (T.turn u v ∈ U) (T.turn v u ∈ U) ∈ hcod (hcl T Z U v) 1 := by
  rcases B.cases4 v with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, q⟩ | ⟨-, -, k, q⟩
  · exact absurd h hZ
  · exact absurd h hU
  · rw [q]
    constructor
    · rcases tc_mem (T.turn v u ∈ U) (T.turn u v ∈ U) with h | h | h <;> rw [h] <;> decide
    · rcases tc_mem (T.turn u v ∈ U) (T.turn v u ∈ U) with h | h | h <;> rw [h] <;> decide
  · obtain ⟨h1, h2⟩ := shape0 B.reg k e hu
    rw [q, tc_N h1 h2, tc_N h2 h1]; decide

theorem cl_u {v : Fin N} (h : v ∈ U) : hcl T Z U v = 1 := by unfold hcl; rw [if_neg (B.uz h), if_pos h]
omit B in
theorem cl_z {v : Fin N} (h : v ∈ Z) : hcl T Z U v = 0 := by unfold hcl; rw [if_pos h]
theorem cl_o {v : Fin N} (h : v ∉ Z) (q : v ∉ U) : hcl T Z U v = 2 ∨ hcl T Z U v = 3 := by
  rcases B.cases4 v with ⟨a, -⟩ | ⟨-, a, -⟩ | ⟨-, -, -, a⟩ | ⟨-, -, -, a⟩
  · exact absurd a h
  · exact absurd a q
  · exact Or.inl a
  · exact Or.inr a

theorem code_cod {x u : Fin N} (e : T.edge x u) : hco T Z U x u ∈ hcod (hcl T Z U x) (hcl T Z U u) := by
  rcases B.kinds3 x with hx | ⟨hx, qx⟩ | ⟨hx, qx⟩
  · rw [co_z (Or.inl hx), cl_z hx, B.cl_u (B.nb x hx u e)]; decide
  · rcases B.kinds3 u with hu | ⟨hu, qu⟩ | ⟨hu, qu⟩
    · rw [co_z (Or.inr hu), cl_z hu, B.cl_u qx]; decide
    · rw [co_uu (nz hx hu) qx qu, B.cl_u qx, B.cl_u qu]; split_ifs <;> decide
    · rw [co_uo (nz hx hu) qx qu, B.cl_u qx, hcod_comm]; exact (B.tc_cod hu qu (B.reg.rev e) qx).2
  · rcases B.kinds3 u with hu | ⟨hu, qu⟩ | ⟨hu, qu⟩
    · exact absurd (B.nb u hu x (B.reg.rev e)) qx
    · rw [co_ou (nz hx hu) qx qu, B.cl_u qu]; exact (B.tc_cod hx qx e qu).1
    · rw [co_oo (nz hx hu) qx qu]
      rcases B.cl_o hx qx with a | a <;> rcases B.cl_o hu qu with b | b <;> rw [a, b] <;> decide

theorem code_sum {x u y : Fin N} (t : T.Tri x u y) : sumOK hub (hco T Z U x u) (hco T Z U u y) (hco T Z U y x) = true := by
  have r := B.reg
  -- a corner in `Z`
  have A : ∀ x u y, T.Tri x u y → x ∈ Z → sumOK hub (hco T Z U x u) (hco T Z U u y) (hco T Z U y x) = true := by
    intro x u y t hx
    have hu := B.nb x hx u t.xu
    have hy := B.nb x hx y (r.rev t.yx)
    have n : T.turn u y = x := t.b.next
    rw [co_z (Or.inl hx), co_z (Or.inr hx), co_uu (nz (B.uz hu) (B.uz hy)) hu hy, n, if_pos hx]; decide
  -- two corners in `U`
  have C : ∀ x u y, T.Tri x u y → x ∈ U → u ∈ U → y ∉ Z → y ∉ U → sumOK hub (hco T Z U x u) (hco T Z U u y) (hco T Z U y x) = true := by
    intro x u y t hx hu hy qy
    have n1 : T.turn x u = y := t.a.next
    have n2 : T.turn u y = x := t.b.next
    have n3 : T.turn y x = u := t.c.next
    rw [co_uu (nz (B.uz hx) (B.uz hu)) hx hu, co_uo (nz (B.uz hu) hy) hu qy, co_ou (nz hy (B.uz hx)) qy hx, n1, if_neg hy, tc_L (by rw [n2]; exact hx), tc_L (by rw [n3]; exact hu)]; decide
  -- one corner in `U`
  have O : ∀ x u y, T.Tri x u y → x ∈ U → u ∉ Z → u ∉ U → y ∉ Z → y ∉ U → sumOK hub (hco T Z U x u) (hco T Z U u y) (hco T Z U y x) = true := by
    intro x u y t hx hu qu hy qy
    have n1 : T.turn x u = y := t.a.next
    have n3 : T.turn y x = u := t.c.next
    rw [co_uo (nz (B.uz hx) hu) hx qu, co_oo (nz hu hy) qu qy, co_ou (nz hy (B.uz hx)) qy hx]
    rcases tc_F (T.turn u x ∈ U) (show ¬ T.turn x u ∈ U by rw [n1]; exact qy) with p | p <;> rcases tc_F (T.turn x y ∈ U) (show ¬ T.turn y x ∈ U by rw [n3]; exact qu) with q | q <;> rw [p, q] <;> decide
  have rot : ∀ e f g, sumOK hub f g e = true → sumOK hub e f g = true := fun e f g h => by
    unfold sumOK at h ⊢
    rwa [show hub.val.getD e 0 + hub.val.getD f 0 + hub.val.getD g 0 = hub.val.getD f 0 + hub.val.getD g 0 + hub.val.getD e 0 by ring]
  rcases B.kinds3 x with hx | ⟨hx, qx⟩ | ⟨hx, qx⟩
  · exact A x u y t hx
  all_goals rcases B.kinds3 u with hu | ⟨hu, qu⟩ | ⟨hu, qu⟩
  · exact rot _ _ _ (A u y x t.rot hu)
  · rcases B.kinds3 y with hy | ⟨hy, qy⟩ | ⟨hy, qy⟩
    · exact rot _ _ _ (rot _ _ _ (A y x u t.rot.rot hy))
    · exact (B.no x qx u qu y qy t).elim
    · exact C x u y t qx qu hy qy
  · rcases B.kinds3 y with hy | ⟨hy, qy⟩ | ⟨hy, qy⟩
    · exact rot _ _ _ (rot _ _ _ (A y x u t.rot.rot hy))
    · exact rot _ _ _ (rot _ _ _ (C y x u t.rot.rot qy qx hu qu))
    · exact O x u y t qx hu qu hy qy
  · exact rot _ _ _ (A u y x t.rot hu)
  · rcases B.kinds3 y with hy | ⟨hy, qy⟩ | ⟨hy, qy⟩
    · exact rot _ _ _ (rot _ _ _ (A y x u t.rot.rot hy))
    · exact rot _ _ _ (C u y x t.rot qu qy hx qx)
    · exact rot _ _ _ (O u y x t.rot qu hy qy hx qx)
  · rcases B.kinds3 y with hy | ⟨hy, qy⟩ | ⟨hy, qy⟩
    · exact rot _ _ _ (rot _ _ _ (A y x u t.rot.rot hy))
    · exact rot _ _ _ (rot _ _ _ (O y x u t.rot.rot qy hx qx hu qu))
    · rw [co_oo (nz hx hu) qx qu, co_oo (nz hu hy) qu qy, co_oo (nz hy hx) qy qx]; decide

/-- the kinds of the edges at a vertex of `U` -/
theorem knd_u {v u : Fin N} (hv : v ∈ U) : (knd (hco T Z U v u) = 0 ↔ u ∈ Z) ∧ (knd (hco T Z U v u) = 1 ↔ u ∈ U) ∧
    (knd (hco T Z U v u) = 2 ↔ u ∉ Z ∧ u ∉ U ∧ (T.turn v u ∈ U ∨ T.turn u v ∈ U)) := by
  have hz := B.uz hv
  rcases B.kinds3 u with hu | ⟨hu, qu⟩ | ⟨hu, qu⟩
  · rw [co_z (Or.inr hu)]
    exact ⟨⟨fun _ => hu, fun _ => rfl⟩, ⟨fun h => absurd h (by decide), fun h => absurd h (B.dis u hu)⟩, ⟨fun h => absurd h (by decide), fun h => absurd hu h.1⟩⟩
  · rw [co_uu (nz hz hu) hv qu]
    have k : knd (if T.turn v u ∈ Z then 2 else 3) = 1 := by split_ifs <;> rfl
    rw [k]
    exact ⟨⟨fun h => absurd h (by decide), fun h => absurd h hu⟩, ⟨fun _ => qu, fun _ => rfl⟩, ⟨fun h => absurd h (by decide), fun h => absurd qu h.2.1⟩⟩
  · rw [co_uo (nz hz hu) hv qu]
    by_cases h : T.turn v u ∈ U ∨ T.turn u v ∈ U
    · have k : knd (tc (T.turn v u ∈ U) (T.turn u v ∈ U)) = 2 := by
        by_cases p : T.turn v u ∈ U
        · rw [tc_L p]; rfl
        · rw [tc_R p (h.resolve_left p)]; rfl
      rw [k]
      exact ⟨⟨fun h => absurd h (by decide), fun h => absurd h hu⟩, ⟨fun h => absurd h (by decide), fun h => absurd h qu⟩, ⟨fun _ => ⟨hu, qu, h⟩, fun _ => rfl⟩⟩
    · have k : knd (tc (T.turn v u ∈ U) (T.turn u v ∈ U)) = 3 := by rw [tc_N (fun p => h (Or.inl p)) fun p => h (Or.inr p)]; rfl
      rw [k]
      exact ⟨⟨fun h => absurd h (by decide), fun h => absurd h hu⟩, ⟨fun h => absurd h (by decide), fun h => absurd h qu⟩, ⟨fun h => absurd h (by decide), fun q => absurd q.2.2 h⟩⟩

/-- a vertex of `U` has exactly two edges to its tips -/
theorem tips_u {v : Fin N} (hv : v ∈ U) : ((T.nbr v).filter fun u => knd (hco T Z U v u) = 2).card = 2 := by
  have r := B.reg
  obtain ⟨c, hc⟩ := card_eq_one.mp (B.one v hv)
  have mz : ∀ u, T.edge v u → u ∈ Z → u = c := fun u e h => by
    have : u ∈ (T.nbr v).filter (· ∈ Z) := mem_filter.mpr ⟨mem_nbr.mpr e, h⟩
    rw [hc] at this; exact mem_singleton.mp this
  have cm : c ∈ (T.nbr v).filter (· ∈ Z) := by rw [hc]; exact mem_singleton_self c
  obtain ⟨cn, cz⟩ := mem_filter.mp cm
  have ec : T.edge v c := mem_nbr.mp cn
  -- the neighbours in the order `b`, `c`, `d`, `t1`, .., `t2`
  obtain ⟨d, hd⟩ : ∃ d, d = T.turn v c := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = T.turn c v := ⟨_, rfl⟩
  have ed : T.edge v d := by rw [hd]; exact sg_edge r ec
  have pb := sg_pre r ec
  rw [← hb] at pb
  have du : d ∈ U := by rw [hd]; exact B.nb c cz _ (r.corner ec).uy
  have bu : b ∈ U := by rw [hb]; exact B.nb c cz _ (sg_edge r (r.rev ec))
  have bd : b ≠ d := by rw [hb, hd]; exact (r.sides ec).symm
  have mu : ∀ u, T.edge v u → u ∈ U → u = b ∨ u = d := fun u e h => by
    have s : ({b, d} : Finset (Fin N)) = (T.nbr v).filter (· ∈ U) := by
      refine eq_of_subset_of_card_le (fun i hi => ?_) (by rw [B.two v hv, card_pair bd])
      rcases mem_insert.mp hi with q | q
      · rw [q]; exact mem_filter.mpr ⟨mem_nbr.mpr pb.1, bu⟩
      · rw [mem_singleton.mp q]; exact mem_filter.mpr ⟨mem_nbr.mpr ed, du⟩
    have : u ∈ ({b, d} : Finset (Fin N)) := by rw [s]; exact mem_filter.mpr ⟨mem_nbr.mpr e, h⟩
    rcases mem_insert.mp this with q | q
    · exact Or.inl q
    · exact Or.inr (mem_singleton.mp q)
  obtain ⟨t1, h1⟩ : ∃ t, t = T.turn v d := ⟨_, rfl⟩
  obtain ⟨t2, h2⟩ : ∃ t, t = T.turn b v := ⟨_, rfl⟩
  have e1 : T.edge v t1 := by rw [h1]; exact sg_edge r ed
  have p2 := sg_pre r pb.1
  rw [← h2] at p2
  have ne : t1 ≠ t2 := by rw [h1, h2, hd, hb]; exact tip_ne r ec (B.five v hv)
  have u1 : t1 ∉ U := fun h => B.no v hv d du t1 h (by rw [h1]; exact r.corner ed)
  have u2 : t2 ∉ U := fun h => B.no v hv t2 h b bu (by have := r.corner p2.1; rwa [p2.2] at this)
  have z1 : t1 ∉ Z := fun h => sg_two r ec (by rw [← hd, ← h1]; exact mz t1 e1 h)
  have z2 : t2 ∉ Z := fun h => bd (by rw [← p2.2, mz t2 p2.1 h, hd])
  have s : ((T.nbr v).filter fun u => knd (hco T Z U v u) = 2) = {t1, t2} := by
    ext u
    rw [mem_filter, mem_nbr, mem_insert, mem_singleton, (B.knd_u hv).2.2]
    constructor
    · rintro ⟨e, hz, hu, h | h⟩
      · rcases mu _ (sg_edge r e) h with q | q
        · exact Or.inr (sg_inj r e p2.1 (q.trans p2.2.symm))
        · exact absurd (by rw [sg_inj r e ec (q.trans hd)]; exact cz) hz
      · have p := sg_pre r e
        rcases mu _ p.1 h with q | q
        · have : u = c := by rw [← p.2, q, pb.2]
          exact absurd (by rw [this]; exact cz) hz
        · exact Or.inl (by rw [← p.2, q, h1])
    · rintro (h | h)
      · rw [h]
        refine ⟨e1, z1, u1, Or.inr ?_⟩
        have : T.turn t1 v = d := by rw [h1]; exact (r.corner ed).c.next
        rw [this]; exact du
      · rw [h]; exact ⟨p2.1, z2, u2, Or.inl (by rw [p2.2]; exact bu)⟩
  rw [s, card_pair ne]

/-- a tip has exactly two edges to its rim edge -/
theorem tips_w {v : Fin N} (hZ : v ∉ Z) (hU : v ∉ U) (c : (fan T U v).card = 1) : ((T.nbr v).filter fun u => knd (hco T Z U v u) = 2).card = 2 := by
  have r := B.reg
  obtain ⟨w, ew, cw, dw, ne, all⟩ := shape1 r c
  have s : ((T.nbr v).filter fun u => knd (hco T Z U v u) = 2) = {w, T.turn v w} := by
    ext u
    rw [mem_filter, mem_nbr, mem_insert, mem_singleton]
    constructor
    · rintro ⟨e, h⟩
      rcases B.kinds3 u with hu | ⟨hu, qu⟩ | ⟨hu, qu⟩
      · exact absurd (B.nb u hu v (r.rev e)) hU
      · obtain ⟨L, R⟩ := all u e qu
        by_contra n
        rw [not_or] at n
        rw [co_ou (nz hZ hu) hU qu, tc_N (fun h => n.1 (L.mp h)) fun h => n.2 (R.mp h)] at h
        exact absurd h (by decide)
      · rw [co_oo (nz hZ hu) hU qu] at h; exact absurd h (by decide)
    · intro h
      have ed : T.edge v u ∧ u ∈ U := by
        rcases h with h | h
        · rw [h]; exact ⟨ew, cw⟩
        · rw [h]; exact ⟨sg_edge r ew, dw⟩
      refine ⟨ed.1, ?_⟩
      obtain ⟨L, R⟩ := all u ed.1 ed.2
      rw [co_ou (nz hZ (B.uz ed.2)) hU ed.2]
      rcases h with h | h
      · rw [tc_L (L.mpr h)]; rfl
      · rw [tc_R (fun q => ne ((L.mp q).symm.trans h)) (R.mpr h)]; rfl
  rw [s, card_pair ne]

theorem code_cnt (v : Fin N) (k : ℕ) (h : (hcnt (hcl T Z U v)).getD k 0 ≠ 0) : ((T.nbr v).filter fun u => knd (hco T Z U v u) = k).card = (hcnt (hcl T Z U v)).getD k 0 := by
  rcases B.cases4 v with ⟨hv, q⟩ | ⟨hv, qv, q⟩ | ⟨hv, qv, c, q⟩ | ⟨hv, qv, c, q⟩ <;> rw [q] at h ⊢
  · exact absurd (show ([] : List ℕ).getD k 0 = 0 by simp) h
  · match k, h with
    | 0, _ =>
      show _ = 1
      rw [← B.one v qv]; congr 1
      exact filter_congr fun u _ => (B.knd_u qv).1
    | 1, _ =>
      show _ = 2
      rw [← B.two v qv]; congr 1
      exact filter_congr fun u _ => (B.knd_u qv).2.1
    | 2, _ => exact B.tips_u qv
    | k + 3, h => exact absurd (show ([1, 2, 2] : List ℕ).getD (k + 3) 0 = 0 by simp) h
  · match k, h with
    | 0, h => exact absurd rfl h
    | 1, h => exact absurd rfl h
    | 2, _ => exact B.tips_w hv qv c
    | k + 3, h => exact absurd (show ([0, 0, 2] : List ℕ).getD (k + 3) 0 = 0 by simp) h
  · exact absurd (show ([] : List ℕ).getD k 0 = 0 by simp) h

theorem cfg {D : Dat} {c0 : ℝ} {Y : Fin N → V} (cut : D.cut.length = 4) (lbs : labOK D hdegs = true) (deg : ∀ v, (T.nbr v).card ≤ 11) : Cfg hub D T c0 Y (hcl T Z U) (hco T Z U) where
  rev _ _ e := (B.code_rev e).1
  sgn _ _ e := (B.code_rev e).2
  len x u _ := by rw [cut]; exact B.code_lt x u
  cod _ _ e := B.code_cod e
  sum _ _ _ t := B.code_sum t
  cnt v k h := B.code_cnt v k h
  lab v := by
    rcases B.cases4 v with ⟨h, q⟩ | ⟨-, h, q⟩ | ⟨-, -, -, q⟩ | ⟨-, -, -, q⟩
    · exact lab_lt lbs (by simp [hdegs]) q (B.deg3 v h).ge (B.deg3 v h).le
    · exact lab_lt lbs (by simp [hdegs]) q (B.five v h) (deg v)
    · exact lab_lt lbs (by simp [hdegs]) q (B.reg.degree v) (deg v)
    · exact lab_lt lbs (by simp [hdegs]) q (B.reg.degree v) (deg v)

/-! ### The numbers of vertices -/
/-- the twelve tiles at the six rim edges, counted at their corners opposite to these edges -/
theorem fan_sum : ∑ v, (fan T U v).card = 12 := by
  have a := B.reg.sum_dart_turn fun x u => if x ∈ U ∧ u ∈ U then (1 : ℝ) else 0
  have b : ∀ v, ∑ u ∈ T.nbr v, (if u ∈ U ∧ T.turn v u ∈ U then (1 : ℝ) else 0) = ((fan T U v).card : ℝ) := fun v => by
    unfold fan; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have c : ∀ x, ∑ u ∈ T.nbr x, (if x ∈ U ∧ u ∈ U then (1 : ℝ) else 0) = if x ∈ U then (2 : ℝ) else 0 := fun x => by
    by_cases hx : x ∈ U
    · have h := congrArg (Nat.cast : ℕ → ℝ) (B.two x hx)
      rw [card_filter] at h
      push_cast at h
      simp only [hx, true_and, if_true]; exact h
    · simp [hx]
  simp only [b, c] at a
  rw [sum_ite_mem, univ_inter, sum_const, B.cU, nsmul_eq_mul] at a
  have a' : ((∑ v, (fan T U v).card : ℕ) : ℝ) = ((12 : ℕ) : ℝ) := by push_cast; rw [a]; norm_num
  exact_mod_cast a'

theorem cls_sum (m : ℕ → ℤ) : ∑ v, m (hcl T Z U v) = 2 * m 0 + 6 * m 1 + 6 * m 2 + (N - 14) * m 3 := by
  have e : ∀ v, m (hcl T Z U v) = m 3 + (if v ∈ Z then m 0 - m 3 - 3 * (m 2 - m 3) else 0) + (if v ∈ U then m 1 - m 3 else 0) + ((fan T U v).card : ℤ) * (m 2 - m 3) := by
    intro v
    rcases B.cases4 v with ⟨h, q⟩ | ⟨h, k, q⟩ | ⟨h, k, c, q⟩ | ⟨h, k, c, q⟩
    · rw [q, B.fan_z h, if_pos h, if_neg (B.dis v h)]; push_cast; ring
    · rw [q, B.fan_u k, card_empty, if_neg h, if_pos k]; push_cast; ring
    · rw [q, c, if_neg h, if_neg k]; push_cast; ring
    · rw [q, c, if_neg h, if_neg k]; push_cast; ring
  have s1 : ∑ _v : Fin N, m 3 = N * m 3 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have s2 : ∑ v, (if v ∈ Z then m 0 - m 3 - 3 * (m 2 - m 3) else 0) = 2 * (m 0 - m 3 - 3 * (m 2 - m 3)) := by
    rw [sum_ite_mem, univ_inter, sum_const, B.cZ, nsmul_eq_mul]; norm_num
  have s3 : ∑ v, (if v ∈ U then m 1 - m 3 else 0) = 6 * (m 1 - m 3) := by
    rw [sum_ite_mem, univ_inter, sum_const, B.cU, nsmul_eq_mul]; norm_num
  have s4 : ∑ v, ((fan T U v).card : ℤ) * (m 2 - m 3) = 12 * (m 2 - m 3) := by
    have : ∑ v, ((fan T U v).card : ℤ) = 12 := by exact_mod_cast B.fan_sum
    rw [← sum_mul, this]
  rw [sum_congr rfl fun v _ => e v, sum_add_distrib, sum_add_distrib, sum_add_distrib, s1, s2, s3, s4]; ring
end HubZ

/-! ### The hull of antipodal points -/
section
variable {τ : Equiv.Perm (Fin N)} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- the classes of the vertices for the vertex `z` of degree 3 -/
def hcls (T : Atlas N) (τ : Equiv.Perm (Fin N)) (z : Fin N) : Fin N → ℕ := hcl T {z, τ z} (T.nbr z ∪ T.nbr (τ z))
/-- the codes of the edges for the vertex `z` of degree 3 -/
def hcode (T : Atlas N) (τ : Equiv.Perm (Fin N)) (z : Fin N) : Fin N → Fin N → ℕ := hco T {z, τ z} (T.nbr z ∪ T.nbr (τ z))

/-- two tiles with the corner `v` over neighbouring rim edges close the star of their common corner `a` -/
theorem one_tip (r : T.Regular) {v a b c : Fin N} (ea : T.edge v a) (eb : T.edge v b) (h : T.turn v b = a) (t : T.Tri (T.turn v a) a c) (s : T.Tri a b c) (h5 : 5 ≤ (T.nbr a).card) : False := by
  have e : T.edge a c := t.b.edge
  have n1 : T.turn a c = T.turn v a := t.b.next
  have n2 : T.turn c a = b := s.c.next
  have n3 : T.turn a (T.turn v a) = v := (r.corner ea).b.next
  have n4 : T.turn b a = v := by have := (r.corner eb).b.next; rwa [h] at this
  exact tip_ne r e h5 (by rw [n1, n2, n3, n4])

theorem hub_of (H : IsHullA τ T c0 Y R g) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) (hN : 5 ≤ N) {z : Fin N} (h3 : (T.nbr z).card = 3) (five : ∀ v, T.edge z v → 5 ≤ (T.nbr v).card) :
    HubZ T {z, τ z} (T.nbr z ∪ T.nbr (τ z)) := by
  have r := H.reg
  have mZ : ∀ {c}, c ∈ ({z, τ z} : Finset (Fin N)) ↔ c = z ∨ c = τ z := fun {c} => by rw [mem_insert, mem_singleton]
  have mU : ∀ {v}, v ∈ T.nbr z ∪ T.nbr (τ z) ↔ T.edge z v ∨ T.edge (τ z) v := fun {v} => by rw [mem_union, mem_nbr, mem_nbr]
  have d3 : ∀ c, c = z ∨ c = τ z → (T.nbr c).card = 3 := fun c hc => by
    rcases hc with h | h
    · rw [h]; exact h3
    · rw [h, H.degree]; exact h3
  -- the centre of a vertex of `U`
  have ctr : ∀ v, (T.edge z v ∨ T.edge (τ z) v) → ∃ c, (c = z ∨ c = τ z) ∧ T.edge c v := fun v hv => by
    rcases hv with h | h
    · exact ⟨z, Or.inl rfl, h⟩
    · exact ⟨τ z, Or.inr rfl, h⟩
  have far := HubL.far_three h0 h1 H h3
  -- neighbours in `U` have the same centre
  have same : ∀ c, c = z ∨ c = τ z → ∀ x u, T.edge c x → (T.edge z u ∨ T.edge (τ z) u) → T.edge x u → T.edge c u := fun c hc x u cx hu e => by
    rcases hc with h | h <;> rw [h] at cx ⊢
    · rcases hu with q | q
      · exact q
      · exact absurd e (far x u cx q)
    · rcases hu with q | q
      · exact absurd (r.rev e) (far u x q cx)
      · exact q
  -- the centre is unique
  have uni : ∀ c, c = z ∨ c = τ z → ∀ c', c' = z ∨ c' = τ z → ∀ x, T.edge x c → T.edge x c' → c' = c := fun c hc c' hc' x e e' => by
    rcases hc with h | h <;> rcases hc' with h' | h' <;> rw [h] at e ⊢ <;> rw [h'] at e' ⊢
    · exact absurd e' (H.not_both h0 h1 e)
    · exact absurd e (H.not_both h0 h1 e')
  have edgeU : ∀ {c}, c = z ∨ c = τ z → ∀ {v}, T.edge c v → T.edge z v ∨ T.edge (τ z) v := fun {c} hc {v} e => by
    rcases hc with h | h
    · rw [h] at e; exact Or.inl e
    · rw [h] at e; exact Or.inr e
  have fiveU : ∀ v, T.edge z v ∨ T.edge (τ z) v → 5 ≤ (T.nbr v).card := fun v hv => by
    rcases hv with h | h
    · exact five v h
    · have := five (τ v) (H.edge_swap.mpr h)
      rwa [H.degree] at this
  have zU : ∀ c, c = z ∨ c = τ z → ¬ (T.edge z c ∨ T.edge (τ z) c) := fun c hc hv => by
    rcases hc with h | h <;> rw [h] at hv <;> rcases hv with q | q
    · exact r.ne q rfl
    · exact H.not_tau h0 h1 z (r.rev q)
    · exact H.not_tau h0 h1 z q
    · exact r.ne q rfl
  refine { reg := r, cZ := ?_, cU := ?_, dis := ?_, nb := ?_, deg3 := ?_, five := ?_, one := ?_, two := ?_, rim := ?_, no := ?_, tips := ?_ }
  · exact card_pair (H.anti.ne z).symm
  · rw [card_union_of_disjoint, h3, H.degree, h3]
    rw [disjoint_left]; intro v a b
    exact H.not_both h0 h1 (r.rev (mem_nbr.mp a)) (r.rev (mem_nbr.mp b))
  · intro v hv hu; exact zU v (mZ.mp hv) (mU.mp hu)
  · intro c hc v e; exact mU.mpr (edgeU (mZ.mp hc) e)
  · intro c hc; exact d3 c (mZ.mp hc)
  · intro u hu; exact fiveU u (mU.mp hu)
  · intro u hu
    obtain ⟨c, hc, e⟩ := ctr u (mU.mp hu)
    rw [card_eq_one]
    refine ⟨c, ?_⟩
    ext x
    rw [mem_filter, mem_nbr, mem_singleton, mZ]
    constructor
    · rintro ⟨f, hx⟩; exact uni c hc x hx u (r.rev e) f
    · intro h; rw [h]; exact ⟨r.rev e, hc⟩
  · intro u hu
    obtain ⟨c, hc, e⟩ := ctr u (mU.mp hu)
    have s : (T.nbr u).filter (· ∈ T.nbr z ∪ T.nbr (τ z)) = (T.nbr c).erase u := by
      ext x
      rw [mem_filter, mem_nbr, mU, mem_erase, mem_nbr]
      constructor
      · rintro ⟨f, hx⟩; exact ⟨(r.ne f).symm, same c hc u x e hx f⟩
      · rintro ⟨ne, f⟩; exact ⟨r.link_adj (d3 c hc) e f ne.symm, edgeU hc f⟩
    rw [s, card_erase_of_mem (mem_nbr.mpr e), d3 c hc]
  · intro x hx u hu e
    obtain ⟨c, hc, ex⟩ := ctr x (mU.mp hx)
    have eu := same c hc x u ex (mU.mp hu) e
    have k := r.rim_three (d3 c hc) ex eu e
    constructor
    · intro h h'
      have e1 : T.edge x (T.turn x u) := sg_edge r e
      have e2 : T.edge x (T.turn u x) := (r.corner (r.rev e)).uy
      exact r.sides e (uni _ (mZ.mp h') _ (mZ.mp h) x e2 e1)
    · intro h
      rcases k with k | k
      · rw [k]; exact mZ.mpr hc
      · exact absurd (by rw [k]; exact mZ.mpr hc) h
  · intro x hx u hu y hy t
    obtain ⟨c, hc, ex⟩ := ctr x (mU.mp hx)
    exact H.toIsHull.three_link hN (d3 c hc) t ⟨ex, same c hc x u ex (mU.mp hu) t.xu, same c hc x y ex (mU.mp hy) (r.rev t.yx)⟩
  · intro v hZ hU
    by_contra h
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp (not_le.mp h)
    obtain ⟨ea, ca, da⟩ := mem_fan.mp ha
    obtain ⟨eb, cb, db⟩ := mem_fan.mp hb
    -- the tile on the other side of the rim edge
    have back : ∀ a, T.edge v a → T.turn v a ∈ T.nbr z ∪ T.nbr (τ z) → ∀ c, c = z ∨ c = τ z → T.edge c a → T.edge c (T.turn v a) ∧ T.Tri (T.turn v a) a c := fun a ea da c hc e => by
      have f := (r.corner ea).uy
      have e' := same c hc a _ e (mU.mp da) f
      have k := (r.rim_three (d3 c hc) e e' f).resolve_left fun q => hZ (by rw [← (r.corner ea).b.next, q]; exact mZ.mpr hc)
      refine ⟨e', ?_⟩
      have := r.corner (r.rev f)
      rwa [k] at this
    obtain ⟨c, hc, e⟩ := ctr a (mU.mp ca)
    obtain ⟨c', hc', e'⟩ := ctr b (mU.mp cb)
    obtain ⟨f, t⟩ := back a ea da c hc e
    obtain ⟨f', t'⟩ := back b eb db c' hc' e'
    by_cases q : c' = c
    · rw [q] at t' f'
      have n1 : T.turn c (T.turn v a) = a := t.c.next
      have n2 : T.turn c (T.turn v b) = b := t'.c.next
      have m := mem_nbr.mpr f'
      rw [(r.nbr_three (d3 c hc) f).1, n1] at m
      simp only [mem_insert, mem_singleton] at m
      rcases m with m | m | m
      · exact ab (by rw [← n1, ← n2, m])
      · exact one_tip r ea eb m t (by rw [m] at t'; exact t') (fiveU a (mU.mp ca))
      · have n3 : T.turn c (T.turn v b) = T.turn v a := by rw [m]; exact (r.corner (r.rev f)).b.next
        have ba : T.turn v a = b := n3.symm.trans n2
        exact one_tip r eb ea ba t' (by rw [ba] at t; exact t) (fiveU b (mU.mp cb))
    · have hτ : c' = τ c := by
        rcases hc with h | h <;> rcases hc' with h' | h'
        · exact absurd (h'.trans h.symm) q
        · rw [h', h]
        · rw [h', h, H.anti.inv]
        · exact absurd (h'.trans h.symm) q
      rw [hτ] at e' f'
      have g1 : T.edge c (τ b) := H.edge_swap.mpr e'
      have g2 : T.edge c (τ (T.turn v b)) := H.edge_swap.mpr f'
      have n1 : a ≠ T.turn v a := (sg_ne r ea).symm
      have n2 : τ b ≠ τ (T.turn v b) := fun h => sg_ne r eb (τ.injective h).symm
      have v1 := sg_edge r ea
      have v2 := sg_edge r eb
      have sub : ({a, T.turn v a, τ b, τ (T.turn v b)} : Finset (Fin N)) ⊆ T.nbr c := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rw [mem_nbr]
        rcases hx with h | h | h | h <;> rw [h]
        · exact e
        · exact f
        · exact g1
        · exact g2
      have card : ({a, T.turn v a, τ b, τ (T.turn v b)} : Finset (Fin N)).card = 4 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair n2]
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => H.not_both h0 h1 eb (by rw [← h]; exact v1), fun h => H.not_both h0 h1 v2 (by rw [← h]; exact v1)⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨n1, fun h => H.not_both h0 h1 eb (by rw [← h]; exact ea), fun h => H.not_both h0 h1 v2 (by rw [← h]; exact ea)⟩
      have := card_le_card sub
      rw [card, d3 c hc] at this
      omega

/-- **The classes and codes at two antipodal vertices of degree 3 fit** -/
theorem hub_cfg (H : IsHullA τ T c0 Y R g) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) (hN : 5 ≤ N) {z : Fin N} (h3 : (T.nbr z).card = 3) (five : ∀ v, T.edge z v → 5 ≤ (T.nbr v).card)
    (deg : ∀ v, (T.nbr v).card ≤ 11) {D : Dat} (cut : D.cut.length = 4) (lbs : labOK D hdegs = true) : Cfg hub D T c0 Y (hcls T τ z) (hcode T τ z) :=
  (hub_of H h0 h1 hN h3 five).cfg cut lbs deg

/-- **The sum over the classes**: 2 vertices of degree 3, 6 neighbours, 6 tips, all others -/
theorem hub_sum (H : IsHullA τ T c0 Y R g) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2) (hN : 5 ≤ N) {z : Fin N} (h3 : (T.nbr z).card = 3) (five : ∀ v, T.edge z v → 5 ≤ (T.nbr v).card) (m : ℕ → ℤ) :
    ∑ v, m (hcls T τ z v) = 2 * m 0 + 6 * m 1 + 6 * m 2 + (N - 14) * m 3 :=
  (hub_of H h0 h1 hN h3 five).cls_sum m
end
/-- the codes that two classes allow do not depend on the order -/
theorem hcod_comm (a b : ℕ) : hub.cod a b = hub.cod b a := HubZ.hcod_comm a b
end Lines.Low3
end
#print axioms Lines.Low3.hub_cfg
#print axioms Lines.Low3.hub_sum
