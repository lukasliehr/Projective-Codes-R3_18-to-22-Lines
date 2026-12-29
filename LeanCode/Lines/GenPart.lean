import Lines.GenBits
import Lines.GeoPair
import Tammes.GenWord

/-! # A known part of an antipodal triangulation

`t x y` is the third vertex of the face left of the dart `x → y`, or 0; `L` the labels, `φ` the vertices of the labels. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}

/-- **What the search uses about the triangulation** -/
structure Quo (T : Atlas N) (τ : Equiv.Perm (Fin N)) : Prop where
  reg : T.Regular
  conn : Linked (relation T) (support (relation T))
  map : AntiMap τ T
  inv : ∀ x, τ (τ x) = x
  loop : ∀ x, ¬ T.edge x (τ x)
  both : ∀ {x u}, T.edge x u → ¬ T.edge x (τ u)

structure Part (T : Atlas N) (τ : Equiv.Perm (Fin N)) (L : ℕ → Prop) (t : ℕ → ℕ → ℕ) (φ : ℕ → Fin N) : Prop where
  lt : ∀ x, L x → 2 ≤ x ∧ x < 64
  inj : ∀ x y, L x → L y → φ x = φ y → x = y
  anti : ∀ x, L x → L (anti x) ∧ φ (anti x) = τ (φ x)
  dom : ∀ x y, t x y ≠ 0 → L x ∧ L y ∧ L (t x y)
  edge : ∀ x y, t x y ≠ 0 → T.edge (φ x) (φ y) ∧ T.turn (φ x) (φ y) = φ (t x y)
  rot : ∀ x y, t x y ≠ 0 → t y (t x y) = x
  sym : ∀ x y, t x y ≠ 0 → t (Gen.anti y) (Gen.anti x) = Gen.anti (t x y)

/-- the function with one more face -/
def tri (t : ℕ → ℕ → ℕ) (a b c : ℕ) : ℕ → ℕ → ℕ := fun x y =>
  if x = a ∧ y = b then c else if x = b ∧ y = c then a else if x = c ∧ y = a then b else t x y
/-- one more face and its antipode -/
def tri2 (t : ℕ → ℕ → ℕ) (a b c : ℕ) : ℕ → ℕ → ℕ := tri (tri t a b c) (anti b) (anti a) (anti c)

variable {L : ℕ → Prop} {t : ℕ → ℕ → ℕ} {φ : ℕ → Fin N} {a b c x y z : ℕ}

theorem tri_ne (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) : tri t a b c x y ≠ 0 ↔ t x y ≠ 0 ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a) := by
  unfold tri
  by_cases h1 : x = a ∧ y = b
  · rw [if_pos h1]; exact ⟨fun _ => Or.inr (Or.inl h1), fun _ => c0⟩
  rw [if_neg h1]
  by_cases h2 : x = b ∧ y = c
  · rw [if_pos h2]; exact ⟨fun _ => Or.inr (Or.inr (Or.inl h2)), fun _ => a0⟩
  rw [if_neg h2]
  by_cases h3 : x = c ∧ y = a
  · rw [if_pos h3]; exact ⟨fun _ => Or.inr (Or.inr (Or.inr h3)), fun _ => b0⟩
  rw [if_neg h3]
  exact ⟨Or.inl, fun h => by rcases h with h | h | h | h; exacts [h, absurd h h1, absurd h h2, absurd h h3]⟩

namespace Part
theorem ne0 (R : Part T τ L t φ) (h : L x) : x ≠ 0 := by have := (R.lt x h).1; omega

/-- the darts of a new face are not known -/
theorem free (R : Part T τ L t φ) (r : T.Regular) (ha : L a) (hb : L b) (hc : L c) (h0 : t a b = 0) (e : T.edge (φ a) (φ b))
    (tn : T.turn (φ a) (φ b) = φ c) : t b c = 0 ∧ t c a = 0 := by
  have q := r.corner e
  rw [tn] at q
  have h2 : t c a = 0 := by
    by_contra h
    have : t c a = b := R.inj _ _ (R.dom _ _ h).2.2 hb ((R.edge _ _ h).2.symm.trans q.c.next)
    have r := R.rot _ _ h
    rw [this, h0] at r
    exact R.ne0 hc r.symm
  refine ⟨?_, h2⟩
  by_contra h
  have : t b c = a := R.inj _ _ (R.dom _ _ h).2.2 ha ((R.edge _ _ h).2.symm.trans q.b.next)
  have r := R.rot _ _ h
  rw [this, h2] at r
  exact R.ne0 hb r.symm

/-- the labels of a face belong to three different pairs -/
theorem apart (R : Part T τ L t φ) (q : Quo T τ) (ha : L a) (hb : L b) (e : T.edge (φ a) (φ b)) : a ≠ b ∧ a ≠ Gen.anti b := by
  refine ⟨fun h => q.reg.ne e (h ▸ rfl), fun h => ?_⟩
  rw [h, (R.anti b hb).2] at e
  exact q.loop _ (q.reg.rev e)

/-- the steps of `Part` without the antipode -/
structure Half (T : Atlas N) (L : ℕ → Prop) (t : ℕ → ℕ → ℕ) (φ : ℕ → Fin N) : Prop where
  dom : ∀ x y, t x y ≠ 0 → L x ∧ L y ∧ L (t x y)
  edge : ∀ x y, t x y ≠ 0 → T.edge (φ x) (φ y) ∧ T.turn (φ x) (φ y) = φ (t x y)
  rot : ∀ x y, t x y ≠ 0 → t y (t x y) = x

theorem Half.add (R : Half T L t φ) (n0 : ∀ x, L x → x ≠ 0) (r : T.Regular) (ha : L a) (hb : L b) (hc : L c) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (h1 : t a b = 0) (h2 : t b c = 0) (h3 : t c a = 0) (e : T.edge (φ a) (φ b)) (tn : T.turn (φ a) (φ b) = φ c) : Half T L (tri t a b c) φ := by
  have q := r.corner e
  rw [tn] at q
  have a0 := n0 a ha
  have b0 := n0 b hb
  have c0 := n0 c hc
  have old : ∀ x y, t x y ≠ 0 → tri t a b c x y = t x y := fun x y k => by
    unfold tri
    rw [if_neg, if_neg, if_neg]
    · rintro ⟨rfl, rfl⟩; exact k h3
    · rintro ⟨rfl, rfl⟩; exact k h2
    · rintro ⟨rfl, rfl⟩; exact k h1
  have t1 : tri t a b c a b = c := by simp [tri]
  have t2 : tri t a b c b c = a := by simp [tri, ab.symm]
  have t3 : tri t a b c c a = b := by simp [tri, ac.symm, bc.symm]
  have cases : ∀ x y, tri t a b c x y ≠ 0 → (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a) ∨ t x y ≠ 0 := fun x y h => by
    rcases (tri_ne a0 b0 c0).mp h with h | h | h | h
    exacts [Or.inr (Or.inr (Or.inr h)), Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  refine ⟨fun x y h => ?_, fun x y h => ?_, fun x y h => ?_⟩
  · rcases cases x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
    · rw [t1]; exact ⟨ha, hb, hc⟩
    · rw [t2]; exact ⟨hb, hc, ha⟩
    · rw [t3]; exact ⟨hc, ha, hb⟩
    · rw [old _ _ h']; exact R.dom _ _ h'
  · rcases cases x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
    · rw [t1]; exact ⟨q.a.edge, q.a.next⟩
    · rw [t2]; exact ⟨q.b.edge, q.b.next⟩
    · rw [t3]; exact ⟨q.c.edge, q.c.next⟩
    · rw [old _ _ h']; exact R.edge _ _ h'
  · rcases cases x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h'
    · rw [t1, t2]
    · rw [t2, t3]
    · rw [t3, t1]
    · rw [old _ _ h']
      have r := R.rot _ _ h'
      rw [old _ _ (by rw [r]; exact n0 _ (R.dom _ _ h').1), r]

/-- **One more face and its antipode** -/
theorem add (R : Part T τ L t φ) (q : Quo T τ) (ha : L a) (hb : L b) (hc : L c) (h0 : t a b = 0) (e : T.edge (φ a) (φ b)) (tn : T.turn (φ a) (φ b) = φ c) :
    Part T τ L (tri2 t a b c) φ ∧ (∀ x y, tri2 t a b c x y ≠ 0 ↔ t x y ≠ 0 ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a) ∨
      (x = Gen.anti b ∧ y = Gen.anti a) ∨ (x = Gen.anti a ∧ y = Gen.anti c) ∨ (x = Gen.anti c ∧ y = Gen.anti b)) ∧
      (t a b = 0 ∧ t b c = 0 ∧ t c a = 0) ∧ (tri t a b c (Gen.anti b) (Gen.anti a) = 0 ∧ tri t a b c (Gen.anti a) (Gen.anti c) = 0 ∧ tri t a b c (Gen.anti c) (Gen.anti b) = 0) ∧
      (a ≠ b ∧ b ≠ c ∧ c ≠ a) ∧ (a ≠ Gen.anti b ∧ b ≠ Gen.anti c ∧ c ≠ Gen.anti a) := by
  obtain ⟨h2, h3⟩ := R.free q.reg ha hb hc h0 e tn
  have tr := q.reg.corner e
  rw [tn] at tr
  obtain ⟨ab, ab'⟩ := R.apart q ha hb e
  obtain ⟨bc, bc'⟩ := R.apart q hb hc tr.b.edge
  obtain ⟨ca, ca'⟩ := R.apart q hc ha tr.c.edge
  have s : ∀ x y, t x y = 0 → t (Gen.anti y) (Gen.anti x) = 0 := fun x y h => by
    by_contra k
    have := R.sym _ _ k
    rw [anti_anti, anti_anti, h] at this
    have := R.ne0 (R.anti _ (R.dom _ _ k).2.2).1
    omega
  have g1 := s _ _ h0
  have g2 := s _ _ h2
  have g3 := s _ _ h3
  have a0 := R.ne0 ha
  have b0 := R.ne0 hb
  have c0 := R.ne0 hc
  have a0' := R.ne0 (R.anti a ha).1
  have b0' := R.ne0 (R.anti b hb).1
  have c0' := R.ne0 (R.anti c hc).1
  have H0 : Half T L t φ := ⟨R.dom, R.edge, R.rot⟩
  have H1 := H0.add (fun x h => R.ne0 h) q.reg ha hb hc ab bc ca.symm h0 h2 h3 e tn
  have cba : Gen.anti b ≠ c := fun h => bc' (anti_eq_iff.mp h)
  have cbb : Gen.anti a ≠ b := fun h => ab' (anti_eq_iff.mp h)
  have cbc : Gen.anti c ≠ a := fun h => ca' (anti_eq_iff.mp h)
  have bc'' : b ≠ Gen.anti c := bc'
  have k1 : tri t a b c (Gen.anti b) (Gen.anti a) = 0 := by
    unfold tri; rw [if_neg, if_neg, if_neg, g1]
    · rintro ⟨h, -⟩; exact cba h
    · rintro ⟨h, -⟩; exact anti_ne h
    · rintro ⟨-, h⟩; exact cbb h
  have k2 : tri t a b c (Gen.anti a) (Gen.anti c) = 0 := by
    unfold tri; rw [if_neg, if_neg, if_neg, g3]
    · rintro ⟨-, h⟩; exact cbc h
    · rintro ⟨h, -⟩; exact cbb h
    · rintro ⟨h, -⟩; exact anti_ne h
  have k3 : tri t a b c (Gen.anti c) (Gen.anti b) = 0 := by
    unfold tri; rw [if_neg, if_neg, if_neg, g2]
    · rintro ⟨h, -⟩; exact anti_ne h
    · rintro ⟨-, h⟩; exact cba h
    · rintro ⟨h, -⟩; exact cbc h
  have H2 := H1.add (fun x h => R.ne0 h) q.reg (R.anti b hb).1 (R.anti a ha).1 (R.anti c hc).1 (fun h => ab (anti_inj.mp h).symm) (fun h => ca (anti_inj.mp h).symm)
    (fun h => bc (anti_inj.mp h)) k1 k2 k3 (by rw [(R.anti b hb).2, (R.anti a ha).2]; exact q.map.edge (q.reg.rev e))
    (by rw [(R.anti b hb).2, (R.anti a ha).2, (R.anti c hc).2, q.map.turn e, tn])
  have iff_ : ∀ x y, tri2 t a b c x y ≠ 0 ↔ t x y ≠ 0 ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a) ∨
      (x = Gen.anti b ∧ y = Gen.anti a) ∨ (x = Gen.anti a ∧ y = Gen.anti c) ∨ (x = Gen.anti c ∧ y = Gen.anti b) := by
    intro x y
    rw [tri2, tri_ne b0' a0' c0', tri_ne a0 b0 c0, or_assoc, or_assoc, or_assoc]
  refine ⟨⟨R.lt, R.inj, R.anti, H2.dom, H2.edge, H2.rot, ?_⟩, iff_, ⟨h0, h2, h3⟩, ⟨k1, k2, k3⟩, ⟨ab, bc, ca⟩, ab', bc', ca'⟩
  have v1 : tri2 t a b c a b = c := by
    unfold tri2 tri
    rw [if_neg (fun h => ab' h.1), if_neg (fun h => anti_ne h.1.symm), if_neg (fun h => ca' (anti_eq_iff.mp h.1.symm)), if_pos ⟨rfl, rfl⟩]
  have v2 : tri2 t a b c b c = a := by
    unfold tri2 tri
    rw [if_neg (fun h => anti_ne h.1.symm), if_neg (fun h => cbb h.1.symm), if_neg (fun h => bc' h.1), if_neg (fun h => ab h.1.symm), if_pos ⟨rfl, rfl⟩]
  have v3 : tri2 t a b c c a = b := by
    unfold tri2 tri
    rw [if_neg (fun h => anti_ne h.2.symm), if_neg (fun h => ca' h.1), if_neg (fun h => anti_ne h.1.symm), if_neg (fun h => ca h.1), if_neg (fun h => bc h.1.symm), if_pos ⟨rfl, rfl⟩]
  have w1 : tri2 t a b c (Gen.anti b) (Gen.anti a) = Gen.anti c := by unfold tri2; rw [tri, if_pos ⟨rfl, rfl⟩]
  have w2 : tri2 t a b c (Gen.anti a) (Gen.anti c) = Gen.anti b := by
    unfold tri2; rw [tri, if_neg (fun h => ab (anti_inj.mp h.1)), if_pos ⟨rfl, rfl⟩]
  have w3 : tri2 t a b c (Gen.anti c) (Gen.anti b) = Gen.anti a := by
    unfold tri2; rw [tri, if_neg (fun h => bc (anti_inj.mp h.1).symm), if_neg (fun h => ca (anti_inj.mp h.1)), if_pos ⟨rfl, rfl⟩]
  have old : ∀ x y, t x y ≠ 0 → tri2 t a b c x y = t x y := fun x y k => by
    unfold tri2 tri
    rw [if_neg, if_neg, if_neg, if_neg, if_neg, if_neg]
    · rintro ⟨rfl, rfl⟩; exact k h3
    · rintro ⟨rfl, rfl⟩; exact k h2
    · rintro ⟨rfl, rfl⟩; exact k h0
    · rintro ⟨rfl, rfl⟩; exact k g2
    · rintro ⟨rfl, rfl⟩; exact k g3
    · rintro ⟨rfl, rfl⟩; exact k g1
  intro x y h
  rcases (iff_ x y).mp h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [old _ _ h, old, R.sym _ _ h]
    rw [R.sym _ _ h]; exact R.ne0 (R.anti _ (R.dom _ _ h).2.2).1
  · rw [v1, w1]
  · rw [v2, w3]
  · rw [v3, w2]
  · rw [w1, anti_anti, anti_anti, anti_anti, v1]
  · rw [w2, anti_anti, anti_anti, anti_anti, v3]
  · rw [w3, anti_anti, anti_anti, anti_anti, v2]

end Part
end Lines.Gen
