import Lines.TriShut

/-! # A fast test that all triples of one list are in another list

`subM A B`: by the bits of one number (`Lines/TriPerm.lean`). With `decide` on `∀ f ∈ A, f ∈ B` the kernel needs more than 4 GB for 42 and 84 triples of `Fin 44`. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc.K Tammes.Loc.K.Ps Lines.LocK Lines.Pair

def subT (K : Nat) (A B : List (Nat × Nat × Nat)) : Bool :=
  A.all (fun t => nd (Nat.blt t.2.1 K) (Nat.blt t.2.2 K)) && B.all (fun t => nd (Nat.blt t.2.1 K) (Nat.blt t.2.2 K)) &&
    bitsOk (B.map (cod K)) 0 fun m => A.all fun t => Nat.beq (Nat.land 1 (Nat.shiftRight m (cod K t))) 1

theorem cod_inj {K : ℕ} {t u : ℕ × ℕ × ℕ} (ht : t.2.1 < K ∧ t.2.2 < K) (hu : u.2.1 < K ∧ u.2.2 < K) (e : cod K t = cod K u) : t = u := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := u
  simp only at ht hu
  have K0 : 0 < K := by omega
  have e : (a * K + b) * K + c = (a' * K + b') * K + c' := e
  have d (x y : ℕ) (h : y < K) : (x * K + y) / K = x ∧ (x * K + y) % K = y :=
    ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ K0, Nat.div_eq_of_lt h, Nat.zero_add], by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]⟩
  have q1 := congrArg (· / K) e
  have q2 := congrArg (· % K) e
  simp only [(d _ _ ht.2).1, (d _ _ ht.2).2, (d _ _ hu.2).1, (d _ _ hu.2).2] at q1 q2
  have q3 := congrArg (· / K) q1
  have q4 := congrArg (· % K) q1
  simp only [(d _ _ ht.1).1, (d _ _ ht.1).2, (d _ _ hu.1).1, (d _ _ hu.1).2] at q3 q4
  rw [q2, q3, q4]

theorem subT_sound {K : ℕ} {A B : List (ℕ × ℕ × ℕ)} (h : subT K A B = true) : ∀ t ∈ A, t ∈ B := by
  simp only [subT, Bool.and_eq_true, List.all_eq_true, nd_iff, Nat.blt_eq] at h
  obtain ⟨⟨a, b⟩, h⟩ := h
  obtain ⟨-, -, m, h, bits⟩ := bitsOk_sound h
  intro t ht
  have h1 : Nat.beq (Nat.land 1 (Nat.shiftRight m (cod K t))) 1 = true := List.all_eq_true.mp h t ht
  have e : 1 &&& (m >>> cod K t) = 1 := Nat.eq_of_beq_eq_true h1
  have tb : m.testBit (cod K t) = true := by unfold Nat.testBit; rw [e]; rfl
  have z := (bits (cod K t)).mp tb
  rw [Nat.zero_testBit] at z
  have z := z.resolve_left Bool.false_ne_true
  obtain ⟨u, hu, e⟩ := List.mem_map.mp z
  have e2 : t = u := cod_inj (a t ht) (b u hu) e.symm
  rw [e2]; exact hu

/-- all triples of `A` are in `B` -/
def subM {N : ℕ} (A B : List (Triple N)) : Bool := subT N (A.map t3) (B.map t3)
theorem t3_inj {N : ℕ} {f g : Triple N} (e : t3 g = t3 f) : g = f := by
  obtain ⟨a, b, c⟩ := g
  obtain ⟨a', b', c'⟩ := f
  have e : ((a : ℕ), (b : ℕ), (c : ℕ)) = ((a' : ℕ), (b' : ℕ), (c' : ℕ)) := e
  rw [Prod.mk.injEq, Prod.mk.injEq] at e
  rw [Fin.ext e.1, Fin.ext e.2.1, Fin.ext e.2.2]

theorem subM_sound {N : ℕ} {A B : List (Triple N)} (h : subM A B = true) : ∀ f ∈ A, f ∈ B := by
  intro f hf
  unfold subM at h
  have k := subT_sound h (t3 f) (List.mem_map_of_mem hf)
  obtain ⟨g, hg, e⟩ := List.mem_map.mp k
  rw [← t3_inj e]; exact hg

end Lines.TriS
#print axioms Lines.TriS.subM_sound
