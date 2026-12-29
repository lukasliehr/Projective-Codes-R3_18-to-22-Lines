import Tammes.GenCheck
import Tammes.GenShow
import Tammes.CertHull
import Tammes.Lib
import Tammes.MainEnds
import Tammes.CertBlkOne

/-! # An excluded triangulation in another numbering

A tree of boxes excludes a triangulation `t` in its own numbering. The list of the search contains the same triangulation with other labels, perhaps as the mirror image. `SOut.iso`: if a permutation maps the
triples of `t` to the triples of `t'` and its inverse maps them back, all with the same or all with the opposite orientation, then `t'` is excluded as well. `isoOK` is the test of the kernel. -/

noncomputable section
namespace Tammes.CertK
open FaceK (force and2)
open Hull27

/-- `p` maps the triples of `F` to those of `G`, `q` maps them back; `q` is the inverse of `p`; `s = 1` for the opposite orientation -/
def isoOK (N n F G p q s : Nat) : Bool :=
  and2 (and2 (labOK N n F) (labOK N n G)) (and2 (FaceK.all N fun i => and2 (Nat.blt (pm q i) N) (and2 (Nat.blt (pm p i) N) (and2 (Nat.beq (pm p (pm q i)) i) (Nat.beq (pm q (pm p i)) i))))
    (and2 (autF p s n G n F) (autF q s n F n G)))

variable {N : ℕ}

/-- the triples of `t` go to triples of `t'` -/
def MapsT (t t' : List (Triple N)) (P : Fin N → Fin N) : Prop := ∀ f ∈ t, HasT t' (P f.1) (P f.2.1) (P f.2.2)
/-- the triples of `t` go to triples of `t'` with the opposite orientation -/
def MapsR (t t' : List (Triple N)) (P : Fin N → Fin N) : Prop := ∀ f ∈ t, HasT t' (P f.2.1) (P f.1) (P f.2.2)

theorem MapsT.dart {t t' : List (Triple N)} {P : Fin N → Fin N} (h : MapsT t t' P) {a b : Fin N} (hd : (a, b) ∈ darts t) : (P a, P b) ∈ darts t' := by
  obtain ⟨f, hf, hd⟩ := mem_darts.mp hd
  obtain ⟨h1, h2, h3⟩ := (h f hf).dart
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
theorem MapsR.dart {t t' : List (Triple N)} {P : Fin N → Fin N} (h : MapsR t t' P) {a b : Fin N} (hd : (b, a) ∈ darts t) : (P a, P b) ∈ darts t' := by
  obtain ⟨f, hf, hd⟩ := mem_darts.mp hd
  obtain ⟨h1, h2, h3⟩ := (h f hf).dart
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · exact h3
  · exact h2

theorem darts_length (t : List (Triple N)) : (darts t).length = 3 * t.length := by
  induction t with
  | nil => rfl
  | cons a t ih => show ([_, _, _] ++ darts t).length = _; rw [List.length_append, ih]; simp only [List.length_cons, List.length_nil]; omega

/-- the numbering changed by `P` shows the triangulation `t`, if the numbering `s` shows `t'` -/
theorem Shows.iso {t t' : List (Triple N)} {T : Atlas N} {s P : Equiv.Perm (Fin N)} (r : T.Regular) (S : Shows T s t') (len : t.length = t'.length)
    (h : (MapsT t t' P ∧ MapsT t' t P.symm) ∨ (MapsR t t' P ∧ MapsR t' t P.symm)) : Shows T (P.trans s) t ∨ Shows T.flip (P.trans s) t := by
  classical
  have rv : ∀ {a b}, (a, b) ∈ darts t' → (b, a) ∈ darts t' := fun h => S.dart_iff.mpr (r.rev (S.dart_iff.mp h))
  have back : ∀ {a b}, (a, b) ∈ darts t' → (P.symm a, P.symm b) ∈ darts t := fun hd => by
    rcases h with h | h
    · exact h.2.dart hd
    · exact h.2.dart (rv hd)
  have nd : (darts t).Nodup := by
    let φ : Fin N × Fin N → Fin N × Fin N := fun d => (P.symm d.1, P.symm d.2)
    have inj : Function.Injective φ := fun d e k => Prod.ext (P.symm.injective (congrArg Prod.fst k)) (P.symm.injective (congrArg Prod.snd k))
    have sub : (darts t').toFinset.image φ ⊆ (darts t).toFinset := by
      intro d hd
      obtain ⟨⟨a', b'⟩, k, rfl⟩ := Finset.mem_image.mp hd
      exact List.mem_toFinset.mpr (back (List.mem_toFinset.mp k))
    have c := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj, List.toFinset_card_of_nodup S.dart_nodup, darts_length, ← len, ← darts_length] at c
    exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp (le_antisymm (List.toFinset_card_le _) c : (darts t).toFinset.card = (darts t).length))
  have all : ∀ x u, T.edge x u → (darts t).count ((P.trans s).symm x, (P.trans s).symm u) = 1 := by
    intro x u e
    refine List.count_eq_one_of_mem nd (back ?_)
    rw [S.dart_iff, s.apply_symm_apply, s.apply_symm_apply]; exact e
  rcases h with k | k
  · exact Or.inl ⟨fun f hf => HasT.tri (s := s) S (k.1 f hf), all⟩
  · exact Or.inr ⟨fun f hf => (HasT.tri (s := s) S (k.1 f hf)).flip, fun x u e => all x u (r.rev e)⟩

/-- **an excluded triangulation is excluded in every numbering, and with its mirror image** -/
theorem SOut.iso {c0 : ℝ} {t t' : List (Triple N)} (S : SOut c0 t) {P : Equiv.Perm (Fin N)} (len : t.length = t'.length)
    (h : (MapsT t t' P ∧ MapsT t' t P.symm) ∨ (MapsR t t' P ∧ MapsR t' t P.symm)) : SOut c0 t' := fun Y T R g σ sp r m sh => by
  rcases Shows.iso r sh len h with k | k
  · exact S Y T R g _ sp r m k
  · exact S Y T.flip _ _ _ sp r.flip (m.flip r) k

variable [NeZero N]

theorem autF_maps {F G p s : ℕ} (lF : Lab N (2 * N - 4) F) {P : Fin N → Fin N} (hP : ∀ i : Fin N, ((P i : Fin N) : ℕ) = pm p i) (h : autF p s (2 * N - 4) G (2 * N - 4) F = true) :
    if s = 1 then MapsR (triples N F) (triples N G) P else MapsT (triples N F) (triples N G) P := by
  have key := autF_sound F h
  have hfin : ∀ x < N, P (fin N x) = fin N (pm p x) := fun x hx => Fin.ext (by
    have := (P (fin N x)).2
    rw [hP, fin_val hx] at this
    rw [hP, fin_val hx, fin_val this])
  have mem : ∀ {x y z}, memF x y z (2 * N - 4) G = true → HasT (triples N G) (fin N x) (fin N y) (fin N z) := fun h => by
    rcases memF_sound G h with h | h | h
    · exact Or.inl (mem_triples h)
    · exact Or.inr (Or.inl (mem_triples h))
    · exact Or.inr (Or.inr (mem_triples h))
  by_cases c : s = 1
  · rw [if_pos c]
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_triples_iff.mp hf
    have := key g hg
    rw [if_pos c] at this
    obtain ⟨l1, l2, l3⟩ := lF g hg
    simp only [hfin _ l1, hfin _ l2, hfin _ l3]
    exact mem this
  · rw [if_neg c]
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_triples_iff.mp hf
    have := key g hg
    rw [if_neg c] at this
    obtain ⟨l1, l2, l3⟩ := lF g hg
    simp only [hfin _ l1, hfin _ l2, hfin _ l3]
    exact mem this

/-- **the test of the kernel** -/
theorem SOut.of_iso {c0 : ℝ} {F G p q s : ℕ} (S : SOut c0 (triples N F)) (h : isoOK N (2 * N - 4) F G p q s = true) : SOut c0 (triples N G) := by
  obtain ⟨h0, h⟩ := and2_iff.mp h
  obtain ⟨lF, lG⟩ := and2_iff.mp h0
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  obtain ⟨h2, h3⟩ := and2_iff.mp h2
  have h1 : ∀ i < N, pm q i < N ∧ pm p i < N ∧ pm p (pm q i) = i ∧ pm q (pm p i) = i := fun i hi => by
    have := all_iff.mp h1 i hi
    simp only [and2_iff, beq_iff] at this
    exact ⟨by simpa using this.1, by simpa using this.2.1, this.2.2.1, this.2.2.2⟩
  let P : Equiv.Perm (Fin N) := ⟨fun i => ⟨pm p i, (h1 i i.2).2.1⟩, fun i => ⟨pm q i, (h1 i i.2).1⟩, fun i => Fin.ext (h1 i i.2).2.2.2, fun i => Fin.ext (h1 i i.2).2.2.1⟩
  have a := autF_maps (labOK_sound _ lF) (P := P) (fun i => rfl) h2
  have b := autF_maps (labOK_sound _ lG) (P := P.symm) (fun i => rfl) h3
  refine SOut.iso (P := P) S (by unfold triples; rw [List.length_map, List.length_map, Blk.dec_len, Blk.dec_len]) ?_
  by_cases c : s = 1
  · rw [if_pos c] at a b; exact Or.inr ⟨a, b⟩
  · rw [if_neg c] at a b; exact Or.inl ⟨a, b⟩

end Tammes.CertK

namespace Tammes.Gen
open CertK
end Tammes.Gen
