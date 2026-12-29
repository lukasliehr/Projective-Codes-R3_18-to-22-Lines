import Tammes.FaceColK
import Tammes.FaceCol
import Tammes.WidePrice

/-! # The degrees in a star, and the numbers of vertices of each degree

`cd`: the code of a degree. `Fits`: a list of degrees fits into given numbers of vertices of the degrees 4, 5, 6, 7. `fits_star`: this holds for the neighbours of a vertex. -/

noncomputable section
open Finset
namespace Tammes.Wide.Star4
open Hull27 Hull27.Atlas Wide
open FaceK (and2)
open CertK (cFee gM4 colP)

/-! ### Words that fit into the profile -/
structure Fits (n0 n1 n2 n3 : ℕ) (l : List ℕ) : Prop where
  lt : ∀ d ∈ l, d < 4
  c0 : l.count 0 ≤ n0
  c1 : l.count 1 ≤ n1
  c2 : l.count 2 ≤ n2
  c3 : l.count 3 ≤ n3

theorem and2_iff {a b : Bool} : and2 a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [and2]

/-! ### The payments along a word -/
theorem force_eq {α : Type} (e : ℕ) (f : ℕ → α) : FaceK.force e f = f e := rfl
variable {e : ℕ → ℕ} {den G K a b c : ℕ}
/-! ### Around a vertex -/
variable {nv : ℕ} {T : Atlas nv}
/-- the code `0 .. 3` of the degree -/
def cd (T : Atlas nv) (v : Fin nv) : ℕ := (T.nbr v).card - 4
section
variable (r : T.Regular)
include r
theorem nb_l {v x : Fin nv} (h : x ∈ T.nbr v) : T.turn x v ∈ T.nbr v ∧ T.turn v (T.turn x v) = x := by
  have e := r.rev (mem_nbr.mp h)
  exact ⟨mem_nbr.mpr (r.post e), (r.corner e).b.next⟩
theorem nb_r {v x : Fin nv} (h : x ∈ T.nbr v) : T.turn v x ∈ T.nbr v ∧ T.turn (T.turn v x) v = x := by
  have e := r.corner (mem_nbr.mp h)
  exact ⟨mem_nbr.mpr (r.rev e.c.edge), e.c.next⟩

end

/-- the letters of a star fit into the profile -/
theorem fits_star (r : T.Regular) {n0 n1 n2 n3 : ℕ} (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T [n0, n1, n2, n3]) {v u : Fin nv} (e : T.edge v u) :
    Fits n0 n1 n2 n3 (cd T v :: (List.range (T.nbr v).card).map fun i => cd T (T.ringAt v u i)) := by
  classical
  set L : List (Fin nv) := v :: (List.range (T.nbr v).card).map (T.ringAt v u) with hL
  have m : cd T v :: (List.range (T.nbr v).card).map (fun i => cd T (T.ringAt v u i)) = L.map (cd T) := by rw [hL, List.map_cons, List.map_map]; rfl
  have nd : L.Nodup := by
    rw [hL, List.nodup_cons]
    refine ⟨fun h => ?_, List.Nodup.map_on (fun i hi j hj h => ringAt_injOn r e (by simpa using hi) (by simpa using hj) h) List.nodup_range⟩
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    exact r.ne (ringAt_edge r e i) hi.symm
  have key (d : ℕ) (hd : d < 4) : (L.map (cd T)).count d ≤ [n0, n1, n2, n3].getD d 0 := by
    have a := n (d + 4) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at a
    rw [← a, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _)]
    refine card_le_card fun x hx => ?_
    have h := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    have := reg x
    have h : cd T x = d := by simpa using h
    unfold cd at h
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  rw [m]
  refine ⟨fun d hd => ?_, key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num), key 3 (by norm_num)⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hd
  have := reg x; unfold cd; omega

end Tammes.Wide.Star4
