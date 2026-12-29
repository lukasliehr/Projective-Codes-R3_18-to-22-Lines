import Lines.ForbidOk
import Tammes.GenFlip

/-! # Small forbidden maps: the mirror image, tables

One row excludes the pattern and its mirror image, because the mirror image of a hull of antipodal points is one, too. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

theorem flip_nbr (r : T.Regular) (v : Fin N) : T.flip.nbr v = T.nbr v := by
  ext u; rw [mem_nbr, mem_nbr]; exact ⟨r.rev, r.rev⟩
theorem flip_gen (r : T.Regular) : Tammes.Gen.flip T = T.flip := by
  show (⟨T.edge, fun x y => T.turn y x⟩ : Atlas N) = ⟨fun x u => T.edge u x, fun x u => T.turn u x⟩
  congr 1; funext x u; exact propext ⟨r.rev, r.rev⟩

/-- the mirror image of the hull -/
theorem IsHullA.flip (H : IsHullA τ T c Y R g) : IsHullA τ T.flip c Y (fun x u => R u x) (fun x u => g u x) where
  toMetric := H.toMetric.flip H.reg
  sphere := by rw [← flip_gen H.reg]; exact Tammes.Gen.flip_sphere H.sphere H.sphere.pure
  linked := by
    have : relation T.flip = relation T := by funext x u; exact decide_eq_decide.mpr ⟨H.reg.rev, H.reg.rev⟩
    rw [this]; exact H.linked
  degsum := by simp only [flip_nbr H.reg]; exact H.degsum
  anti := H.anti
  map := H.map.flip
  R_anti e := H.R_anti e
  g_anti e := H.g_anti e

namespace Forbid
open Tammes.CertK.Blk (Bk)
variable {p : Pat} {r : Row} {ds : List (ℕ × ℕ)}

theorem lab_flip {a : ℕ} (h : Lab p a) : Lab p.flip a := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, List.mem_map.mpr ⟨f, hf, rfl⟩, by dsimp only; tauto⟩
theorem None.mirror (r : T.Regular) (h : None T.flip τ p) : None T τ p.flip := fun ψ E => h ψ
  ⟨fun a b ha hb => E.inj a b (lab_flip ha) (lab_flip hb), fun a ha => E.anti a (lab_flip ha), fun f hf => (E.face _ (List.mem_map.mpr ⟨f, hf, rfl⟩)).flip, fun q hq => by
    rw [flip_nbr r]; exact E.deg q hq⟩

/-- the numbers of one case: block table, prices of the lengths, bounds of a corner -/
structure Case (c : ℝ) (N : ℕ) (L : List Bk) (pr : Rows.Sparse.Prices) (lo hi : ℤ) : Prop where
  good : ∃ n s d, CertK.Blk.Good c n s d L
  lo : TileBound c (-1, 0, 0, 0) (-1, 0, 0, 0) (0, 0, 0, 0) (-lo)
  hi : TileBound c (1, 0, 0, 0) (1, 0, 0, 0) (0, 0, 0, 0) hi
  c0 : 0 ≤ c
  c1 : c < 1
  c2 : 1 ≤ 2 * c ^ 2
  len : ∀ {τ : Equiv.Perm (Fin N)} {T : Atlas N} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}, IsHullA τ T c Y R g → Sep c Y → Rows.Sparse.Bounds pr T c Y

theorem Cls.flip (r : T.Regular) (C : Cls T ds) : Cls T.flip ds where
  mem v := by rw [flip_nbr r]; exact C.mem v
  num e he := by simp only [flip_nbr r]; exact C.num e he
  nd := C.nd

/-- the degrees of a class of the search -/
theorem Cls.ofClass {k dg q : ℕ} (C : Price.IsClass T k dg q) (ok : dsOK k dg = true) : Cls T (dsOf k dg q) where
  mem v := by
    obtain ⟨i, hi, h⟩ := C.1 v
    exact ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by rw [h]⟩⟩
  num e he := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact C.2 i (List.mem_range.mp hi)
  nd := by
    have := (Lines.Gen.distinct_ok ok).1
    unfold dsOf; rw [List.map_map]; exact this

variable {L : List Bk} {pr : Rows.Sparse.Prices} {lo hi : ℤ} {es : List Com} {PT : ℕ}
/-- the small maps `a, …, b - 1` of the table do not occur -/
def Part (T : Atlas N) (τ : Equiv.Perm (Fin N)) (PT a b : ℕ) : Prop := ∀ j, a ≤ j → j < b → None T τ (patAt PT j)
theorem Part.join {a b d : ℕ} (h1 : Part T τ PT a b) (h2 : Part T τ PT b d) : Part T τ PT a d := fun j h h' => by
  by_cases k : j < b
  · exact h1 j h k
  · exact h2 j (by omega) h'

/-- **A list of rows**: the small maps with the numbers `j, j + 1, …` do not occur. -/
theorem rows_sound (K : Case c N L pr lo hi) (H : IsHullA τ T c Y R g) (sep : Sep c Y) (C : Cls T ds) (co : es.all (comOK L ds) = true) : ∀ {Ws : List ℕ} {j : ℕ}, rowsOK L pr lo hi ds es PT j Ws = true →
    Part T τ PT j (j + Ws.length)
  | [], j, _ => fun i h h' => absurd h' (by simpa using h)
  | W :: Ws, j, ok => by
    have ok : (rowOK L pr lo hi ds (patAt PT j) (rowK ds es W) && rowsOK L pr lo hi ds es PT (j + 1) Ws) = true := ok
    rw [Bool.and_eq_true] at ok
    have rest := rows_sound K H sep C co ok.2
    obtain ⟨n, s, d, good⟩ := K.good
    have ms : miss L (rowK ds es W).p0 (rowK ds es W).z (rowK ds es W).cls = true := by
      show comOK L ds (es.getD (uint 8 W) ⟨[], [], (0, 0, 0), 0⟩) = true
      rw [List.getD_eq_getElem?_getD]
      cases h : es[uint 8 W]? with
      | none => simp [comOK, clsOf, miss]
      | some e => exact List.all_eq_true.mp co e (List.mem_of_getElem? h)
    have one := rowOK_sound good K.lo K.hi H sep K.c0 K.c1 K.c2 (K.len H sep) C ms ok.1
    intro i h h'
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact one
    · exact rest i h (by rw [List.length_cons] at h'; omega)

end Forbid
end Lines
end
#print axioms Lines.Forbid.rows_sound
