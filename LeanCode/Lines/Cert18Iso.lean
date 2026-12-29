import Lines.RegionTree

/-! # A known region around the best configuration, carried from one triangulation to another

20 lines: the best configuration `X` has two flat quadrilaterals and a renumbering that exchanges them, so one flipped triangulation arises from `X` in two ways and `X` lies at two places in its space of inner products.
`goes_iso`: the local theorem in the labels of the second flipped map gives the region at the second place. Proof as for `Lines.LocK.goes_sym`. -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K Real
open scoped RealInnerProductSpace
variable {N n : ℕ}

/-- `B`, renumbered by `s`, lies in `B'`; the triangulation `M` goes to the triangulation `M'` -/
def isoRQ (h : N = n + n) (s : Fin N → Fin N) (M M' : List (Triple N)) (B B' : List (Rg N)) : Bool :=
  (M'.all fun f => M.any fun g => (s f.1 == g.1 && s f.2.1 == g.2.1 && s f.2.2 == g.2.2) || (s f.1 == g.2.1 && s f.2.1 == g.2.2 && s f.2.2 == g.1) || (s f.1 == g.2.2 && s f.2.1 == g.1 && s f.2.2 == g.2.1)) &&
  B'.all fun r' => B.any fun r => samePair h (s r'.a) (s r'.b) r.a r.b && decide (r.lo ≤ r'.lo) && (!r'.up || (r.up && decide (r.hi ≤ r'.hi)))

/-- as `goes_sym`, for a renumbering `s` that carries the triangulation `M'` to another list `M`: a region of `M'` becomes a region of `M` -/
theorem goes_iso {h : N = n + n} {c : ℝ} (c1 : -1 ≤ c) {X : Fin n → V} {q : ℕ} (qp : 0 < q) {M M' : List (Triple N)} {B B' : List (Rg N)} (s : Equiv.Perm (Fin N)) (cm : Comm h s)
    (ok : isoRQ h s M M' B B' = true) (g : Goes h c X q M' B') : Goes h c X q M B := fun Z hZ k => by
  have q0 : (0:ℝ) < q := by exact_mod_cast qp
  simp only [isoRQ, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨ok1, ok2⟩ := ok
  refine (cm.congruent Z).symm.trans (g _ (hZ.pull c1 cm) ⟨fun r' hr' => ?_, ?_⟩)
  · obtain ⟨r, hr, ⟨e, l⟩, u⟩ := ok2 r' hr'
    obtain ⟨w1, w2⟩ := k.1 r hr
    rw [← cm.lift]
    have e' := samePair_eq e Z
    simp only [Function.comp, prodI, Int.cast_zero, zero_div, sub_zero] at w1 w2 ⊢
    rw [e']
    have l' : (r.lo : ℝ) ≤ r'.lo := by exact_mod_cast l
    refine ⟨le_trans (neg_le_neg (div_le_div_of_nonneg_right l' q0.le)) w1, fun up => ?_⟩
    obtain ⟨u1, u2⟩ := u.resolve_left (by rw [up]; decide)
    have u' : (r.hi : ℝ) ≤ r'.hi := by exact_mod_cast u2
    exact (w2 u1).trans (div_le_div_of_nonneg_right u' q0.le)
  · obtain ⟨σ, hσ, o⟩ := k.2
    refine ⟨σ, hσ, fun f hf => ?_⟩
    rw [← cm.lift]
    obtain ⟨g, hg, t⟩ := ok1 f hf
    have := o g hg
    simp only [Function.comp]
    rcases t with (⟨⟨a, b⟩, d⟩ | ⟨⟨a, b⟩, d⟩) | ⟨⟨a, b⟩, d⟩ <;> rw [a, b, d]
    · exact this
    · rw [det3_rot]; exact this
    · rw [← det3_rot]; exact this
end Lines.LocK
#print axioms Lines.LocK.goes_iso
