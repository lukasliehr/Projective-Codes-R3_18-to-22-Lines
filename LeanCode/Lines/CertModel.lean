import Lines.Main
import Tammes.CertSign

/-! # Certificates for antipodal triangulations: one face of every antipodal pair

`full h H`: the triples `H` and their images under the antipodal map, which reverses the orientation (`mateT`). `Seen.pair`: the inequality of one certificate whose weights, multipliers and transfers are
equal at antipodal places; only the faces of `H` have to be tested. The transfers need not be antisymmetric: the sum of `b x` over the darts of `H` stays in the inequality. -/

noncomputable section
namespace Lines
open Tammes Tammes.CertK Hull27
open scoped RealInnerProductSpace

variable {n N : ℕ}

/-- the antipodal triple -/
def mateT (h : N = n + n) (f : Triple N) : Triple N := (tau h f.2.1, tau h f.1, tau h f.2.2)
/-- the triples of `H` and their antipodes -/
def full (h : N = n + n) (H : List (Triple N)) : List (Triple N) := H ++ H.map (mateT h)
theorem mateT_mateT (h : N = n + n) (f : Triple N) : mateT h (mateT h f) = f := by simp [mateT, tau_tau]

section
variable {h : N = n + n} {c0 : ℝ} {X : Fin n → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ} {s : Equiv.Perm (Fin N)}

/-- the inner product of the points with the labels `x`, `u` -/
def ip (h : N = n + n) (X : Fin n → V) (s : Equiv.Perm (Fin N)) (x u : Fin N) : ℝ := ⟪lift h X (s x), lift h X (s u)⟫
theorem ip_comm (x u : Fin N) : ip h X s u x = ip h X s x u := real_inner_comm _ _
theorem ip_tau (c : Comm h s) (x u : Fin N) : ip h X s (tau h x) (tau h u) = ip h X s x u := by
  unfold ip; rw [c, c, lift_tau, lift_tau, inner_neg_neg]

/-- integers for the darts, equal at antipodal places -/
structure SymW (h : N = n + n) (w : Fin N → ℤ) (n0 k q b : Fin N → Fin N → ℤ) (B : Fin N → Fin N → ℕ) : Prop where
  sw : ∀ x, w (tau h x) = w x
  sn0 : ∀ x u, n0 u x = n0 x u
  sk : ∀ x u, k u x = k x u
  sq : ∀ x u, q u x = q x u
  sB : ∀ x u, B u x = B x u
  tn0 : ∀ x u, n0 (tau h x) (tau h u) = n0 x u
  tk : ∀ x u, k (tau h x) (tau h u) = k x u
  tq : ∀ x u, q (tau h x) (tau h u) = q x u
  tB : ∀ x u, B (tau h x) (tau h u) = B x u
  tb : ∀ x u, b (tau h u) (tau h x) = b x u

/-- **The inequality of one paired certificate in a box.** -/
theorem Seen.pair {H : List (Triple N)} (h0 : 0 ≤ c0) (h1 : c0 < 1) (S : Seen h c0 X T R g s) (sep : SepL c0 X) (Sh : Shows T s (full h H))
    {w : Fin N → ℤ} {n0 k q b : Fin N → Fin N → ℤ} {B : Fin N → Fin N → ℕ} (sy : SymW h w n0 k q b B)
    (box : ∀ f ∈ H, InF (B f.1 f.2.1) (xc c0 (ip h X s f.1 f.2.1)) ∧ InF (B f.2.1 f.2.2) (xc c0 (ip h X s f.2.1 f.2.2)) ∧ InF (B f.2.2 f.1) (xc c0 (ip h X s f.2.2 f.1)))
    (pos : ∀ f ∈ H, polyOK (n0 f.1 f.2.1) (k f.1 f.2.1) (q f.1 f.2.1) (B f.1 f.2.1) = true ∧ polyOK (n0 f.2.1 f.2.2) (k f.2.1 f.2.2) (q f.2.1 f.2.2) (B f.2.1 f.2.2) = true ∧
      polyOK (n0 f.2.2 f.1) (k f.2.2 f.1) (q f.2.2 f.1) (B f.2.2 f.1) = true) (M : Triple N → ℤ)
    (bd : ∀ f ∈ H, BoxBound c0 (B f.1 f.2.1) (B f.2.1 f.2.2) (B f.2.2 f.1) (w f.1 + w f.2.1 + n0 f.1 f.2.1, k f.1 f.2.1, q f.1 f.2.1, b f.1 f.2.1)
      (w f.2.1 + w f.2.2 + n0 f.2.1 f.2.2, k f.2.1 f.2.2, q f.2.1 f.2.2, b f.2.1 f.2.2) (w f.2.2 + w f.1 + n0 f.2.2 f.1, k f.2.2 f.1, q f.2.2 f.1, b f.2.2 f.1) (M f)) :
    2 * Real.pi * (∑ x, (w x : ℝ)) + 2 * (H.map fun f => (b f.1 f.2.1 : ℝ) * xc c0 (ip h X s f.1 f.2.1) + b f.2.1 f.2.2 * xc c0 (ip h X s f.2.1 f.2.2)
      + b f.2.2 f.1 * xc c0 (ip h X s f.2.2 f.1)).sum ≤ 2 * (H.map fun f => (M f : ℝ) / 2 ^ 16).sum := by
  classical
  have mt := S.toMetric
  have r := S.reg
  let Q : Fin N → Fin N → Prop := fun x u => InF (B x u) (xc c0 (ip h X s x u)) ∧ polyOK (n0 x u) (k x u) (q x u) (B x u) = true
  have Qt : ∀ {x u}, Q x u → Q (tau h u) (tau h x) := fun {x u} e => by
    show InF (B _ _) (xc c0 (ip h X s _ _)) ∧ polyOK (n0 _ _) (k _ _) (q _ _) (B _ _) = true
    rw [ip_tau S.comm, sy.tB, sy.tn0, sy.tk, sy.tq, ip_comm, sy.sB, sy.sn0, sy.sk, sy.sq]; exact e
  have QH : ∀ f ∈ H, Q f.1 f.2.1 ∧ Q f.2.1 f.2.2 ∧ Q f.2.2 f.1 := fun f hf =>
    ⟨⟨(box f hf).1, (pos f hf).1⟩, ⟨(box f hf).2.1, (pos f hf).2.1⟩, ⟨(box f hf).2.2, (pos f hf).2.2⟩⟩
  have QF : ∀ f ∈ full h H, Q f.1 f.2.1 ∧ Q f.2.1 f.2.2 ∧ Q f.2.2 f.1 := fun f hf => by
    rcases List.mem_append.mp hf with hf | hf
    · exact QH f hf
    · obtain ⟨f, hk, rfl⟩ := List.mem_map.mp hf
      obtain ⟨a, b, c⟩ := QH f hk
      exact ⟨Qt a, Qt c, Qt b⟩
  have get : ∀ x u, T.edge (s x) (s u) → Q x u := by
    intro x u ed
    have cn := Sh.all _ _ ed
    simp only [Equiv.symm_apply_apply] at cn
    have mem := List.count_pos_iff.mp (by rw [cn]; norm_num : 0 < _)
    obtain ⟨f, hf, e⟩ := List.mem_flatMap.mp mem
    obtain ⟨a, b, c⟩ := QF f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with e | e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e <;> assumption
  -- the bounds of the antipodal faces
  let m : Triple N → ℝ := fun t => if t ∈ H then (M t : ℝ) / 2 ^ 16 else (M (mateT h t) : ℝ) / 2 ^ 16
  have m1 : ∀ f ∈ H, m f = (M f : ℝ) / 2 ^ 16 := fun f hf => if_pos hf
  have nd := Sh.nodup
  have m2 : ∀ f ∈ H, m (mateT h f) = (M f : ℝ) / 2 ^ 16 := fun f hf => by
    have : mateT h f ∉ H := fun c => (List.nodup_append.mp nd).2.2 _ c _ (List.mem_map_of_mem hf) rfl
    show (if mateT h f ∈ H then _ else _) = _
    rw [if_neg this, mateT_mateT]
  let P : Fin N → Fin N → ℝ → Prop := fun x u t => InF (B x u) (xc c0 t) ∧ 0 ≤ (n0 x u : ℝ) + k x u * xc c0 t + q x u * xc c0 t ^ 2
  let ph : Fin N → Fin N → ℝ → ℝ → ℝ := fun x u R g => phi ((w x : ℝ) + w u) (((n0 x u : ℝ) + k x u * xc c0 (prd R g) + q x u * xc c0 (prd R g) ^ 2) / 2) (b x u * xc c0 (prd R g)) R g
  have pht : ∀ x u R g, ph (tau h u) (tau h x) R g = ph x u R g := fun x u R g => by
    simp only [ph]; rw [sy.sw, sy.sw, sy.tn0, sy.tk, sy.tq, sy.tb, sy.sn0, sy.sk, sy.sq, add_comm (w u : ℝ)]
  have Pt : ∀ {x u t}, P (tau h u) (tau h x) t → P x u t := fun {x u t} e => by
    have a1 : B (tau h u) (tau h x) = B x u := by rw [sy.tB, sy.sB]
    have a2 : n0 (tau h u) (tau h x) = n0 x u := by rw [sy.tn0, sy.sn0]
    have a3 : k (tau h u) (tau h x) = k x u := by rw [sy.tk, sy.sk]
    have a4 : q (tau h u) (tau h x) = q x u := by rw [sy.tq, sy.sq]
    simp only [P, a1, a2, a3, a4] at e; exact e
  have key : ∀ f ∈ H, ∀ R g0 g1 g2 : ℝ, Tile c0 c0 R g0 g1 g2 → P f.1 f.2.1 (prd R g0) → P f.2.1 f.2.2 (prd R g1) → P f.2.2 f.1 (prd R g2) →
      ph f.1 f.2.1 R g0 + ph f.2.1 f.2.2 R g1 + ph f.2.2 f.1 R g2 ≤ (M f : ℝ) / 2 ^ 16 := fun f hf R g0 g1 g2 t p0 p1 p2 => by
    refine le_trans (le_of_eq ?_) (bd f hf R g0 g1 g2 t p0.1 p1.1 p2.1)
    simp only [ph]
    have e (W' : ℝ) (k0 k1 k2 b : ℤ) (R g : ℝ) : phi W' ((k0 + k1 * xc c0 (prd R g) + k2 * xc c0 (prd R g) ^ 2) / 2) (b * xc c0 (prd R g)) R g
        = (W' + k0 + k1 * xs c0 R g + k2 * xs c0 R g ^ 2) * om R g + b * xs c0 R g := by unfold phi xs xc; ring
    rw [e, e, e]
    unfold side
    push_cast; ring
  have a := Sh.basic r mt (sep.lift h (by linarith)) P
    (fun x u ed => ⟨(get x u ed).1, poly_ok (get x u ed).2 (get x u ed).1 (edge_lt h0 h1 mt ed)⟩) (fun v => (w v : ℝ))
    (fun x u t => ((n0 x u : ℝ) + k x u * xc c0 t + q x u * xc c0 t ^ 2) / 2) (fun x u t => b x u * xc c0 t)
    (fun x u t ht => by have := ht.2; linarith) (fun x u t => by rw [sy.sn0 x u, sy.sk x u, sy.sq x u]) m
    (fun f hf R g0 g1 g2 t p0 p1 p2 => by
      rcases List.mem_append.mp hf with hf | hf
      · rw [m1 f hf]; exact key f hf R g0 g1 g2 t p0 p1 p2
      · obtain ⟨f, hk, rfl⟩ := List.mem_map.mp hf
        rw [m2 f hk]
        have := key f hk R g0 g2 g1 t.swap.rot.rot (Pt p0) (Pt p2) (Pt p1)
        refine le_trans (le_of_eq ?_) this
        have e0 := pht f.1 f.2.1 R g0; have e1 := pht f.2.2 f.1 R g1; have e2 := pht f.2.1 f.2.2 R g2
        simp only [ph] at e0 e1 e2 ⊢
        rw [← e0, ← e1, ← e2]; simp only [mateT]; ring)
  have s1 : ((full h H).map m).sum = 2 * (H.map fun f => (M f : ℝ) / 2 ^ 16).sum := by
    unfold full
    have e : H.map (m ∘ mateT h) = H.map fun f => (M f : ℝ) / 2 ^ 16 := List.map_congr_left fun f hf => m2 f hf
    rw [List.map_append, List.sum_append, List.map_map, List.map_congr_left m1, e]; ring
  have s2 : ((full h H).map fun f => (b f.1 f.2.1 : ℝ) * xc c0 ⟪lift h X (s f.1), lift h X (s f.2.1)⟫ + b f.2.1 f.2.2 * xc c0 ⟪lift h X (s f.2.1), lift h X (s f.2.2)⟫
      + b f.2.2 f.1 * xc c0 ⟪lift h X (s f.2.2), lift h X (s f.1)⟫).sum = 2 * (H.map fun f => (b f.1 f.2.1 : ℝ) * xc c0 (ip h X s f.1 f.2.1) + b f.2.1 f.2.2 * xc c0 (ip h X s f.2.1 f.2.2)
      + b f.2.2 f.1 * xc c0 (ip h X s f.2.2 f.1)).sum := by
    unfold full
    rw [List.map_append, List.sum_append, List.map_map, two_mul]
    congr 2
    refine List.map_congr_left fun f _ => ?_
    have t (x u : Fin N) : (b (tau h u) (tau h x) : ℝ) * xc c0 (ip h X s (tau h u) (tau h x)) = b x u * xc c0 (ip h X s x u) := by rw [sy.tb, ip_tau S.comm, ip_comm]
    show (b (tau h f.2.1) (tau h f.1) : ℝ) * xc c0 (ip h X s (tau h f.2.1) (tau h f.1)) + b (tau h f.1) (tau h f.2.2) * xc c0 (ip h X s (tau h f.1) (tau h f.2.2))
      + b (tau h f.2.2) (tau h f.2.1) * xc c0 (ip h X s (tau h f.2.2) (tau h f.2.1)) = _
    rw [t, t, t]; ring
  rw [s1, s2] at a
  exact a
end
end Lines
#print axioms Lines.Seen.pair
