import Lines.CertPairPart
import Lines.CtfSndF

/-! # Paired certificates with another evaluator of the faces: soundness

`one_core`: `one_sound` (Lines/CertPair.lean) with the bounds of the faces as a hypothesis. `OneOK one`: whatever `one` accepts excludes its box. Every such `one`
can be used in `Chn` and `Parts` (`CertP.joinF`, `CertP.join_outF`); the upper part of the tree keeps the evaluator `Pair.one`. `Lines.Ctf.one_ok`: the evaluator with trees of tables
(Lines/CtfF.lean). -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Tammes.CertK.Row Hull27
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (nth co Good blt_no)
variable {n N : ℕ} (h : N = n + n) [NeZero N] {F : ℕ} {EL : List (ℕ × ℕ)}

/-- **Bounds of the faces, the sum and the edges exclude a box.** -/
theorem one_core {c0 : ℝ} (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {PT : List (ℕ × ℕ × ℕ)} (hP : PathsOK h c0 F EL PT) {C : Rq} {Z s0 : ℕ}
    (hS : total PT C (mkMq n F EL) (salt Z s0) = true) (hE : edges C.R (mkMq n F EL) (salt Z s0) = true)
    (hF : ∀ p ∈ (decQ (2 * n - 2) F).zip (Ml C.R 0 (decQ (2 * n - 2) F)), Bd n EL C.R c0 Z p.1 p.2) {X : Fin n → V} {A : Atlas N} {R g : Fin N → Fin N → ℝ} {s : Equiv.Perm (Fin N)}
    (sep : SepL c0 X) (S : Seen h c0 X A R g s) (Sh : Shows A s (full h (triQ N n F))) : ¬ BoxQ h c0 EL Z X s := by
  classical
  intro box
  have n1 := m.n1
  have lab : ∀ i < EL.length, (nth (0, 0) EL i).1 < n ∧ (nth (0, 0) EL i).2 % n < n := fun i hi => ⟨(m.lab i hi).1, Nat.mod_lt _ (by omega)⟩
  have hE := edges_spec lab (by rw [m.len]; have := m.n32; omega) hE
  set l := decQ (2 * n - 2) F with hl
  -- the numbers of the darts
  let w : Fin N → ℤ := fun x => wv C.R (x.1 % n)
  let e : Fin N → Fin N → ℕ := fun x u => eidQ n EL x.1 u.1
  let n0 : Fin N → Fin N → ℤ := fun x u => zW C.R.W (20 * e x u) - w x - w u
  let k : Fin N → Fin N → ℤ := fun x u => vb C.R.n (20 * e x u)
  let q : Fin N → Fin N → ℤ := fun x u => zb C.R.q (20 * e x u)
  let b : Fin N → Fin N → ℤ := fun x u => if x.1 % n = u.1 % n then 0 else zb C.R.b (20 * (e x u + EL.length * sidQ n x.1 u.1))
  let B : Fin N → Fin N → ℕ := fun x u => fld Z (e x u)
  have ec : ∀ x u, e u x = e x u := fun x u => eidQ_comm EL _ _
  have et : ∀ x u, e (tau h x) (tau h u) = e x u := fun x u => eidQ_tau h EL _ _
  have wt : ∀ x, w (tau h x) = w x := fun x => by simp only [w]; rw [tau_mod]
  have sy : SymW h w n0 k q b B := by
    refine ⟨wt, fun x u => ?_, fun x u => ?_, fun x u => ?_, fun x u => ?_, fun x u => ?_, fun x u => ?_, fun x u => ?_, fun x u => ?_, fun x u => ?_⟩
    · simp only [n0]; rw [ec]; ring
    · simp only [k]; rw [ec]
    · simp only [q]; rw [ec]
    · simp only [B]; rw [ec]
    · simp only [n0]; rw [et, wt, wt]
    · simp only [k]; rw [et]
    · simp only [q]; rw [et]
    · simp only [B]; rw [et]
    · simp only [b]
      rw [tau_mod, tau_mod, et, ec]
      by_cases c : x.1 % n = u.1 % n
      · rw [if_pos c, if_pos c.symm]
      · rw [if_neg c, if_neg fun k => c k.symm, sidQ_tau h x u c]
  -- the darts of the triples
  have dn0 : ∀ {x u : ℕ}, DartQ n EL x u → n0 (fin N x) (fin N u) = nz n EL C.R (eidQ n EL x u) := fun {x u} d => by
    simp only [n0, w, e]; unfold nz
    rw [(d.fv h).1, (d.fv h).2, d.can, canQ_eq]
    split_ifs with c
    · rw [kz_mod]
    · rw [kz_mod]; ring
  have dbox : ∀ {x u : ℕ}, DartQ n EL x u → InF (B (fin N x) (fin N u)) (xc c0 (ip h X s (fin N x) (fin N u))) := fun {x u} d => by
    have := box _ d.lt
    rw [d.xe_eq h S.comm] at this
    simp only [B, e]; rw [(d.fv h).1, (d.fv h).2]; exact this
  have dpos : ∀ {x u : ℕ}, DartQ n EL x u → polyOK (n0 (fin N x) (fin N u)) (k (fin N x) (fin N u)) (q (fin N x) (fin N u)) (B (fin N x) (fin N u)) = true := fun {x u} d => by
    rw [dn0 d]; simp only [k, q, B, e]; rw [(d.fv h).1, (d.fv h).2]; exact hE _ d.lt
  have dco : ∀ {x u : ℕ}, DartQ n EL x u → co (Ep C.R (20 * eidQ n EL x u) (20 * (eidQ n EL x u + EL.length * sidQ n x u))) 1 =
      (w (fin N x) + w (fin N u) + n0 (fin N x) (fin N u), k (fin N x) (fin N u), q (fin N x) (fin N u), b (fin N x) (fin N u)) := fun {x u} d => by
    rw [co_Ep]; simp only [n0, k, q, b, e]; rw [(d.fv h).1, (d.fv h).2, if_neg d.ne, show ∀ a b c : ℤ, a + b + (c - a - b) = c by intros; ring]
  have hB : ∀ {x u : ℕ}, DartQ n EL x u → B (fin N x) (fin N u) = fld Z (eidQ n EL x u) := fun {x u} d => by simp only [B, e]; rw [(d.fv h).1, (d.fv h).2]
  -- the bounds
  let tq : ℕ × ℕ × ℕ → Triple N := fun t => (fin N t.1, fin N t.2.1, fin N t.2.2)
  have eH : triQ N n F = l.map tq := rfl
  have ln : (Ml C.R 0 l).length = l.length := Ml_len _ _
  set L := (triQ N n F).zip (Ml C.R 0 l) with hL
  have fs : L.map Prod.fst = triQ N n F := List.map_fst_zip (by rw [ln, eH, List.length_map])
  have sn : L.map Prod.snd = Ml C.R 0 l := List.map_snd_zip (by rw [ln, eH, List.length_map])
  have nd : (L.map Prod.fst).Nodup := by rw [fs]; exact (List.nodup_append.mp Sh.nodup).1
  have a := S.pair h0 h1 sep Sh sy (fun f hf => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (eH ▸ hf)
      obtain ⟨d1, d2, d3⟩ := m.dart t ht
      exact ⟨dbox d1, dbox d2, dbox d3⟩) (fun f hf => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (eH ▸ hf)
      obtain ⟨d1, d2, d3⟩ := m.dart t ht
      exact ⟨dpos d1, dpos d2, dpos d3⟩) (getZ L) (fun f hf => by
      rw [← fs] at hf
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
      rw [getZ_mem nd hp]
      rw [hL, eH, List.zip_map_left] at hp
      obtain ⟨p, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨d1, d2, d3⟩ := m.dart p.1 (List.of_mem_zip hq).1
      have := hF p hq
      unfold Bd at this
      rw [dco d1, dco d2, dco d3, ← hB d1, ← hB d2, ← hB d3] at this
      exact this)
  -- the sums
  have s1 : (∑ x : Fin N, (w x : ℝ)) = 2 * ((∑ k ∈ Finset.range n, wv C.R k : ℤ) : ℝ) := by
    have : (∑ x : Fin N, w x) = 2 * ∑ k ∈ Finset.range n, wv C.R k := by
      rw [Fin.sum_univ_eq_sum_range (fun x => wv C.R (x % n)) N, h, Finset.sum_range_add, two_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun k hk => ?_
      · rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
      · rw [Nat.add_mod_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    rw [← Int.cast_sum, this]; push_cast; ring
  have s2 : ((triQ N n F).map fun f => (getZ L f : ℝ) / 2 ^ 16).sum = (((Ml C.R 0 l).sum : ℤ) : ℝ) / 2 ^ 16 := by
    have k1 : ∀ K : List (Triple N), (K.map fun t => (getZ L t : ℝ) / 2 ^ 16).sum = (((K.map (getZ L)).sum : ℤ) : ℝ) / 2 ^ 16 := by
      intro K; induction K with
      | nil => simp
      | cons x K ih => simp only [List.map_cons, List.sum_cons]; rw [ih, Int.cast_add]; ring
    rw [k1]; congr 2
    conv_rhs => rw [← sn]
    rw [← fs, List.map_map]
    exact congrArg _ (List.map_congr_left fun p hp => getZ_mem nd hp)
  let x' : ℕ → ℝ := xe h c0 X s EL
  have s3 : ((triQ N n F).map fun f => (b f.1 f.2.1 : ℝ) * xc c0 (ip h X s f.1 f.2.1) + b f.2.1 f.2.2 * xc c0 (ip h X s f.2.1 f.2.2) + b f.2.2 f.1 * xc c0 (ip h X s f.2.2 f.1)).sum =
      ∑ e ∈ Finset.range EL.length, (az C.R EL.length e : ℝ) * x' e := by
    let f : ℕ → ℝ := fun j => (zb C.R.b (20 * j) : ℝ) * x' (j % EL.length)
    have df : ∀ {x u : ℕ}, DartQ n EL x u → (b (fin N x) (fin N u) : ℝ) * xc c0 (ip h X s (fin N x) (fin N u)) = f (eidQ n EL x u + EL.length * sidQ n x u) := fun {x u} d => by
      simp only [b, f, e, x']; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.lt, d.xe_eq h S.comm, (d.fv h).1, (d.fv h).2, if_neg d.ne]
    have := m.sum f
    have e2 : ∑ e ∈ Finset.range EL.length, (f e + f (EL.length + e)) = ∑ e ∈ Finset.range EL.length, (az C.R EL.length e : ℝ) * x' e := by
      refine Finset.sum_congr rfl fun e he => ?_
      have he := Finset.mem_range.mp he
      simp only [f]; unfold az
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt he]; push_cast; ring
    rw [← e2, ← this, eH, List.map_map]
    have key : ∀ l' : List (ℕ × ℕ × ℕ), (∀ t ∈ l', DartQ n EL t.1 t.2.1 ∧ DartQ n EL t.2.1 t.2.2 ∧ DartQ n EL t.2.2 t.1) →
        (l'.map ((fun f => (b f.1 f.2.1 : ℝ) * xc c0 (ip h X s f.1 f.2.1) + b f.2.1 f.2.2 * xc c0 (ip h X s f.2.1 f.2.2) + b f.2.2 f.1 * xc c0 (ip h X s f.2.2 f.1)) ∘ tq)).sum =
          ((sidesQ n EL.length EL l').map f).sum := by
      intro l'
      induction l' with
      | nil => intro _; rfl
      | cons t l' ih =>
        intro ht
        obtain ⟨d1, d2, d3⟩ := ht t (List.mem_cons_self ..)
        rw [List.map_cons, List.sum_cons, ih fun t ht' => ht t (List.mem_cons_of_mem _ ht')]
        have : sidesQ n EL.length EL (t :: l') = (eidQ n EL t.1 t.2.1 + EL.length * sidQ n t.1 t.2.1) :: (eidQ n EL t.2.1 t.2.2 + EL.length * sidQ n t.2.1 t.2.2) ::
          (eidQ n EL t.2.2 t.1 + EL.length * sidQ n t.2.2 t.1) :: sidesQ n EL.length EL l' := rfl
        rw [this]
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, tq]
        rw [df d1, df d2, df d3]; ring
    exact key l m.dart
  rw [s1, s2, s3, Ml_sum, decQ_len] at a
  -- the intervals
  have hx : ∀ e < EL.length, ((fld Z e % 4096 : ℕ) : ℝ) ≤ 1024 * x' e ∧ 1024 * x' e ≤ ((fld Z e / 4096 : ℕ) : ℝ) := fun e he => by
    obtain ⟨b1, b2⟩ := box e he
    refine ⟨b1, b2.elim (fun b2 => ?_) id⟩
    have ed : ∃ x u : Fin N, A.edge (s x) (s u) ∧ x' e = xc c0 (ip h X s x u) := by
      obtain ⟨t, ht, k⟩ := m.edge he
      obtain ⟨d1, d2, d3⟩ := m.dart t ht
      have tr := Sh.tri (tq t) (List.mem_append_left _ (eH ▸ List.mem_map_of_mem ht))
      rcases k with rfl | rfl | rfl
      · exact ⟨_, _, tr.xu, d1.xe_eq h S.comm⟩
      · exact ⟨_, _, tr.uy, d2.xe_eq h S.comm⟩
      · exact ⟨_, _, tr.yx, d3.xe_eq h S.comm⟩
    obtain ⟨x, u, ed, ex⟩ := ed
    have := edge_lt h0 h1 S.toMetric ed
    rw [b2, ex]; unfold ip; push_cast; linarith
  have t := total_spec m.n32 hS (hP X A R g s sep S Sh) hx
  simp only [zero_add] at a
  push_cast at a t
  linarith

/-- whatever `one` accepts excludes its box -/
def OneOK (h : N = n + n) (c0 : ℝ) (F : ℕ) (EL : List (ℕ × ℕ)) (one : Rq → ℕ → Bool) : Prop := ∀ (C : Rq) (Z s0 : ℕ), one C (salt Z s0) = true →
  ∀ (X : Fin n → V) (A : Atlas N) (R g : Fin N → Fin N → ℝ) (s : Equiv.Perm (Fin N)), SepL c0 X → Seen h c0 X A R g s → Shows A s (full h (triQ N n F)) → ¬ BoxQ h c0 EL Z X s
/-- a tree with any sound evaluator -/
theorem into_of_runF {c0 : ℝ} {one : Rq → ℕ → Bool} (O : OneOK h c0 F EL one) {AU : List (ℕ × ℕ)} (hA : ∀ p ∈ AU, AutQ h F EL p.2) {Ls : List ℕ} {E nA nL : ℕ} (eE : E = EL.length) (eA : nA = AU.length)
    (eL : nL = Ls.length) {t : Tr} {Z : ℕ} (q : run one E nA nL AU Ls t Z = true) : Into h c0 F EL Z Ls := fun X s sep K => by
  subst eE eA eL
  exact run_sound h (fun C Z s0 q s K => by
    obtain ⟨T, R, g, S, Sh, B⟩ := K
    exact O C Z s0 q X T R g s sep S Sh B) hA t Z q s K

/-- **The upper part and the subtrees together**, the subtrees with any sound evaluator `on`. -/
theorem CertP.joinF {c0 : ℝ} {C : Cq} {T : T8} {cn cd : ℕ} {Ex : List ℕ} (c : CertP C T cn cd Ex) (eC : C = mkCq n) (hc : c0 = (cn : ℝ) / cd) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2)
    (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {on : Rq → ℕ → Bool} (O : MapQ n c.c.M.F c.c.M.EL → c.c.M.P = mkMq n c.c.M.F c.c.M.EL → PathsOK h c0 c.c.M.F c.c.M.EL c.PT → OneOK h c0 c.c.M.F c.c.M.EL on)
    {Es l : List ℕ} (q : Parts on c.c.M.E c.c.M.nA c.c.M.AU Es l) (cov : (Ex.all fun Z => l.any (Nat.beq Z) || Es.any (Nat.beq Z)) = true) :
    MapQ n c.c.M.F c.c.M.EL ∧ Into h c0 c.c.M.F c.c.M.EL (rootQ c.c.M.EL.length) Es := by
  obtain ⟨m, eP, eA, eE, _⟩ := c.c.M.ok h eC
  obtain ⟨_, top⟩ := c.into h eC hc h1 h2 HT
  have mem {Z : ℕ} {l : List ℕ} (e : l.any (Nat.beq Z) = true) : Z ∈ l := by
    obtain ⟨y, hy, e⟩ := List.any_eq_true.mp e
    rwa [Nat.eq_of_beq_eq_true e]
  have hP : PathsOK h c0 c.c.M.F c.c.M.EL c.PT := by
    have q := c.q
    rw [show C.n = n from congrArg Cq.n eC] at q
    exact pathsQ_sound h hc h1 h2 m q
  have O := O m eP hP
  have key : ∀ (Ls : List ℕ) (k : ℕ) (W : List ℕ), Chn on c.c.M.E c.c.M.nA c.c.M.AU Ls k W → k = W.length ∧ ∀ Z ∈ W, Into h c0 c.c.M.F c.c.M.EL Z Ls := fun Ls k W q => by
    induction q with
    | nil e => exact ⟨e, fun Z hZ X s _ K => ⟨Z, hZ, s, K⟩⟩
    | cons _ r ih =>
      refine ⟨congrArg Nat.succ ih.1, fun Z hZ => ?_⟩
      rcases List.mem_cons.mp hZ with rfl | hZ
      · exact Into.trans h (into_of_runF h O eA eE c.c.M.cA ih.1 r) ih.2
      · exact ih.2 Z hZ
  have low : ∀ Z ∈ l, Into h c0 c.c.M.F c.c.M.EL Z Es := by
    clear cov
    induction q with
    | nil => exact fun Z hZ => by simp at hZ
    | cons r e _ ih =>
      intro Z hZ
      rcases List.mem_cons.mp hZ with rfl | hZ
      · exact Into.trans h ((key _ _ _ r).2 _ (List.mem_cons_self ..)) fun L hL X s _ K => ⟨L, mem (List.all_eq_true.mp e L hL), s, K⟩
      · exact ih Z hZ
  refine ⟨m, Into.trans h top fun Z hZ => ?_⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp cov Z hZ) with a | a
  · exact low Z (mem a)
  · exact fun X s _ K => ⟨Z, mem a, s, K⟩

/-- The same for a triangulation without realization. -/
theorem CertP.join_outF {c0 : ℝ} {C : Cq} {T : T8} {cn cd : ℕ} {Ex : List ℕ} (c : CertP C T cn cd Ex) (eC : C = mkCq n) (hc : c0 = (cn : ℝ) / cd) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2)
    (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {on : Rq → ℕ → Bool} (O : MapQ n c.c.M.F c.c.M.EL → c.c.M.P = mkMq n c.c.M.F c.c.M.EL → PathsOK h c0 c.c.M.F c.c.M.EL c.PT → OneOK h c0 c.c.M.F c.c.M.EL on)
    {l : List ℕ} (q : Parts on c.c.M.E c.c.M.nA c.c.M.AU [] l) (cov : (Ex.all fun Z => l.any (Nat.beq Z) || List.any [] (Nat.beq Z)) = true) :
    SOutL h c0 (full h (triQ N n c.c.M.F)) :=
  have k := c.joinF h eC hc h1 h2 HT O q cov
  Into.out h (by rw [hc]; positivity) h1 k.1 k.2
end Lines.Pair

namespace Lines.Ctf
open Tammes Tammes.CertK Tammes.CertK.Row Hull27 Lines.Pair
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (nth co Good Sd Bk ab)

/-- the tables and the trees are sound -/
structure TFOk (c0 : ℝ) (T : TF) : Prop where
  tabs : ∀ L ∈ T.T.L, ∃ m l d, Good c0 m l d L
  a : TrGood c0 T.a
  b : TrGood c0 T.b
  c : TrGood c0 T.c
  d : TrGood c0 T.d
/-- the empty tree accepts nothing -/
theorem good_no (c0 : ℝ) : TrGood c0 .no := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t => absurd (show false = true from t) (by decide)
theorem pickT_spec {c0 : ℝ} {T : TF} (H : TFOk c0 T) {B : ℕ} {f : Tr → Bool} (e : pickT T B f = true) : ∃ t, TrGood c0 t ∧ f t = true := by
  unfold pickT at e
  cases x : b0 B 2199023255552 <;> cases y : b0 B 1099511627776 <;> rw [x, y] at e <;> first | exact ⟨_, H.a, e⟩ | exact ⟨_, H.b, e⟩ | exact ⟨_, H.c, e⟩ | exact ⟨_, H.d, e⟩

variable {n F : ℕ} {EL : List (ℕ × ℕ)}
theorem face_sound {c0 : ℝ} {T : Tr} (H : TrGood c0 T) {C : Rw} {t : Fq} {A M x0 x1 x2 : ℕ} (h0 : x0 < 16777216) (h1 : x1 < 16777216) (h2 : x2 < 16777216)
    (hA : A = ab (Ep C t.i t.bi) + (ab (Ep C t.j t.bj) + ab (Ep C t.l t.bl))) (a : A ≤ 65535) (b : 17179869184 ≤ M + 262144 * A)
    (h : face C t (51539607551 - (M + 262144 * A)) x0 x1 x2 T = true) :
    BoxBound c0 x0 x1 x2 (co (Ep C t.i t.bi) 1) (co (Ep C t.j t.bj) 1) (co (Ep C t.l t.bl) 1) ((M : ℤ) - 17179869184) := by
  subst hA
  unfold face at h
  obtain ⟨g0, e0, k0⟩ := side_val C t.i t.bi fun g0 => side C t.j t.bj fun g1 => side C t.l t.bl fun g2 =>
    tr (bad g0 g1 g2 (51539607551 - (M + 262144 * (ab (Ep C t.i t.bi) + (ab (Ep C t.j t.bj) + ab (Ep C t.l t.bl))))) x0 x1 x2) T 0
  obtain ⟨g1, e1, k1⟩ := side_val C t.j t.bj fun g1 => side C t.l t.bl fun g2 =>
    tr (bad g0 g1 g2 (51539607551 - (M + 262144 * (ab (Ep C t.i t.bi) + (ab (Ep C t.j t.bj) + ab (Ep C t.l t.bl))))) x0 x1 x2) T 0
  obtain ⟨g2, e2, k2⟩ := side_val C t.l t.bl fun g2 =>
    tr (bad g0 g1 g2 (51539607551 - (M + 262144 * (ab (Ep C t.i t.bi) + (ab (Ep C t.j t.bj) + ab (Ep C t.l t.bl))))) x0 x1 x2) T 0
  rw [e0, e1, e2] at h
  exact H _ _ _ M x0 x1 x2 g0 g1 g2 k0 k1 k2 h0 h1 h2 a b h
theorem stF_sound {c0 : ℝ} {T : TF} (H : TFOk c0 T) {C : Rw} {Z s0 k : ℕ} {t : ℕ × ℕ × ℕ} (e1 : eidQ n EL t.1 t.2.1 < EL.length) (e2 : eidQ n EL t.2.1 t.2.2 < EL.length)
    (e3 : eidQ n EL t.2.2 t.1 < EL.length) (h : stF T C (absS C (mkMq n F EL)) (salt Z s0) (mkFq n EL.length EL k t) = true) : Bd n EL C c0 Z t ((mf C.M (48 * k) : ℤ) - 17179869184) := by
  unfold stF at h
  cases q : b0 (Nat.shiftRight C.M (mkFq n EL.length EL k t).m) 4398046511104 with
  | true => rw [q] at h; exact Pair.stF_sound H.tabs e1 e2 e3 h
  | false =>
    rw [q] at h
    have h : stT T C (absS C (mkMq n F EL)) (salt Z s0) (mkFq n EL.length EL k t) = true := h
    have hA : Af (absS C (mkMq n F EL)) (mkFq n EL.length EL k t) = ab (Ep C (20 * eidQ n EL t.1 t.2.1) (20 * (eidQ n EL t.1 t.2.1 + EL.length * sidQ n t.1 t.2.1))) +
        (ab (Ep C (20 * eidQ n EL t.2.1 t.2.2) (20 * (eidQ n EL t.2.1 t.2.2 + EL.length * sidQ n t.2.1 t.2.2))) +
          ab (Ep C (20 * eidQ n EL t.2.2 t.1) (20 * (eidQ n EL t.2.2 t.1 + EL.length * sidQ n t.2.2 t.1)))) := by
      rw [← absS_get (n := n) (F := F) e1 (sidQ_le ..), ← absS_get (n := n) (F := F) e2 (sidQ_le ..), ← absS_get (n := n) (F := F) e3 (sidQ_le ..)]; rfl
    obtain ⟨a, h⟩ := and2_iff.mp h
    obtain ⟨b, h⟩ := and2_iff.mp h
    simp only [fast_force] at h
    obtain ⟨L, G, h⟩ := pickT_spec H h
    have r := face_sound G (C := C) (t := mkFq n EL.length EL k t) (M := mf C.M (48 * k)) (fs_lt _ _) (fs_lt _ _) (fs_lt _ _) hA (Nat.le_of_ble_eq_true a) (Nat.le_of_ble_eq_true b) h
    have f1 : fs (salt Z s0) (mkFq n EL.length EL k t).u = fld Z (eidQ n EL t.1 t.2.1) := fs_salt _ _ _
    have f2 : fs (salt Z s0) (mkFq n EL.length EL k t).v = fld Z (eidQ n EL t.2.1 t.2.2) := fs_salt _ _ _
    have f3 : fs (salt Z s0) (mkFq n EL.length EL k t).w = fld Z (eidQ n EL t.2.2 t.1) := fs_salt _ _ _
    rw [f1, f2, f3] at r
    exact r
theorem faces_spec {c0 : ℝ} {T : TF} (H : TFOk c0 T) {C : Rw} {Z s0 : ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)) (k : ℕ),
    (∀ t ∈ l, eidQ n EL t.1 t.2.1 < EL.length ∧ eidQ n EL t.2.1 t.2.2 < EL.length ∧ eidQ n EL t.2.2 t.1 < EL.length) →
    faces T C (salt Z s0) (mkG n EL.length EL k l) (absS C (mkMq n F EL)) = true → ∀ p ∈ l.zip (Ml C k l), Bd n EL C c0 Z p.1 p.2
  | [], _, _, _, p, hp => by simp at hp
  | t :: l, k, e, h, p, hp => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rw [Ml, List.zip_cons_cons] at hp
    obtain ⟨a, b, c⟩ := e t (List.mem_cons_self ..)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact stF_sound H a b c h1
    · exact faces_spec H l (k + 1) (fun t ht => e t (List.mem_cons_of_mem _ ht)) h2 p hp

/-- **The evaluator with trees of tables is sound.** -/
theorem one_ok {N : ℕ} [NeZero N] (h : N = n + n) {c0 : ℝ} (h0 : 0 ≤ c0) (h1 : c0 < 1) {T : TF} (H : TFOk c0 T) (m : MapQ n F EL) {P : Mq} (eP : P = mkMq n F EL) {PT : List (ℕ × ℕ × ℕ)}
    (hP : PathsOK h c0 F EL PT) : OneOK h c0 F EL (one T PT P) := fun C Z s0 ok X A R g s sep S Sh => by
  subst eP
  obtain ⟨hS, ok⟩ := and2_iff.mp ok
  obtain ⟨hE, hF⟩ := and2_iff.mp ok
  rw [fast_force] at hF
  exact one_core h h0 h1 m hP hS hE (faces_spec H _ 0 (fun t ht => ⟨(m.dart t ht).1.lt, (m.dart t ht).2.1.lt, (m.dart t ht).2.2.lt⟩) hF) sep S Sh

/-- **The upper part with `Pair.one` and the subtrees with `Ctf.one`.** -/
theorem join {n N : ℕ} [NeZero N] (h : N = n + n) {c0 : ℝ} {C : Cq} {T : T8} {cn cd : ℕ} {Ex : List ℕ} (c : CertP C T cn cd Ex) (eC : C = mkCq n) (hc : c0 = (cn : ℝ) / cd) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2)
    (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {TT : TF} (H : TFOk c0 TT) {Es l : List ℕ} (q : Parts (one TT c.PT c.c.M.P) c.c.M.E c.c.M.nA c.c.M.AU Es l)
    (cov : (Ex.all fun Z => l.any (Nat.beq Z) || Es.any (Nat.beq Z)) = true) : MapQ n c.c.M.F c.c.M.EL ∧ Into h c0 c.c.M.F c.c.M.EL (rootQ c.c.M.EL.length) Es :=
  c.joinF h eC hc h1 h2 HT (fun m e p => one_ok h (by rw [hc]; positivity) h1 H m e p) q cov
/-- the same for a triangulation without realization -/
theorem join_out {n N : ℕ} [NeZero N] (h : N = n + n) {c0 : ℝ} {C : Cq} {T : T8} {cn cd : ℕ} {Ex : List ℕ} (c : CertP C T cn cd Ex) (eC : C = mkCq n) (hc : c0 = (cn : ℝ) / cd) (h1 : c0 < 1)
    (h2 : 1 ≤ 2 * c0 ^ 2) (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) {TT : TF} (H : TFOk c0 TT) {l : List ℕ} (q : Parts (one TT c.PT c.c.M.P) c.c.M.E c.c.M.nA c.c.M.AU [] l)
    (cov : (Ex.all fun Z => l.any (Nat.beq Z) || List.any [] (Nat.beq Z)) = true) : SOutL h c0 (full h (triQ N n c.c.M.F)) :=
  c.join_outF h eC hc h1 h2 HT (fun m e p => one_ok h (by rw [hc]; positivity) h1 H m e p) q cov
end Lines.Ctf
#print axioms Lines.Ctf.one_ok
#print axioms Lines.Ctf.join
#print axioms Lines.Ctf.join_out
