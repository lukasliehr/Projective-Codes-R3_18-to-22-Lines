import Lines.CertPairPathK
import Lines.CertPairHead
import Lines.GeoPath

/-! # Path rows of paired certificates: soundness

`pathsQ_sound`: the kernel test `pathsQ` proves the hypothesis `PathsOK` of `one_sound`, `into_of_run` and `Cert.into`. The geometry is `Anti.path_len` and the tangents of `arccos`
(Lines/GeoPath.lean). -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Tammes.CertK.Row Hull27
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (nth)
open scoped RealInnerProductSpace

variable {n N : ℕ} (h : N = n + n) [NeZero N] {F : ℕ} {EL : List (ℕ × ℕ)}

/-- **`Σ p ≤ k cos (π / k)`** for a path of `k ≥ 2` steps from `a` to its antipode, if the products of the steps are not negative -/
theorem path_prod' {τ : Equiv.Perm (Fin N)} {Y : Fin N → V} (an : Anti τ Y) (s : OnSphere Y) {a : Fin N} {l : List (Fin N)} (p : Path (fun x u => 0 ≤ ⟪Y x, Y u⟫) a l) (e : l.getLastD a = τ a)
    (k2 : 2 ≤ l.length) : pathSum (fun x u => ⟪Y x, Y u⟫) a l ≤ l.length * Real.cos (Real.pi / l.length) := by
  have k0 : (2 : ℝ) ≤ l.length := by exact_mod_cast k2
  have t0 : 0 < Real.pi / l.length := div_pos Real.pi_pos (by linarith)
  have t1 : Real.pi / l.length ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) k0
  have st : 0 < Real.sin (Real.pi / l.length) := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])
  have k := (an.path_len s e).trans (pathSum_le (k := fun x u => Real.pi / l.length + (Real.cos (Real.pi / l.length) - ⟪Y x, Y u⟫) / Real.sin (Real.pi / l.length))
    (fun x u q => arccos_le_tangent q (real_inner_le_one_of_norm_eq_one (s x) (s u)) t0 t1) a l p)
  rw [pathSum_add, pathSum_const, show (l.length : ℝ) * (Real.pi / l.length) = Real.pi by field_simp] at k
  have q : pathSum (fun x u => (Real.cos (Real.pi / l.length) - ⟪Y x, Y u⟫) / Real.sin (Real.pi / l.length)) a l =
      (Real.sin (Real.pi / l.length))⁻¹ * (l.length * Real.cos (Real.pi / l.length) + -1 * pathSum (fun x u => ⟪Y x, Y u⟫) a l) := by
    rw [← pathSum_mul (-1), ← pathSum_const, ← pathSum_add, ← pathSum_mul]
    congr 1; funext x u; rw [div_eq_inv_mul]; ring
  rw [q] at k
  have k' := le_of_add_le_add_left ((add_zero Real.pi).le.trans k)
  have := (mul_nonneg_iff_of_pos_left (inv_pos.mpr st)).mp k'
  linarith

theorem cosQ_ge {k : ℕ} (hk : 0 < cosQ k) : 2 ≤ k ∧ (k : ℝ) * Real.cos (Real.pi / k) ≤ (cosQ k : ℝ) / 1000000 := by
  have c : k = 3 ∨ k = 4 ∨ k = 5 := by
    by_contra c
    simp only [not_or] at c
    have b : ∀ j, k ≠ j → Nat.beq k j = false := fun j e => by
      cases d : Nat.beq k j with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true d) e
    unfold cosQ at hk
    rw [b 3 c.1, b 4 c.2.1, b 5 c.2.2] at hk
    exact absurd hk (by decide)
  rcases c with rfl | rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    rw [show cosQ 3 = 1500000 from rfl]; push_cast; rw [Real.cos_pi_div_three]; norm_num
  · refine ⟨by norm_num, ?_⟩
    rw [show cosQ 4 = 2828428 from rfl]; push_cast; rw [Real.cos_pi_div_four]
    have : √2 ≤ 1.414214 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  · refine ⟨by norm_num, ?_⟩
    rw [show cosQ 5 = 4045085 from rfl]; push_cast; rw [Real.cos_pi_div_five]
    have : √5 ≤ 2.236068 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith

omit [NeZero N] h in
theorem stepE_len (a : ℕ) (l : List ℕ) : (stepE n EL a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => exact congrArg Nat.succ (ih b)
omit [NeZero N] h in
/-- the lanes of a list of edges -/
theorem lanQ_eq {E : ℕ} : ∀ {es : List ℕ}, (∀ e ∈ es, e < E) → lanQ es = lan 20 E fun e => es.count e
  | [], _ => by show 0 = _; simp only [List.count_nil]; exact (lan_zero _ _).symm
  | e :: es, he => by
    have one : ∀ {E e : ℕ}, e < E → 2 ^ (20 * e) = lan 20 E fun i => if e = i then 1 else 0 := by
      intro E
      induction E with
      | zero => intro e h; omega
      | succ E ih =>
        intro e h
        have a := @lan_app 20 E 1 fun i => if e = i then 1 else 0
        rw [a]
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with c | rfl
        · rw [ih c]; simp [Row.lan, Nat.ne_of_lt c]
        · rw [lan_congr (g := fun _ => 0) fun i hi => if_neg (by omega), lan_zero]; simp [Row.lan]
    show 2 ^ (20 * e) + lanQ es = _
    rw [lanQ_eq fun e' h' => he e' (List.mem_cons_of_mem _ h'), one (he e (List.mem_cons_self ..)), lan_add]
    refine lan_congr fun i _ => ?_
    rw [List.count_cons]; simp only [beq_iff_eq]; ring
omit [NeZero N] h in
/-- a sum over a list of edges -/
theorem sum_count {E : ℕ} (x : ℕ → ℝ) : ∀ {es : List ℕ}, (∀ e ∈ es, e < E) → ∑ e ∈ Finset.range E, ((es.count e : ℕ) : ℝ) * x e = (es.map x).sum
  | [], _ => by simp
  | e :: es, he => by
    have := sum_count x fun e' h' => he e' (List.mem_cons_of_mem _ h')
    rw [List.map_cons, List.sum_cons, ← this]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [add_comm]; congr 1
    simp [he e (List.mem_cons_self ..)]

section
variable {X : Fin n → V} {A : Atlas N} {R g : Fin N → Fin N → ℝ} {s : Equiv.Perm (Fin N)} {c0 : ℝ}

/-- the product of every edge is positive -/
theorem edge_pos (h0 : 0 ≤ c0) (h2 : 1 ≤ 2 * c0 ^ 2) (m : MapQ n F EL) (S : Seen h c0 X A R g s) (Sh : Shows A s (full h (triQ N n F))) {x u : ℕ} (d : DartQ n EL x u) :
    0 < ip h X s (fin N x) (fin N u) := by
  obtain ⟨t, ht, e⟩ := m.edge d.lt
  obtain ⟨d1, d2, d3⟩ := m.dart t ht
  have base : HasT (full h (triQ N n F)) (fin N t.1) (fin N t.2.1) (fin N t.2.2) :=
    .inl (List.mem_append_left _ (List.mem_map_of_mem (f := fun t : ℕ × ℕ × ℕ => ((fin N t.1, fin N t.2.1, fin N t.2.2) : Triple N)) ht))
  have rot : ∀ {a b c : Fin N}, HasT (full h (triQ N n F)) a b c → HasT (full h (triQ N n F)) b c a := fun q => by rcases q with q | q | q <;> [exact .inr (.inr q); exact .inl q; exact .inr (.inl q)]
  have pos : ∀ {a b c : Fin N}, HasT (full h (triQ N n F)) a b c → 0 < ip h X s a b := fun q => by
    have := S.toMetric.prod_lo h0 (HasT.tri (s := s) Sh q).xu
    unfold ip; linarith
  have eq : ∀ {y v : ℕ}, DartQ n EL y v → eidQ n EL x u = eidQ n EL y v → ip h X s (fin N x) (fin N u) = ip h X s (fin N y) (fin N v) := fun {y v} d' e => by
    rw [← ip_can h S.comm (fin N x), ← ip_can h S.comm (fin N y), (d.fv h).1, (d.fv h).2, (d'.fv h).1, (d'.fv h).2, ← d.can, ← d'.can, e]
  rcases e with e | e | e
  · rw [eq d1 e]; exact pos base
  · rw [eq d2 e]; exact pos (rot base)
  · rw [eq d3 e]; exact pos (rot (rot base))

omit [NeZero N] h in
theorem stepD_cons {a b : ℕ} {l : List ℕ} (e : stepD n EL a (b :: l) = true) : DartQ n EL a b ∧ stepD n EL b l = true :=
  ⟨dartQ_sound (and2_iff.mp e).1, (and2_iff.mp e).2⟩
omit [NeZero N] h in
theorem stepE_lt : ∀ {a : ℕ} {l : List ℕ}, stepD n EL a l = true → ∀ e ∈ stepE n EL a l, e < EL.length
  | _, [], _, e, he => absurd he (by simp [stepE])
  | a, b :: l, q, e, he => by
    obtain ⟨d, q⟩ := stepD_cons q
    rcases List.mem_cons.mp (show e ∈ eidQ n EL a b :: stepE n EL b l from he) with rfl | he
    · exact d.lt
    · exact stepE_lt q e he
theorem step_path {P : Fin N → Fin N → Prop} (k : ∀ {x u : ℕ}, DartQ n EL x u → P (fin N x) (fin N u)) : ∀ {a : ℕ} {l : List ℕ}, stepD n EL a l = true → Path P (fin N a) (l.map (fin N))
  | _, [], _ => trivial
  | _, _ :: _, q => ⟨k (stepD_cons q).1, step_path k (stepD_cons q).2⟩
theorem step_sum (c : Comm h s) : ∀ {a : ℕ} {l : List ℕ}, stepD n EL a l = true →
    ((stepE n EL a l).map (xe h c0 X s EL)).sum = pathSum (fun x u => xc c0 (ip h X s x u)) (fin N a) (l.map (fin N))
  | _, [], _ => rfl
  | a, b :: l, q => by
    obtain ⟨d, q⟩ := stepD_cons q
    show xe h c0 X s EL (eidQ n EL a b) + ((stepE n EL b l).map (xe h c0 X s EL)).sum = _
    rw [d.xe_eq h c, step_sum c q]; rfl
omit [NeZero N] h in
theorem antQ_eq (x : ℕ) : antQ n x = if x < n then x + n else x - n := by
  unfold antQ
  cases b : Nat.blt x n with
  | false => rw [if_neg (Tammes.CertK.Blk.blt_no b)]; rfl
  | true => rw [if_pos (by simpa using b)]; rfl
theorem antQ_tau {x : ℕ} (hx : x < 2 * n) : fin N (antQ n x) = tau h (fin N x) := by
  refine Fin.ext ?_
  have v : (fin N x : Fin N).1 = x := Nat.mod_eq_of_lt (by omega)
  rw [tau_val, v, antQ_eq]
  show _ % N = _
  split_ifs <;> exact Nat.mod_eq_of_lt (by omega)

/-- **The test of one path row.** -/
theorem pathQ_sound {cn cd : ℕ} (hc : c0 = (cn : ℝ) / cd) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) (m : MapQ n F EL) (sep : SepL c0 X) (S : Seen h c0 X A R g s) (Sh : Shows A s (full h (triQ N n F)))
    {p : List ℕ} {k : ℕ × ℕ × ℕ} (q : pathQ n EL cn cd p k = true) : PathOK EL.length (xe h c0 X s EL) k := by
  have h0 : 0 ≤ c0 := by rw [hc]; positivity
  rcases p with _ | ⟨a, l0⟩
  · exact absurd (show false = true from q) (by decide)
  have q : pathT n EL cn cd a (l0 ++ [antQ n a]) (stepE n EL a (l0 ++ [antQ n a])) k = true := q
  have last : (List.map (fin N) (l0 ++ [antQ n a])).getLastD (fin N a) = fin N (antQ n a) := by rw [List.map_append, List.map_singleton, List.getLastD_concat]
  generalize l0 ++ [antQ n a] = l at *
  unfold pathT at q
  simp only [and2_iff] at q
  obtain ⟨⟨qa, qd⟩, ⟨qk, q1, qn⟩, hk, qr⟩ := q
  have qa : a < 2 * n := by simpa using qa
  rw [antQ_tau h qa] at last
  have qk := Nat.eq_of_beq_eq_true qk
  have q1 : 1 ≤ k.2.2 := Nat.le_of_ble_eq_true q1
  have qn := (bits_spec _ _ _ qn).2.1
  have hk : 0 < cosQ l.length := Nat.le_of_ble_eq_true hk
  have qr : k.2.1 * (cd - cn) * 1000000 + 1024 * cosQ l.length * cd ≤ 1024 * l.length * cn * 1000000 := Nat.le_of_ble_eq_true qr
  have lt := stepE_lt qd
  -- the constant
  have cd0 : (0 : ℝ) < cd := by
    rcases Nat.eq_zero_or_pos cd with z | z
    · rw [hc, z] at h2; norm_num at h2
    · exact_mod_cast z
  have cl : (cn : ℝ) < cd := by rw [hc, div_lt_one cd0] at h1; exact h1
  have cl' : cn ≤ cd := by exact_mod_cast cl.le
  obtain ⟨k2, ub⟩ := cosQ_ge hk
  -- the geometry
  let Y : Fin N → V := fun x => lift h X (s x)
  have an : Anti (tau h) Y := ⟨fun x => by show lift h X (s (tau h x)) = _; rw [S.comm x, lift_tau], (lift_anti h X).inv, (lift_anti h X).ne⟩
  have sp : OnSphere Y := fun x => lift_sphere h sep.1 _
  have r := path_prod' an sp (a := fin N a) (l := l.map (fin N)) (step_path (P := fun x u => 0 ≤ ⟪Y x, Y u⟫) (fun d => (edge_pos h h0 h2 m S Sh d).le) qd) last (by rwa [List.length_map])
  rw [List.length_map] at r
  have r := r.trans ub
  refine ⟨fun e => (stepE n EL a l).count e, fun e => (List.nodup_iff_count_le_one.mp qn e).trans q1, by rw [qk]; exact lanQ_eq lt, ?_⟩
  rw [sum_count _ lt, step_sum h S.comm qd]
  have d : 0 < 1 - c0 := by linarith
  have e : pathSum (fun x u => xc c0 (ip h X s x u)) (fin N a) (l.map (fin N)) = (1 - c0)⁻¹ * (l.length * c0 + -1 * pathSum (fun x u => ⟪Y x, Y u⟫) (fin N a) (l.map (fin N))) := by
    rw [← pathSum_mul (-1), show (l.length : ℝ) = ((l.map (fin N)).length : ℝ) by rw [List.length_map], ← pathSum_const, ← pathSum_add, ← pathSum_mul]
    congr 1; funext x u; show (c0 - ⟪Y x, Y u⟫) / (1 - c0) = _; rw [div_eq_inv_mul]; ring
  rw [e]
  have qr' : (k.2.1 : ℝ) * (cd - cn) * 1000000 + 1024 * cosQ l.length * cd ≤ 1024 * l.length * cn * 1000000 := by
    rw [← Nat.cast_sub cl']; exact_mod_cast qr
  have ec : c0 * cd = cn := by rw [hc]; field_simp
  rw [← mul_assoc, mul_comm (1024 : ℝ), mul_assoc, ← div_eq_inv_mul, le_div_iff₀ d]
  have key : (k.2.1 : ℝ) * (1 - c0) ≤ 1024 * (l.length * c0 - cosQ l.length / 1000000) := by
    have : (k.2.1 : ℝ) * (1 - c0) * cd ≤ 1024 * (l.length * c0 - cosQ l.length / 1000000) * cd := by
      have a1 : (k.2.1 : ℝ) * (1 - c0) * cd = k.2.1 * (cd - cn) := by rw [← ec]; ring
      have a2 : 1024 * (l.length * c0 - (cosQ l.length : ℝ) / 1000000) * cd = 1024 * l.length * cn - 1024 * cosQ l.length * cd / 1000000 := by rw [← ec]; ring
      rw [a1, a2]; linarith
    exact le_of_mul_le_mul_right this cd0
  linarith
end

/-- **The test of all path rows** proves the hypothesis of the theorems about certificates with paths. -/
theorem pathsQ_sound {c0 : ℝ} {cn cd : ℕ} (hc : c0 = (cn : ℝ) / cd) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) (m : MapQ n F EL) : ∀ {L : List (List ℕ)} {PT : List (ℕ × ℕ × ℕ)},
    pathsQ n EL cn cd L PT = true → PathsOK h c0 F EL PT
  | _, [], _ => PathsOK.nil h c0 _ _
  | [], _ :: _, q => absurd (show false = true from q) (by decide)
  | p :: L, k :: PT, q => fun X T R g s sep S Sh k' hk => by
    obtain ⟨a, b⟩ := and2_iff.mp (show and2 (pathQ n EL cn cd p k) (pathsQ n EL cn cd L PT) = true from q)
    rcases List.mem_cons.mp hk with rfl | hk
    · exact pathQ_sound h hc h1 h2 m sep S Sh a
    · exact pathsQ_sound hc h1 h2 m b X T R g s sep S Sh k' hk

open Tammes.CertK.Blk (Good) in
/-- **What a certificate with paths proves.** -/
theorem CertP.into {c0 : ℝ} {C : Cq} {T : T8} {cn cd : ℕ} {Ex : List ℕ} (c : CertP C T cn cd Ex) (eC : C = mkCq n) (hc : c0 = (cn : ℝ) / cd) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2)
    (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) : MapQ n c.c.M.F c.c.M.EL ∧ Into h c0 c.c.M.F c.c.M.EL (rootQ c.c.M.EL.length) Ex := by
  have eN : C.n = n := congrArg Cq.n eC
  have q := c.q
  rw [eN] at q
  exact c.c.into h eC (by rw [hc]; positivity) h1 HT (pathsQ_sound h hc h1 h2 (c.c.M.ok h eC).1 q)
open Tammes.CertK.Blk (Good) in
/-- A tree without exits excludes the triangulation. -/
theorem CertP.out {c0 : ℝ} {C : Cq} {T : T8} {cn cd : ℕ} (c : CertP C T cn cd []) (eC : C = mkCq n) (hc : c0 = (cn : ℝ) / cd) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2)
    (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) : SOutL h c0 (full h (triQ N n c.c.M.F)) :=
  have k := c.into h eC hc h1 h2 HT
  Into.out h (by rw [hc]; positivity) h1 k.1 k.2
end Lines.Pair
#print axioms Lines.Pair.CertP.into
#print axioms Lines.Pair.CertP.out
