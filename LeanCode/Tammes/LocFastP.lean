import Tammes.LocFast
import Tammes.LocFrame7

/-! # Contraction steps with natural numbers only: pieces, corners, passes

`Frame.goes_fast`, `Frame.goes_fast7`: the theorems for `Frame.fast` (Tammes/LocFastK.lean), as `goes_pass`, `goes_pass7` for the first version. -/

noncomputable section
namespace Tammes.Loc.K.Ps
open Real

variable {l : List ℕ}

/-! ## the ends of the intervals on the pieces -/

theorem lin_sound {p s : ℤ} {n : ℕ} {k : Lin → Bool} (h : lin p s n k = true) : ∃ L, k L = true ∧ ∀ j ≤ n, ((L.at n j : ℕ) : ℤ) = (p + j * s) / n := by
  unfold lin at h
  cases p with
  | negSucc p => cases h
  | ofNat p =>
    cases s with
    | ofNat a =>
      simp only [fc_eq] at h
      refine ⟨_, h, fun j _ => ?_⟩
      show (((p + j * a - j * 0) / n : ℕ) : ℤ) = _
      rw [Nat.mul_zero, Nat.sub_zero]; push_cast; rfl
    | negSucc b =>
      simp only [fc_eq, nd_iff] at h
      obtain ⟨h1, h⟩ := h
      have h1 : n * (b + 1) ≤ p := Nat.le_of_ble_eq_true h1
      refine ⟨_, h, fun j hj => ?_⟩
      show (((p + j * 0 - j * (b + 1)) / n : ℕ) : ℤ) = _
      have : j * (b + 1) ≤ p := (Nat.mul_le_mul_right _ hj).trans h1
      rw [Nat.mul_zero, Nat.add_zero, Int.natCast_ediv, Nat.cast_sub this, Int.negSucc_eq]
      congr 1

theorem neg_eq (a : ℤ) : neg a = decide (a < 0) := by
  cases a with
  | ofNat a => exact (decide_eq_false (by simp)).symm
  | negSucc a => exact (decide_eq_true (Int.negSucc_lt_zero a)).symm

theorem div_shift {x t n : ℤ} (hn : 0 < n) : (n * x + t) / n = x + t / n := by rw [Int.add_comm, Int.add_mul_ediv_left _ _ hn.ne', Int.add_comm]
theorem div_ceil {t n : ℤ} (hn : 0 < n) : (t + (n - 1)) / n = -(-t / n) := by
  have a := Int.mul_ediv_add_emod (-t) n
  have b := Int.emod_nonneg (-t) hn.ne'
  have c := Int.emod_lt_of_pos (-t) hn
  refine le_antisymm (Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul hn ?_)) (Int.le_ediv_of_mul_le hn ?_) <;> nlinarith

theorem linLo_sound {own : Bool} {x c d : ℤ} {n : ℕ} (hn : 0 < n) {k : Lin → Bool} (h : linLo own x c d n k = true) :
    ∃ L, k L = true ∧ ∀ j < n, ((L.at n j : ℕ) : ℤ) = match own with | true => x + mn (j * d) ((j + 1 : ℕ) * d) / n | false => x + c := by
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  unfold linLo at h
  cases own
  · obtain ⟨L, h, e⟩ := lin_sound h
    refine ⟨L, h, fun j hj => ?_⟩
    rw [e j hj.le]
    show ((n:ℤ) * (x + c) + j * 0) / n = x + c
    rw [mul_zero, add_zero, Int.mul_ediv_cancel_left _ hn'.ne']
  · dsimp only at h
    rw [neg_eq] at h
    by_cases d0 : d < 0
    · rw [decide_eq_true d0] at h
      obtain ⟨L, h, e⟩ := lin_sound h
      refine ⟨L, h, fun j hj => ?_⟩
      rw [e j hj.le]
      show ((n:ℤ) * x + d + j * d) / n = x + mn (j * d) ((j + 1 : ℕ) * d) / n
      rw [mn_eq, min_eq_right (by push_cast; nlinarith), add_assoc, div_shift hn']
      congr 2; push_cast; ring
    · rw [decide_eq_false d0] at h
      obtain ⟨L, h, e⟩ := lin_sound h
      refine ⟨L, h, fun j hj => ?_⟩
      rw [e j hj.le]
      show ((n:ℤ) * x + j * d) / n = x + mn (j * d) ((j + 1 : ℕ) * d) / n
      rw [mn_eq, min_eq_left (by push_cast; nlinarith), div_shift hn']

theorem linHi_sound {own : Bool} {x c d : ℤ} {n : ℕ} (hn : 0 < n) {k : Lin → Bool} (h : linHi own x c d n k = true) :
    ∃ L, k L = true ∧ ∀ j < n, ((L.at n j : ℕ) : ℤ) = match own with | true => x - (-(mx (j * d) ((j + 1 : ℕ) * d))) / n | false => x + c := by
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  have n1 : ((Nat.sub n 1 : ℕ) : ℤ) = n - 1 := by show ((n - 1 : ℕ) : ℤ) = _; omega
  unfold linHi at h
  cases own
  · obtain ⟨L, h, e⟩ := lin_sound h
    refine ⟨L, h, fun j hj => ?_⟩
    rw [e j hj.le]
    show ((n:ℤ) * (x + c) + j * 0) / n = x + c
    rw [mul_zero, add_zero, Int.mul_ediv_cancel_left _ hn'.ne']
  · dsimp only at h
    rw [neg_eq] at h
    by_cases d0 : d < 0
    · rw [decide_eq_true d0] at h
      obtain ⟨L, h, e⟩ := lin_sound h
      refine ⟨L, h, fun j hj => ?_⟩
      rw [e j hj.le]
      show ((n:ℤ) * x + ((Nat.sub n 1 : ℕ) : ℤ) + j * d) / n = x - (-(mx (j * d) ((j + 1 : ℕ) * d))) / n
      rw [n1, mx_eq, max_eq_left (by push_cast; nlinarith), add_assoc, add_comm ((n:ℤ) - 1), div_shift hn', div_ceil hn', sub_eq_add_neg]
    · rw [decide_eq_false d0] at h
      obtain ⟨L, h, e⟩ := lin_sound h
      refine ⟨L, h, fun j hj => ?_⟩
      rw [e j hj.le]
      show ((n:ℤ) * x + d + ((Nat.sub n 1 : ℕ) : ℤ) + j * d) / n = x - (-(mx (j * d) ((j + 1 : ℕ) * d))) / n
      rw [n1, mx_eq, max_eq_right (by push_cast; nlinarith), show (n:ℤ) * x + d + (n - 1) + j * d = n * x + ((j + 1 : ℕ) * d + (n - 1)) by push_cast; ring,
        div_shift hn', div_ceil hn', sub_eq_add_neg]

theorem ends2_sound {k ku : Bool} {x d : Iv} {n : ℕ} (hn : 0 < n) {f : Lin → Lin → Bool} (h : ends2 k ku x d n f = true) :
    ∃ a b, f a b = true ∧ ∀ j < n, mvs k ku x d j n = ⟨(a.at n j : ℕ), (b.at n j : ℕ)⟩ := by
  unfold ends2 at h
  dsimp only at h
  obtain ⟨a, h, ha⟩ := linLo_sound hn h
  obtain ⟨b, h, hb⟩ := linHi_sound hn h
  refine ⟨a, b, h, fun j hj => ?_⟩
  rw [ha j hj, hb j hj]
  cases k <;> cases ku
  · rfl
  · show x = ⟨x.lo + 0, x.hi + 0⟩
    rw [add_zero, add_zero]
  · rfl
  · rfl

section real
variable {Con : ℕ → ℕ → Bool} {X Y : ℕ → V} {m : ℕ}

theorem in_nx {a b : ℕ} {r : ℝ} (h : In ⟨(a : ℤ), (b : ℤ)⟩ r) : Nx a b (r * u) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem piecesF_succ (H one M h h2 cl ch Wb Wc WA n : ℕ) (a1 a2 b1 b2 c1 c2 : Lin) (j s r L U : ℕ) (k : ℕ → ℕ → Bool) : piecesF H one M h h2 cl ch Wb Wc WA n a1 a2 b1 b2 c1 c2 (j + 1) s r L U k =
    fc (a1.at n j) fun x1 => fc (a2.at n j) fun x2 => fc (b1.at n j) fun y1 => fc (b2.at n j) fun y2 => fc (c1.at n j) fun z1 => fc (c2.at n j) fun z2 =>
      cellF H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 s r fun lo hi r => fc (Nat.add L lo) fun L => fc (Nat.add U hi) fun U => piecesF H one M h h2 cl ch Wb Wc WA n a1 a2 b1 b2 c1 c2 j 2 r L U k := rfl

theorem edgesF_cons (H one M h h2 cl ch b : ℕ) (cs : List ℕ) (st : List Iv) (n : ℕ) (e : Tm × Tm) (es : List (Tm × Tm)) (L U : ℕ) (k : List Rec → ℕ → ℕ → Bool) :
    edgesF H one M h h2 cl ch b cs st n (e :: es) L U k = corF H one M h h2 cl ch cs e.1 st n 0 0 fun x y => corF H one M h h2 cl ch cs e.2 st n x y fun jl ju =>
      ivC (st.getD e.1.ix ⟨0, 0⟩) fun d => endL one b jl ju d.lo fun a1 b1 => endL one b jl ju d.hi fun a2 b2 =>
      mn2 H a1 a2 fun pl _ => mn2 H b1 b2 fun _ pu => fc (Nat.add L pl) fun L => fc (Nat.add U pu) fun U =>
      edgesF H one M h h2 cl ch b cs st n es L U fun R L U => k (⟨jl, ju, pl, pu⟩ :: R) L U := rfl

theorem piecesF_sound (hl : l ≠ []) (hm : 0 < m) (hm' : m ≤ 25) {t : Tm} {st : List Iv} (v : Val Con X Y t.k) (w : Now X Y t st) {n : ℕ} (hn : 0 < n) {ξ : ℕ → Bool → ℕ → ℝ}
    (hξ : ∀ W ∈ l, ∀ leg, ∀ j < n, (j : ℝ) ≤ ξ W leg j * n ∧ ξ W leg j * n ≤ (j + 1 : ℕ)) {a1 a2 b1 b2 c1 c2 : Lin}
    (ha : ∀ j < n, mvs t.k.kx t.k.kx t.k.x (st.getD t.ix ⟨0, 0⟩) j n = ⟨(a1.at n j : ℕ), (a2.at n j : ℕ)⟩)
    (hb : ∀ j < n, mvs t.k.kx t.k.ky t.k.y (st.getD t.iy ⟨0, 0⟩) j n = ⟨(b1.at n j : ℕ), (b2.at n j : ℕ)⟩)
    (hc : ∀ j < n, mvs t.k.kx t.k.kz t.k.z (st.getD t.iz ⟨0, 0⟩) j n = ⟨(c1.at n j : ℕ), (c2.at n j : ℕ)⟩) :
    ∀ (j : ℕ) (_ : j ≤ n) (s r : ℕ) (L U : ℕ → ℕ) (k : ℕ → ℕ → Bool),
      piecesF (HB * ones l) (ones l) (21267647932558653966460912964485513215 * ones l) (2 ^ (m - 1)) (2 * 2 ^ (m - 1)) (2 ^ (m - 1) * 295147905162172956672 * ones l)
        ((2 ^ (m - 1) * 295147905196532695040 + 68719476735) * ones l) (pk l (wo m t.k.b)) (pk l (wo m t.k.c)) (295147905179352825856 * pk l (wo m t.k.a)) n a1 a2 b1 b2 c1 c2 j s r
        (pk l L) (pk l U) k = true →
      ∃ f g : ℕ → ℕ, k (pk l f) (pk l g) = true ∧ ∀ W ∈ l, f W ≤ L W + j * 2535301200456458802993406410752 ∧ g W ≤ U W + j * 2535301200456458802993406410752 ∧
        (f W : ℝ) - L W - j * 1267650600228229401496703205376 ≤ (∑ i ∈ Finset.range j, Ft Con X Y m ξ t W i) * u ^ 2 ∧
        (∑ i ∈ Finset.range j, Ft Con X Y m ξ t W i) * u ^ 2 ≤ (g W : ℝ) - U W - j * 1267650600228229401496703205376
  | 0, _, _, _, L, U, k, h => ⟨L, U, h, fun W _ => by simp⟩
  | j + 1, hj, s, r, L, U, k, h => by
    rw [piecesF_succ] at h
    simp only [fc_eq] at h
    have hp : (2:ℕ) ^ (m - 1) ≤ 16777216 := (Nat.pow_le_pow_right (by norm_num) (show m - 1 ≤ 24 by omega)).trans (by norm_num)
    have pt (W) (hW : W ∈ l) : Nx (a1.at n j) (a2.at n j) (pth Con X Y (Con t.k.b t.k.c) (ξ W (Con t.k.b t.k.c) j) t.k.b t.k.c * u) ∧
        Nx (b1.at n j) (b2.at n j) (pth Con X Y (Con t.k.b t.k.c) (ξ W (Con t.k.b t.k.c) j) t.k.a t.k.b * u) ∧
        Nx (c1.at n j) (c2.at n j) (pth Con X Y (Con t.k.b t.k.c) (ξ W (Con t.k.b t.k.c) j) t.k.a t.k.c * u) := by
      obtain ⟨s0, s1⟩ := hξ W hW (Con t.k.b t.k.c) j (by omega)
      have a1 := mvs_sound (Con := Con) (leg := Con t.k.b t.k.c) v.x w.x hn s0 s1
      have a2 := mvs_sound (Con := Con) (leg := Con t.k.b t.k.c) v.y w.y hn s0 s1
      have a3 := mvs_sound (Con := Con) (leg := Con t.k.b t.k.c) v.z w.z hn s0 s1
      rw [← v.kx, ← v.ky, v.kx, ← v.kx, hb j (by omega)] at a2
      rw [← v.kx, ← v.kz, v.kx, ← v.kx, hc j (by omega)] at a3
      rw [← v.kx, ha j (by omega)] at a1
      rw [v.kx] at a1 a2 a3
      exact ⟨in_nx a1, in_nx a2, in_nx a3⟩
    obtain ⟨W0, hW0⟩ := List.exists_mem_of_ne_nil l hl
    have nn {a b : ℕ} {r : ℝ} (h : Nx a b r) : a ≤ b := by exact_mod_cast h.1.trans h.2
    obtain ⟨f, g, r', h, c⟩ := cellF_sound hp (fun W _ => wo_lt m _ W hm) (fun W _ => wo_lt m _ W hm) (fun W _ => wo_lt m _ W hm) (nn (pt W0 hW0).1) (nn (pt W0 hW0).2.1) (nn (pt W0 hW0).2.2) h
    simp only [nadd, pk_add] at h
    obtain ⟨f', g', h, c'⟩ := piecesF_sound hl hm hm' v w hn hξ ha hb hc j (by omega) _ _ _ _ k h
    refine ⟨f', g', h, fun W hW => ?_⟩
    obtain ⟨c1, c2, c3⟩ := c W hW
    obtain ⟨d1, d2, d3, d4⟩ := c' W hW
    obtain ⟨p1, p2, p3⟩ := pt W hW
    obtain ⟨e1, e2⟩ := c3 _ _ _ p1 p2 p3
    have wv (v : ℕ) : (wo m v W : ℝ) - ((2 ^ (m - 1) : ℕ) : ℝ) = wr m W v := by unfold wr; push_cast; ring
    rw [wv, wv, wv] at e1 e2
    have e1'' : (f W : ℝ) - 1267650600228229401496703205376 ≤ Ft Con X Y m ξ t W j * u ^ 2 := e1
    have e2'' : Ft Con X Y m ξ t W j * u ^ 2 ≤ (g W : ℝ) - 1267650600228229401496703205376 := e2
    rw [Finset.sum_range_succ, add_mul]
    push_cast at d3 d4 ⊢
    refine ⟨by omega, by omega, by linarith only [d3, e1''], by linarith only [d4, e2'']⟩

theorem corF_sound {N : ℕ} (hl : l ≠ []) (hm : 0 < m) (hm' : m ≤ 25) {t : Tm} {st : List Iv} (v : Val Con X Y t.k) (w : Now X Y t st) (hN : t.k.a < N ∧ t.k.b < N ∧ t.k.c < N) {n : ℕ} (hn : 0 < n)
    {ξ : ℕ → Bool → ℕ → ℝ} (hξ : ∀ W ∈ l, ∀ leg, ∀ j < n, (j : ℝ) ≤ ξ W leg j * n ∧ ξ W leg j * n ≤ (j + 1 : ℕ)) {L U : ℕ → ℕ} {k : ℕ → ℕ → Bool}
    (h : corF (HB * ones l) (ones l) (21267647932558653966460912964485513215 * ones l) (2 ^ (m - 1)) (2 * 2 ^ (m - 1)) (2 ^ (m - 1) * 295147905162172956672 * ones l)
      ((2 ^ (m - 1) * 295147905196532695040 + 68719476735) * ones l) ((List.range N).map fun v => col m v l) t st n (pk l L) (pk l U) k = true) :
      ∃ f g : ℕ → ℕ, k (pk l f) (pk l g) = true ∧ ∀ W ∈ l, f W ≤ L W + n * 2535301200456458802993406410752 ∧ g W ≤ U W + n * 2535301200456458802993406410752 ∧
        (f W : ℝ) - L W - n * 1267650600228229401496703205376 ≤ (∑ i ∈ Finset.range n, Ft Con X Y m ξ t W i) * u ^ 2 ∧
        (∑ i ∈ Finset.range n, Ft Con X Y m ξ t W i) * u ^ 2 ≤ (g W : ℝ) - U W - n * 1267650600228229401496703205376 := by
  have gd (i : ℕ) (hi : i < N) : ((List.range N).map fun v => col m v l).getD i 0 = pk l (wo m i) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
    exact col_eq m i l
  unfold corF at h
  rw [gd _ hN.1, gd _ hN.2.1, gd _ hN.2.2] at h
  simp only [fc_eq, nmul, ivC_eq] at h
  obtain ⟨a1, a2, h, ha⟩ := ends2_sound hn h
  obtain ⟨b1, b2, h, hb⟩ := ends2_sound hn h
  obtain ⟨c1, c2, h, hc⟩ := ends2_sound hn h
  exact piecesF_sound hl hm hm' v w hn hξ ha hb hc n le_rfl _ _ _ _ k h

theorem edgesF_sound {N : ℕ} (hl : l ≠ []) (hm : 0 < m) (hm' : m ≤ 25) {st : List Iv} {n : ℕ} (hn : 0 < n) (hn' : n ≤ 16)
    {ξ : ℕ → Bool → ℕ → ℝ} (hξ : ∀ W ∈ l, ∀ leg, ∀ j < n, (j : ℝ) ≤ ξ W leg j * n ∧ ξ W leg j * n ≤ (j + 1 : ℕ)) :
    ∀ (es : List (Tm × Tm)) (_ : ∀ e ∈ es, EdOk N Con X Y st e) (L U : ℕ → ℕ) (k : List Rec → ℕ → ℕ → Bool),
      edgesF (HB * ones l) (ones l) (21267647932558653966460912964485513215 * ones l) (2 ^ (m - 1)) (2 * 2 ^ (m - 1)) (2 ^ (m - 1) * 295147905162172956672 * ones l)
        ((2 ^ (m - 1) * 295147905196532695040 + 68719476735) * ones l) (2 * n * 1267650600228229401496703205376) ((List.range N).map fun v => col m v l) st n es (pk l L) (pk l U) k = true →
      ∃ (R : List Rec) (f g : ℕ → ℕ), k R (pk l f) (pk l g) = true ∧ R.length = es.length ∧
        (∀ W ∈ l, f W ≤ L W + es.length * 2787593149816327892691964784081045188247552 ∧ g W ≤ U W + es.length * 2787593149816327892691964784081045188247552 ∧
          (f W : ℝ) - L W - es.length * 1393796574908163946345982392040522594123776 ≤ (es.map fun e => Pe Con X Y m ξ n e W).sum ∧
          (es.map fun e => Pe Con X Y m ξ n e W).sum ≤ (g W : ℝ) - U W - es.length * 1393796574908163946345982392040522594123776) ∧
        ∀ (i : ℕ) (h : i < es.length) (h' : i < R.length), ∃ jl ju pl pu : ℕ → ℕ, R[i] = ⟨pk l jl, pk l ju, pk l pl, pk l pu⟩ ∧
          ∀ W ∈ l, jl W < HB ∧ ju W < HB ∧ pl W < HB ∧ pu W < HB ∧
            (jl W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) ≤ Je Con X Y m ξ n es[i] W ∧ Je Con X Y m ξ n es[i] W ≤ (ju W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) ∧
            (f W : ℝ) - L W - pl W - (es.length - 1) * 1393796574908163946345982392040522594123776 + Pe Con X Y m ξ n es[i] W ≤ (es.map fun e => Pe Con X Y m ξ n e W).sum ∧
            (es.map fun e => Pe Con X Y m ξ n e W).sum ≤ (g W : ℝ) - U W - pu W - (es.length - 1) * 1393796574908163946345982392040522594123776 + Pe Con X Y m ξ n es[i] W
  | [], _, L, U, k, h => ⟨[], L, U, h, rfl, fun W _ => by simp, fun i h => by simp at h⟩
  | e :: es, ok, L, U, k, h => by
    have o := ok e List.mem_cons_self
    rw [edgesF_cons] at h
    rw [pk_zero l] at h
    obtain ⟨f1, g1, h, c1⟩ := corF_sound hl hm hm' o.v1 o.w1 o.n1 hn hξ h
    obtain ⟨f2, g2, h, c2⟩ := corF_sound hl hm hm' o.v2 o.w2 o.n2 hn hξ h
    rw [ivC_eq] at h
    have b0 : 2 * n * 1267650600228229401496703205376 ≤ 40564819207303340847894502572032 := by omega
    have b1 (W) (hW : W ∈ l) : f2 W ≤ 81129638414606681695789005144064 := by
      have := (c1 W hW).1; have := (c2 W hW).1; omega
    have b2 (W) (hW : W ∈ l) : g2 W ≤ 81129638414606681695789005144064 := by
      have := (c1 W hW).2.1; have := (c2 W hW).2.1; omega
    obtain ⟨x1, y1, h, d1⟩ := endL_sound b0 b1 b2 h
    obtain ⟨x2, y2, h, d2⟩ := endL_sound b0 b1 b2 h
    have big : 2787593149816327892691964784081045188247552 < HB := by unfold HB; norm_num
    have big' : 81129638414606681695789005144064 < HB := by unfold HB; norm_num
    simp only [mn2_eq] at h
    rw [mm_eq (fun W hW => (d1 W hW).1.trans big) fun W hW => (d2 W hW).1.trans big, mm_eq (fun W hW => (d1 W hW).2.1.trans big) fun W hW => (d2 W hW).2.1.trans big] at h
    simp only [fc_eq, nadd, pk_add] at h
    obtain ⟨R, f, g, h, len, s, r⟩ := edgesF_sound hl hm hm' hn hn' hξ es (fun e he => ok e (List.mem_cons_of_mem _ he)) _ _ _ h
    have J (W) (hW : W ∈ l) : (f2 W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) ≤ Je Con X Y m ξ n e W ∧ Je Con X Y m ξ n e W ≤ (g2 W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) := by
      obtain ⟨-, -, a1, a2⟩ := c1 W hW
      obtain ⟨-, -, a3, a4⟩ := c2 W hW
      unfold Je
      push_cast at a1 a2 ⊢
      constructor
      · linarith only [a1, a3]
      · linarith only [a2, a4]
    have P (W) (hW : W ∈ l) : ((min (x1 W) (x2 W) : ℕ) : ℝ) - 1393796574908163946345982392040522594123776 ≤ Pe Con X Y m ξ n e W ∧
        Pe Con X Y m ξ n e W ≤ ((max (y1 W) (y2 W) : ℕ) : ℝ) - 1393796574908163946345982392040522594123776 := by
      obtain ⟨j1, j2⟩ := J W hW
      obtain ⟨p1, p2⟩ := (d1 W hW).2.2 _ j1 j2
      obtain ⟨p3, p4⟩ := (d2 W hW).2.2 _ j1 j2
      have m1 : ((min (x1 W) (x2 W) : ℕ) : ℝ) ≤ x1 W := by exact_mod_cast min_le_left _ _
      have m2 : ((min (x1 W) (x2 W) : ℕ) : ℝ) ≤ x2 W := by exact_mod_cast min_le_right _ _
      have m3 : (y1 W : ℝ) ≤ ((max (y1 W) (y2 W) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      have m4 : (y2 W : ℝ) ≤ ((max (y1 W) (y2 W) : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
      exact mul_ends o.w1.x.1 o.w1.x.2 (by linarith only [m1, p1]) (by linarith only [m2, p3]) (by linarith only [m3, p2]) (by linarith only [m4, p4])
    refine ⟨_, f, g, h, by simp [len], fun W hW => ?_, fun i hi hi' => ?_⟩
    · obtain ⟨s1, s2, s3, s4⟩ := s W hW
      obtain ⟨p1, p2⟩ := P W hW
      have := (d1 W hW).1
      have := (d1 W hW).2.1
      have := (d2 W hW).2.1
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [Nat.cast_add] at s3 s4
      push_cast at s3 s4 p1 p2 ⊢
      refine ⟨by omega, by omega, by linarith only [s3, p1], by linarith only [s4, p2]⟩
    · cases i with
      | zero =>
        refine ⟨f2, g2, _, _, rfl, fun W hW => ?_⟩
        obtain ⟨-, -, s3, s4⟩ := s W hW
        obtain ⟨p1, p2⟩ := P W hW
        obtain ⟨j1, j2⟩ := J W hW
        refine ⟨(b1 W hW).trans_lt big', (b2 W hW).trans_lt big', (min_le_left _ _).trans_lt ((d1 W hW).1.trans big), max_lt ((d1 W hW).2.1.trans big) ((d2 W hW).2.1.trans big), j1, j2, ?_, ?_⟩
        · simp only [List.length_cons, List.map_cons, List.sum_cons, List.getElem_cons_zero]
          rw [Nat.cast_add] at s3
          push_cast at s3 ⊢
          linarith only [s3]
        · simp only [List.length_cons, List.map_cons, List.sum_cons, List.getElem_cons_zero]
          rw [Nat.cast_add] at s4
          push_cast at s4 ⊢
          linarith only [s4]
      | succ i =>
        obtain ⟨jl, ju, pl, pu, e1, q⟩ := r i (by simpa using hi) (by simpa using hi')
        refine ⟨jl, ju, pl, pu, by simpa using e1, fun W hW => ?_⟩
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := q W hW
        obtain ⟨p1, p2⟩ := P W hW
        refine ⟨q1, q2, q3, q4, by simpa using q5, by simpa using q6, ?_, ?_⟩
        · simp only [List.length_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          rw [Nat.cast_add] at q7
          push_cast at q7 p1 ⊢
          linarith only [q7, p1]
        · simp only [List.length_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          rw [Nat.cast_add] at q8
          push_cast at q8 p2 ⊢
          linarith only [q8, p2]

theorem Pass.soundF {N : ℕ} {E : List (ℕ × ℕ)} {es : List (Tm × Tm)} (idx : es.map (fun e => e.1.ix) = List.range E.length)
    (ok : ∀ e ∈ es, (e.1.At E ∧ e.2.At E) ∧ (Val Con X Y e.1.k ∧ Val Con X Y e.2.k) ∧ (e.1.k.a < N ∧ e.1.k.b < N ∧ e.1.k.c < N) ∧ (e.2.k.a < N ∧ e.2.k.b < N ∧ e.2.k.c < N))
    (rel : ∀ (w : ℕ → ℝ) (n : ℕ), 0 < n → ∃ ξ : Bool → ℕ → ℝ, (∀ leg, ∀ j < n, (j : ℝ) ≤ ξ leg j * n ∧ ξ leg j * n ≤ (j + 1 : ℕ) ∧ 0 ≤ ξ leg j ∧ ξ leg j ≤ 1) ∧
      (es.map fun e => (∑ j ∈ Finset.range n, (Fg w (pth Con X Y (Con e.1.k.b e.1.k.c) (ξ (Con e.1.k.b e.1.k.c) j)) (tri e.1.k)
        + Fg w (pth Con X Y (Con e.2.k.b e.2.k.c) (ξ (Con e.2.k.b e.2.k.c) j)) (tri e.2.k))) * del X Y e.1.k.b e.1.k.c).sum = 0)
    {p : Pass} {st : List Iv} {k : List Iv → Bool} (r : Rt X Y E st) (h : p.runF N m es st k = true) : ∃ st', k st' = true ∧ Rt X Y E st' := by
  unfold Pass.runF at h
  simp only [nd_iff] at h
  obtain ⟨n0, n1, m0, m1, el, ne, h⟩ := h
  have ne : p.rows ≠ [] := fun e => by rw [e] at ne; cases ne
  have n0 := (Nat.blt_eq).mp n0
  have n1 := Nat.le_of_ble_eq_true n1
  have m0 := (Nat.blt_eq).mp m0
  have m1 := Nat.le_of_ble_eq_true m1
  have el := Nat.le_of_ble_eq_true el
  rw [fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, colsC_eq] at h
  rw [show Nat.mul HB (ones p.rows) = HB * ones p.rows from rfl, show Nat.pow 2 (Nat.sub m 1) = 2 ^ (m - 1) from rfl,
    show Nat.mul 21267647932558653966460912964485513215 (ones p.rows) = 21267647932558653966460912964485513215 * ones p.rows from rfl,
    show Nat.mul (Nat.mul (2 ^ (m - 1)) 295147905162172956672) (ones p.rows) = 2 ^ (m - 1) * 295147905162172956672 * ones p.rows from rfl,
    show Nat.mul (Nat.add (Nat.mul (2 ^ (m - 1)) 295147905196532695040) 68719476735) (ones p.rows) = (2 ^ (m - 1) * 295147905196532695040 + 68719476735) * ones p.rows from rfl,
    show Nat.mul 2 (2 ^ (m - 1)) = 2 * 2 ^ (m - 1) from rfl, show Nat.mul (Nat.mul 2 p.n) 1267650600228229401496703205376 = 2 * p.n * 1267650600228229401496703205376 from rfl] at h
  choose ξ hξ zero using fun W : ℕ => rel (wr m W) p.n n0
  have good : ∀ e ∈ es, EdOk N Con X Y st e := fun e he => by
    obtain ⟨⟨a1, a2⟩, ⟨v1, v2⟩, n1, n2⟩ := ok e he
    exact ⟨v1, v2, a1.now r, a2.now r, n1, n2⟩
  rw [pk_zero p.rows] at h
  obtain ⟨R, f, g, h, len, s, rr⟩ := edgesF_sound ne m0 m1 n0 n1 (ξ := ξ) (fun W _ leg j hj => ⟨(hξ W leg j hj).1, (hξ W leg j hj).2.1⟩) es good _ _ _ h
  rw [fc_eq, nd_iff, stC_eq, nmul, nsub] at h
  obtain ⟨ups, h⟩ := h
  refine ⟨_, h, upd_sound p.ups r fun q hq hi => ?_⟩
  have le : es.length = E.length := by simpa using congrArg List.length idx
  have i0 : q.i < es.length := by omega
  have ix : es[q.i].1.ix = q.i := by
    have := congrArg (fun l => l[q.i]?) idx
    simpa [i0, hi] using this
  have mem := List.getElem_mem i0
  have now := (good _ mem).w1.x
  rw [ix] at now
  have z : ∀ W ∈ p.rows, (es.map fun e => Pe Con X Y m ξ p.n e W).sum = 0 := fun W _ => by
    have e : (es.map fun e => Pe Con X Y m ξ p.n e W) = es.map fun e => u ^ 3 * ((∑ j ∈ Finset.range p.n, (Fg (wr m W) (pth Con X Y (Con e.1.k.b e.1.k.c) (ξ W (Con e.1.k.b e.1.k.c) j)) (tri e.1.k)
        + Fg (wr m W) (pth Con X Y (Con e.2.k.b e.2.k.c) (ξ W (Con e.2.k.b e.2.k.c) j)) (tri e.2.k))) * del X Y e.1.k.b e.1.k.c) := by
      refine List.map_congr_left fun e _ => ?_
      unfold Pe Je Ft
      rw [Finset.sum_add_distrib]
      ring
    rw [e, List.sum_map_mul_left, zero W, mul_zero]
  have bd : ∀ W ∈ p.rows, f W < HB ∧ g W < HB := fun W hW => by
    obtain ⟨a, b, -, -⟩ := s W hW
    have : es.length * 2787593149816327892691964784081045188247552 ≤ 256 * 2787593149816327892691964784081045188247552 := Nat.mul_le_mul_right _ el
    have hb : 256 * 2787593149816327892691964784081045188247552 < HB := by unfold HB; norm_num
    omega
  have told := upOk_sound len bd rr z i0 now ((all_iff.mp ups) q hq)
  have e := del_has (X := X) (Y := Y) (ok _ mem).1.1.x.2
  rw [ix] at e
  rw [e]
  exact told
end real
/-- **All passes of a frame.** -/
theorem _root_.Tammes.Loc.K.Frame.goes_fast (F : Frame) (ok : F.ok = true) {start : List Iv} {l : List Pass} {fin : List Iv → Bool} (g : F.fast start l fin = true) : F.Goes start fin := by
  intro X Y hX hT hY E hE M hM s hs n2 r
  simp only [Frame.fast, Bool.and_eq_true] at g
  obtain ⟨Con, idx, h, rel⟩ := F.core ok hX hT hY hE hM hs n2 (subs_sound g.1 r)
  have go : ∀ (l : List Pass) (st : List Iv), runsF F.N F.m F.es fin l st = true → Rt (ex X) (ex Y) F.E st → ∃ st, fin st = true ∧ Rt (ex X) (ex Y) F.E st := by
    intro l
    induction l with
    | nil => intro st h r; exact ⟨st, h, r⟩
    | cons p l ih =>
      intro st q r
      obtain ⟨st', a, b⟩ := Pass.soundF idx h rel r q
      exact ih st' a b
  exact go l start g.2 r

theorem _root_.Tammes.Loc.K.Frame.goes_fast7 (F : Frame) {A : List N3} (ok : F.ok7 A = true) {start : List Iv} {l : List Pass} {fin : List Iv → Bool} (g : F.fast start l fin = true) : F.Goes start fin := by
  intro X Y hX hT hY E hE M hM s hs n2 r
  simp only [Frame.fast, Bool.and_eq_true] at g
  obtain ⟨Con, idx, h, rel⟩ := F.core7 ok hX hT hY hE hM hs n2 (subs_sound g.1 r)
  have go : ∀ (l : List Pass) (st : List Iv), runsF F.N F.m F.es fin l st = true → Rt (ex X) (ex Y) F.E st → ∃ st, fin st = true ∧ Rt (ex X) (ex Y) F.E st := by
    intro l
    induction l with
    | nil => intro st h r; exact ⟨st, h, r⟩
    | cons p l ih =>
      intro st q r
      obtain ⟨st', a, b⟩ := Pass.soundF idx h rel r q
      exact ih st' a b
  exact go l start g.2 r

end Tammes.Loc.K.Ps
#print axioms Tammes.Loc.K.Frame.goes_fast
#print axioms Tammes.Loc.K.Frame.goes_fast7
