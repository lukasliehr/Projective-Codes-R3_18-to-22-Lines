import Lines.CertPairEndK
import Lines.CertPairAut
import Tammes.CertIso

/-! # The ends: renumbering and the neighbourhood of the best configuration

`SOutL.iso`: an excluded triangulation is excluded in every numbering (that respects the antipodes). `nears_of`: a tree whose only exit is a box in the neighbourhood of a reference proves `SNearsL`. -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Tammes.CertK.Row Hull27
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (nth co Good blt_no)

variable {n N : ℕ} (h : N = n + n) [NeZero N] {F G : ℕ} {EL : List (ℕ × ℕ)}

def LabQ (n F : ℕ) : Prop := ∀ t ∈ decQ (2 * n - 2) F, t.1 < 2 * n ∧ t.2.1 < 2 * n ∧ t.2.2 < 2 * n
omit h [NeZero N] in
theorem labQ_sound (q : labQ n F = true) : LabQ n F := fun t ht => by
  unfold labQ at q
  rw [List.all_eq_true] at q
  have := q t ht
  simp only [and2_iff] at this
  exact ⟨by simpa using this.1, by simpa using this.2.1, by simpa using this.2.2⟩

theorem ap_lt {V : ℕ} (a : ∀ x < n, im V x < 2 * n) {x : ℕ} (hx : x < 2 * n) : ap n V x < 2 * n := by
  have tl : ∀ {u}, u < 2 * n → tauN n u < 2 * n := fun {u} hu => by rw [tauN_eq]; split_ifs <;> omega
  rw [ap_eq]; split_ifs with k
  · exact a x k
  · exact tl (a _ (by omega))
theorem ap_tau {V : ℕ} (a : ∀ x < n, im V x < 2 * n) {x : ℕ} (hx : x < 2 * n) : ap n V (tauN n x) = tauN n (ap n V x) := by
  rw [ap_eq, ap_eq]
  by_cases k : x < n
  · have e : tauN n x = x + n := by rw [tauN_eq, if_pos k]
    rw [e, if_neg (by omega), if_pos k, Nat.add_sub_cancel]
  · have e : tauN n x = x - n := by rw [tauN_eq, if_neg k]
    rw [e, if_pos (by omega), if_neg k]
    have := a (x - n) (by omega)
    generalize im V (x - n) = u at *
    rw [tauN_eq, tauN_eq]; split_ifs <;> omega

/-- the permutation of the points that belongs to `V` -/
theorem permQ_sound {V W : ℕ} (q : permQ n V W = true) : ∃ ρ : Equiv.Perm (Fin N), Comm h ρ ∧ (∀ x < 2 * n, ρ (fin N x) = fin N (ap n V x) ∧ ap n V x < 2 * n) ∧
    ∀ x < 2 * n, ρ.symm (fin N x) = fin N (ap n W x) ∧ ap n W x < 2 * n := by
  unfold permQ at q
  simp only [List.all_eq_true, List.mem_range, and2_iff] at q
  have a : ∀ x < n, im V x < 2 * n := fun x hx => by simpa using (q x hx).1
  have b : ∀ x < n, im W x < 2 * n := fun x hx => by simpa using (q x hx).2.1
  have c : ∀ x < n, ap n W (im V x) = x := fun x hx => Nat.eq_of_beq_eq_true (q x hx).2.2.1
  have d : ∀ x < n, ap n V (im W x) = x := fun x hx => Nat.eq_of_beq_eq_true (q x hx).2.2.2
  have inv : ∀ {V W : ℕ}, (∀ x < n, im V x < 2 * n) → (∀ x < n, im W x < 2 * n) → (∀ x < n, ap n W (im V x) = x) → ∀ x < 2 * n, ap n W (ap n V x) = x := fun {V W} a b c x hx => by
    by_cases k : x < n
    · rw [ap_eq n V, if_pos k]; exact c x k
    · rw [ap_eq n V, if_neg k, ap_tau b (a _ (by omega)), c _ (by omega), tauN_eq, if_pos (by omega)]; omega
  let f : Fin N → Fin N := fun x => ⟨ap n V x.1, by have := ap_lt a (x := x.1) (by have := x.2; omega); omega⟩
  let g : Fin N → Fin N := fun x => ⟨ap n W x.1, by have := ap_lt b (x := x.1) (by have := x.2; omega); omega⟩
  let ρ : Equiv.Perm (Fin N) := ⟨f, g, fun x => Fin.ext (inv a b c x.1 (by have := x.2; omega)), fun x => Fin.ext (inv b a d x.1 (by have := x.2; omega))⟩
  have tv : ∀ x : Fin N, (tau h x).1 = tauN n x.1 := fun x => by rw [tau_val, tauN_eq]
  refine ⟨ρ, fun x => Fin.ext ?_, fun x hx => ⟨Fin.ext ?_, ap_lt a hx⟩, fun x hx => ⟨Fin.ext ?_, ap_lt b hx⟩⟩
  · show ap n V (tau h x).1 = (tau h (f x)).1
    rw [tv, tv]; exact ap_tau a (by have := x.2; omega)
  · rw [fin_val (by have := ap_lt a hx; omega)]; show ap n V (fin N x : Fin N).1 = _; rw [fin_val (by omega)]
  · rw [fin_val (by have := ap_lt b hx; omega)]; show ap n W (fin N x : Fin N).1 = _; rw [fin_val (by omega)]

/-- a bit of the set is a triple of the lift -/
theorem hasT_of_bit' (n32 : n ≤ 32) (m : LabQ n F) {x y z : ℕ} (hx : x < N) (hy : y < N) (k : InF6 n (decQ (2 * n - 2) F) (cod x y z)) : HasT (full h (triQ N n F)) (fin N x) (fin N y) (fin N z) := by
  obtain ⟨t, ht, k⟩ := k
  obtain ⟨l1, l2, l3⟩ := m t ht
  have tl : ∀ {u}, u < 2 * n → tauN n u < 64 := fun {u} hu => by rw [tauN_eq]; split_ifs <;> omega
  have base : HasT (full h (triQ N n F)) (fin N t.1) (fin N t.2.1) (fin N t.2.2) :=
    .inl (List.mem_append_left _ (List.mem_map_of_mem (f := fun t : ℕ × ℕ × ℕ => ((fin N t.1, fin N t.2.1, fin N t.2.2) : Triple N)) ht))
  have rot : ∀ {a b c : Fin N}, HasT (full h (triQ N n F)) a b c → HasT (full h (triQ N n F)) b c a := fun q => by rcases q with q | q | q <;> [exact .inr (.inr q); exact .inl q; exact .inr (.inl q)]
  have mt := hasT_mate h base
  rw [← fin_tauN h (by omega), ← fin_tauN h (by omega), ← fin_tauN h (by omega)] at mt
  rcases k with k | k | k | k | k | k
  · obtain ⟨rfl, rfl, rfl⟩ := cod_inj (by omega) (by omega) (by omega) (by omega) k; exact base
  · obtain ⟨rfl, rfl, rfl⟩ := cod_inj (by omega) (by omega) (by omega) (by omega) k; exact rot base
  · obtain ⟨rfl, rfl, rfl⟩ := cod_inj (by omega) (by omega) (by omega) (by omega) k; exact rot (rot base)
  · obtain ⟨rfl, rfl, rfl⟩ := cod_inj (by omega) (by omega) (tl l2) (tl l1) k; exact mt
  · obtain ⟨rfl, rfl, rfl⟩ := cod_inj (by omega) (by omega) (tl l1) (tl l3) k; exact rot mt
  · obtain ⟨rfl, rfl, rfl⟩ := cod_inj (by omega) (by omega) (tl l3) (tl l2) k; exact rot (rot mt)

/-- the triples of `F` go to triples of `G` -/
theorem mapsQ_sound (n32 : n ≤ 32) (lF : LabQ n F) (lG : LabQ n G) {V : ℕ} {ρ : Fin N → Fin N} (hc : ∀ x, ρ (tau h x) = tau h (ρ x)) (hρ : ∀ x < 2 * n, ρ (fin N x) = fin N (ap n V x) ∧ ap n V x < 2 * n)
    (q : mapsQ n F G V = true) : MapsT (full h (triQ N n F)) (full h (triQ N n G)) ρ := by
  unfold mapsQ at q
  rw [fast_force, List.all_eq_true] at q
  have key : ∀ t ∈ decQ (2 * n - 2) F, HasT (full h (triQ N n G)) (ρ (fin N t.1)) (ρ (fin N t.2.1)) (ρ (fin N t.2.2)) := fun t ht => by
    obtain ⟨d1, d2, d3⟩ := lF t ht
    rw [(hρ _ d1).1, (hρ _ d2).1, (hρ _ d3).1]
    have := (hρ _ d1).2; have := (hρ _ d2).2
    refine hasT_of_bit' h n32 lG (by omega) (by omega) ((fset_bit _ _ _ (tb_bit (q t ht))).resolve_left ?_)
    simp
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
    exact key t ht
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    have := hasT_mate h (key t ht)
    simp only [mateT]
    rw [hc, hc, hc]; exact this

/-- **The test of a renumbering**: `ρ` leads from the labels of `F` to those of `G`. -/
theorem isoQ_sound {V W : ℕ} (q : isoQ n F G V W = true) : ∃ ρ : Equiv.Perm (Fin N), Comm h ρ ∧ (∀ x < 2 * n, ρ.symm (fin N x) = fin N (ap n W x) ∧ ap n W x < 2 * n) ∧
    MapsT (full h (triQ N n F)) (full h (triQ N n G)) ρ ∧ MapsT (full h (triQ N n G)) (full h (triQ N n F)) ρ.symm := by
  unfold isoQ at q
  simp only [and2_iff] at q
  obtain ⟨a, ⟨b1, b2⟩, c, d, e⟩ := q
  obtain ⟨ρ, h1, h2, h3⟩ := permQ_sound h c
  exact ⟨ρ, h1, h3, mapsQ_sound h (Nat.le_of_ble_eq_true a) (labQ_sound b1) (labQ_sound b2) h1 h2 d, mapsQ_sound h (Nat.le_of_ble_eq_true a) (labQ_sound b2) (labQ_sound b1) h1.symm h3 e⟩

theorem full_len (F : ℕ) : (full h (triQ N n F)).length = 2 * (2 * n - 2) := by
  have a := decQ_len (2 * n - 2) F
  have b : (triQ N n F).length = 2 * n - 2 := (List.length_map ..).trans a
  have c : (full h (triQ N n F)).length = (triQ N n F).length + (triQ N n F).length := (List.length_append ..).trans (congrArg _ (List.length_map ..))
  omega

variable {c0 : ℝ}
/-- **An excluded triangulation is excluded in every numbering.** -/
theorem out_iso {V W : ℕ} (q : isoQ n F G V W = true) (k : SOutL h c0 (full h (triQ N n F))) : SOutL h c0 (full h (triQ N n G)) := fun X T R g s sep S Sh => by
  obtain ⟨ρ, c, _, m1, m2⟩ := isoQ_sound h q
  rcases Shows.iso S.reg Sh (by rw [full_len, full_len]) (Or.inl ⟨m1, m2⟩) with r | r
  · exact k X T R g _ sep { S with comm := c.trans S.comm } r
  · exact k X _ _ _ _ sep (Seen.flip { S with comm := c.trans S.comm }) r

/-- the entries `(i, G, V, W)` of `D`: `V`, `W` is a renumbering from the triangulation number `i` of the list `A` to `G` -/
def isosQ (n : ℕ) (A : List ℕ) (D : List (ℕ × ℕ × ℕ × ℕ)) : Bool := D.all fun d => and2 (Nat.blt d.1 A.length) (isoQ n (nth 0 A d.1) d.2.1 d.2.2.1 d.2.2.2)
theorem isos_out {A : List ℕ} (k : ∀ F ∈ A, SOutL h c0 (full h (triQ N n F))) {D : List (ℕ × ℕ × ℕ × ℕ)} (q : isosQ n A D = true) : ∀ G ∈ D.map fun d => d.2.1, SOutL h c0 (full h (triQ N n G)) := by
  intro G hG
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hG
  obtain ⟨a, b⟩ := and2_iff.mp (List.all_eq_true.mp q d hd)
  exact out_iso h b (k _ (nth_mem (z := 0) (Nat.le_of_ble_eq_true a)))
/-- a list of triangulations: those of `H` are excluded, the others are the list `A` in the same order -/
theorem outs_of {A H L : List ℕ} (e : (L.filter fun F => !(H.any (Nat.beq F))) = A) (a : ∀ F ∈ A, SOutL h c0 (full h (triQ N n F))) (b : ∀ F ∈ H, SOutL h c0 (full h (triQ N n F))) :
    ∀ F ∈ L, SOutL h c0 (full h (triQ N n F)) := fun F hF => by
  cases c : H.any (Nat.beq F) with
  | true => obtain ⟨G, hG, e'⟩ := List.any_eq_true.mp c; rw [Nat.eq_of_beq_eq_true e']; exact b G hG
  | false => exact a F (e ▸ List.mem_filter.mpr ⟨hF, by rw [c]; rfl⟩)

/-! ### The neighbourhood of the reference -/
/-- the edges `E` of the reference (labels of `G`) are edges of the map `F`, and the box `Z` keeps their inner products within `dn / dd` of `tp / 10 ^ 24` -/
def endQ (n : ℕ) (EL : List (ℕ × ℕ)) (E : List (Fin N × Fin N)) (cn cd : ℤ) (tp : Fin N → Fin N → ℤ) (dn dd : ℤ) (W Z : ℕ) : Bool :=
  decide (0 < cd ∧ cn < cd ∧ 0 < dd) && E.all fun e => dartQ n EL (ap n W e.1.1) (ap n W e.2.1) && inside cn cd (tp e.1 e.2) dn dd (fld Z (eidQ n EL (ap n W e.1.1) (ap n W e.2.1)))

/-- the lines `X` are, in some numbering, near to the reference `p` with the triangulation `M` -/
def NearL (h : N = n + n) (E : List (Fin N × Fin N)) (M : List (Triple N)) (p : Fin N → Fin N → ℝ) (del : ℝ) (X : Fin n → V) : Prop :=
  ∃ ρ : Equiv.Perm (Fin N), Comm h ρ ∧ Near E M p del (lift h X ∘ ρ)

/-- a configuration in an exit box that passes the tests is near to the reference -/
theorem Cfg.near {Z : ℕ} {X : Fin n → V} {s : Equiv.Perm (Fin N)} (C : Cfg h c0 F EL Z X s) {v w : ℕ} (iso : isoQ n F G v w = true) {E : List (Fin N × Fin N)} {cn cd dn dd : ℤ}
    {tp : Fin N → Fin N → ℤ} (hc : c0 = (cn : ℝ) / cd) (e : endQ n EL E cn cd tp dn dd w Z = true) :
    NearL h E (full h (triQ N n G)) (fun i j => (tp i j : ℝ) / 10 ^ 24) ((dn : ℝ) / dd) X := by
  obtain ⟨T, R, g, S, Sh, B⟩ := C
  obtain ⟨ρ, c, h3, _, m2⟩ := isoQ_sound h iso
  unfold endQ at e
  simp only [Bool.and_eq_true, List.all_eq_true] at e
  obtain ⟨e1, e2⟩ := e
  obtain ⟨hd, hn, dd0⟩ := of_decide_eq_true e1
  have fv : ∀ x : Fin N, fin N x.1 = x := fun x => Fin.ext (Nat.mod_eq_of_lt x.2)
  have wv : ∀ x : Fin N, ρ.symm x = fin N (ap n w x.1) := fun x => by
    have := (h3 x.1 (by have := x.2; omega)).1
    rwa [fv] at this
  refine ⟨ρ.symm.trans s, c.symm.trans S.comm, fun e he => ?_, ?_⟩
  · obtain ⟨a, b⟩ := e2 e he
    have d := dartQ_sound a
    have k := B _ d.lt
    rw [d.xe_eq h S.comm, ← wv, ← wv] at k
    rw [hc] at k
    exact inside_ok hd hn dd0 b k
  · obtain ⟨e, he, o⟩ := S.toMetric.ori
    refine ⟨e, he, fun f hf => ?_⟩
    have k := HasT.tri (s := s) Sh (m2 f hf)
    have := o _ _ k.xu
    rw [k.a.next] at this; exact this

/-- the triangulation in the labels of the certificate, then the tree -/
theorem Into.exits (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {Ls : List ℕ} (q : Into h c0 F EL (rootQ EL.length) Ls) {v w : ℕ} (iso : isoQ n F G v w = true) {X : Fin n → V} {T : Atlas N}
    {R g : Fin N → Fin N → ℝ} {s : Equiv.Perm (Fin N)} (sep : SepL c0 X) (S : Seen h c0 X T R g s) (Sh : Shows T s (full h (triQ N n G))) : ∃ Z ∈ Ls, ∃ s', Cfg h c0 F EL Z X s' := by
  obtain ⟨ρ, c, _, m1, m2⟩ := isoQ_sound h iso
  have K : ∃ T R g, Seen h c0 X T R g (ρ.trans s) ∧ Shows T (ρ.trans s) (full h (triQ N n F)) := by
    rcases Shows.iso S.reg Sh (by rw [full_len, full_len]) (Or.inl ⟨m1, m2⟩) with r | r
    · exact ⟨T, R, g, { S with comm := c.trans S.comm }, r⟩
    · exact ⟨_, _, _, Seen.flip { S with comm := c.trans S.comm }, r⟩
  obtain ⟨T, R, g, S, Sh⟩ := K
  exact q X _ sep (start h h0 h1 m sep S Sh)

/-- the box `Z` passes the test with one of the renumberings `D` -/
def atQ (n : ℕ) (EL : List (ℕ × ℕ)) (E : List (Fin N × Fin N)) (cn cd : ℤ) (tp : Fin N → Fin N → ℤ) (dn dd : ℤ) (D : List (ℕ × ℕ)) (Z : ℕ) : Bool := D.any fun d => endQ n EL E cn cd tp dn dd d.2 Z
theorem Cfg.near_at {Z : ℕ} {X : Fin n → V} {s : Equiv.Perm (Fin N)} (C : Cfg h c0 F EL Z X s) {D : List (ℕ × ℕ)} (iso : (D.all fun d => isoQ n F G d.1 d.2) = true) {E : List (Fin N × Fin N)}
    {cn cd dn dd : ℤ} {tp : Fin N → Fin N → ℤ} (hc : c0 = (cn : ℝ) / cd) (e : atQ n EL E cn cd tp dn dd D Z = true) :
    NearL h E (full h (triQ N n G)) (fun i j => (tp i j : ℝ) / 10 ^ 24) ((dn : ℝ) / dd) X := by
  obtain ⟨d, hd, e⟩ := List.any_eq_true.mp e
  exact C.near h (List.all_eq_true.mp iso d hd) hc e

/-- **A tree with exits in the neighbourhood of one reference.** `D`: the renumberings that lead from the labels of the certificate to those of the reference (`V`, and `W` back). -/
theorem nears_ends (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {Ls : List ℕ} (q : Into h c0 F EL (rootQ EL.length) Ls) {D : List (ℕ × ℕ)} (ne : D ≠ [])
    (iso : (D.all fun d => isoQ n F G d.1 d.2) = true) {E : List (Fin N × Fin N)} {cn cd dn dd : ℤ} {tp : Fin N → Fin N → ℤ} (e : Ls.all (atQ n EL E cn cd tp dn dd D) = true)
    (hc : c0 = (cn : ℝ) / cd) {c : ℝ} (cc : c ≤ c0) : SNearsL h c0 c E (full h (triQ N n G)) [fun i j => (tp i j : ℝ) / 10 ^ 24] ((dn : ℝ) / dd) := fun X T R g s sep S Sh => by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨Z, hZ, s', C⟩ := Into.exits h h0 h1 m q (List.all_eq_true.mp iso d hd) (sep.mono cc) S Sh
  obtain ⟨ρ, a, b⟩ := C.near_at h iso hc (List.all_eq_true.mp e Z hZ)
  exact ⟨ρ, a, _, List.mem_singleton_self _, b⟩

/-- **A tree with one exit in the neighbourhood of the reference.** -/
theorem nears_of (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {Z0 Z : ℕ} (e0 : Z0 = rootQ EL.length) (q : Into h c0 F EL Z0 [Z]) {V W : ℕ} (iso : isoQ n F G V W = true)
    {E : List (Fin N × Fin N)} {cn cd : ℤ} {tp : Fin N → Fin N → ℤ} {dn dd : ℤ} (hc : c0 = (cn : ℝ) / cd) (e : endQ n EL E cn cd tp dn dd W Z = true) {c : ℝ} (cc : c ≤ c0) :
    SNearsL h c0 c E (full h (triQ N n G)) [fun i j => (tp i j : ℝ) / 10 ^ 24] ((dn : ℝ) / dd) :=
  nears_ends h h0 h1 m (e0 ▸ q) (D := [(V, W)]) (by simp) (by simpa using iso) (by simpa [atQ] using e) hc cc

omit [NeZero N] in
theorem NearL.congruent {E : List (Fin N × Fin N)} {M : List (Triple N)} {p : Fin N → Fin N → ℝ} {del c : ℝ} {X Y : Fin n → V} (k : NearL h E M p del Y) (hc : -1 ≤ c) (sep : SepL c Y)
    (u : SUniqueL h c X E M p del) : CongruentL Y X := by
  obtain ⟨ρ, r, near⟩ := k
  rw [r.lift] at near
  exact (r.congruent Y).symm.trans (u _ (sep.pull hc r) near)

/-- **A tree with exits near to several references**, all of them numberings of the same configuration `X` (17 lines: the triangulation of the hull is not unique, and two of the four
triangulations have the same type). -/
theorem ends_unique (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {Ls : List ℕ} (q : Into h c0 F EL (rootQ EL.length) Ls) {v w : ℕ} (iso : isoQ n F G v w = true) {c : ℝ} (c1 : -1 ≤ c) (cc : c ≤ c0)
    {X : Fin n → V} (k : ∀ Z ∈ Ls, ∀ (Y : Fin n → V) s', Cfg h c0 F EL Z Y s' → ∃ E M p del, NearL h E M p del Y ∧ SUniqueL h c X E M p del) :
    SEndL h c0 c (full h (triQ N n G)) fun Y => CongruentL Y X := fun Y T R g s sep S Sh => by
  obtain ⟨Z, hZ, s', C⟩ := Into.exits h h0 h1 m q iso (sep.mono cc) S Sh
  obtain ⟨E, M, p, del, a, u⟩ := k Z hZ Y s' C
  exact a.congruent h c1 sep u
end Lines.Pair
#print axioms Lines.Pair.out_iso
#print axioms Lines.Pair.isos_out
#print axioms Lines.Pair.outs_of
#print axioms Lines.Pair.nears_ends
#print axioms Lines.Pair.nears_of
#print axioms Lines.Pair.ends_unique
