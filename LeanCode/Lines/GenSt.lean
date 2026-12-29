import Lines.GenPart

/-! # What a state of the search means

`Env`: the triangulation belongs to the class. `Real`: the state `K H Z G s` is a part of the triangulation, with the vertices `φ x` of the labels `x`. The lemmas `Real.add` (one more face), `Real.new` (one more
label), `Real.set` (one more degree) and `Real.pays` (one more price) are the only changes. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}

/-- the digits `g 0, …, g (n - 1)` behind the number `k` -/
def wn : (ℕ → ℕ) → ℕ → ℕ → ℕ
  | _, 0, k => k
  | g, n + 1, k => wn (fun i => g (i + 1)) n (16 * k + g 0)

/-- the entry `i` of the dictionary -/
def ent (C : Cls) (i : ℕ) : ℕ := C.dict >>> (64 * i) &&& 18446744073709551615
def price (C : Cls) (i k : ℕ) : ℕ := ent C i >>> 40 - if k = C.rd then C.p0 else 0

/-- **The class**: `2 n` vertices, the degrees are in `C.ds`, the prices `cost` have the sum `2 C.B`, and the entries of the dictionary are lower bounds of prices. -/
structure Env (T : Atlas N) (τ : Equiv.Perm (Fin N)) (C : Cls) (cost : Fin N → ℕ) (n : ℕ) : Prop where
  q : Quo T τ
  N2 : N = 2 * n
  n31 : n ≤ 31
  full : C.full = (2 ^ (2 * n) - 1) <<< 2
  few : C.few = 2 ^ (2 * n)
  D9 : C.D ≤ 9
  deg : ∀ v, (T.nbr v).card ∈ C.ds
  dD : ∀ d ∈ C.ds, d ≤ C.D
  p3 : C.p3 ≠ 0 → ∀ x a b, T.edge x a → T.edge a b → ¬ T.edge b (τ x)
  cost_anti : ∀ v, cost (τ v) = cost v
  sum : ∑ v, cost v ≤ 2 * C.B
  dict : ∀ i k g, (∀ j, g j < 16) → ent C i &&& 1099511627775 = wn g k k → price C i k = 0 ∨ (k ≠ 0 ∧ g 1 ≠ 0 ∧ ∀ v u, (T.nbr v).card = k → T.edge v u →
    (∀ j < k, g j = 0 ∨ g j = (T.nbr (T.ringAt v u j)).card) → price C i k ≤ cost v)

def Lb (G x : ℕ) : Prop := x < 64 ∧ G.testBit (256 + x) = true
/-- the known third vertices -/
def tf (H x y : ℕ) : ℕ := if x < 64 ∧ y < 64 then th H x y else 0
/-- `x y` is a known edge -/
def kn (H x y : ℕ) : Prop := tf H x y ≠ 0 ∨ tf H y x ≠ 0
def ks (H x : ℕ) : Finset ℕ := (range 64).filter (kn H x)
def gn (H x : ℕ) : ℕ := (ks H x).card
def fd (D G x : ℕ) : ℕ := if dig G x = 0 then D else dig G x

structure Real (T : Atlas N) (τ : Equiv.Perm (Fin N)) (D : ℕ) (cost : Fin N → ℕ) (n : ℕ) (K H Z G s : ℕ) (φ : ℕ → Fin N) : Prop where
  part : Part T τ (Lb G) (tf H) φ
  top : ∀ x, Lb G x → x < 2 * n + 2
  kv : ∀ x < 64, ∀ y < 64, (cv K x y ↔ tf H x y ≠ 0) ∧ (cv2 K x y ↔ tf H x y ≠ 0)
  rooms : Rooms Z (fd D G) (gn H)
  dg : ∀ x < 64, dig G x ≠ 0 → Lb G x ∧ (T.nbr (φ x)).card = dig G x
  dga : ∀ x < 64, dig G (anti x) = dig G x
  num : ∀ d, 1 ≤ d → ∀ j < 32, G.testBit (384 + 32 * d + j) = true → (univ.filter fun v => (T.nbr v).card = d).card < 2 * j + ((range 64).filter fun x => dig G x = d).card
  pm : ∀ x < 64, G.testBit (320 + anti x) = G.testBit (320 + x)
  paid : 2 * s ≤ ∑ x ∈ (range 64).filter (fun x => Lb G x ∧ G.testBit (320 + x) = true), cost (φ x)

variable {D n K H Z G s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {a b c x y z d t1 t2 t3 : ℕ} {w v : Fin N} {C : Cls}

theorem tf_eq (hx : x < 64) (hy : y < 64) : tf H x y = th H x y := if_pos ⟨hx, hy⟩
theorem kn_comm : kn H x y ↔ kn H y x := or_comm
theorem mem_ks : y ∈ ks H x ↔ y < 64 ∧ kn H x y := by simp [ks]

/-! ## `H` and `K` with one more face -/

theorem th_tri (hx : x < 64) (ha : a < 64) (hb : b < 64) (hc : c < 64) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (h1 : th H a b = 0) (h2 : th H b c = 0) (h3 : th H c a = 0) :
    th (H ||| hat3 a b c) x y = tri (th H) a b c x y := by
  unfold hat3 tri
  rw [lor_eq, lor_eq, th_or, th_or, th_or, th_hp hx ha hc, th_hp hx hb ha, th_hp hx hc hb]
  by_cases k1 : x = a ∧ y = b
  · rw [if_pos k1, if_pos k1, if_neg (fun h => ab (k1.1.symm.trans h.1)), if_neg (fun h => ca (h.1.symm.trans k1.1)), k1.1, k1.2, h1]; simp
  by_cases k2 : x = b ∧ y = c
  · rw [if_neg k1, if_neg k1, if_pos k2, if_pos k2, if_neg (fun h => bc (k2.1.symm.trans h.1)), k2.1, k2.2, h2]; simp
  by_cases k3 : x = c ∧ y = a
  · rw [if_neg k1, if_neg k1, if_neg k2, if_neg k2, if_pos k3, if_pos k3, k3.1, k3.2, h3]; simp
  rw [if_neg k1, if_neg k1, if_neg k2, if_neg k2, if_neg k3, if_neg k3]; simp

theorem tri_congr {t t' : ℕ → ℕ → ℕ} (h : t x y = t' x y) : tri t a b c x y = tri t' a b c x y := by unfold tri; rw [h]

theorem pat3_bit (hx : x < 64) (hy : y < 64) (ha : a < 64) (hb : b < 64) (hc : c < 64) :
    ((pat3 a b c).testBit (64 * x + y) = true ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a)) ∧
      ((pat3 a b c).testBit (4096 + (64 * y + x)) = true ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a)) := by
  unfold pat3
  simp only [lor_eq, Nat.testBit_or, Bool.or_eq_true, (dp_bit hx hy ha hb).1, (dp_bit hx hy hb hc).1, (dp_bit hx hy hc ha).1, (dp_bit hx hy ha hb).2, (dp_bit hx hy hb hc).2, (dp_bit hx hy hc ha).2]
  exact ⟨trivial, trivial⟩

theorem card_two {F F' : Finset ℕ} {p q : ℕ} (pq : p ≠ q) (h : F' = insert p (insert q F)) : F'.card = F.card + ((if p ∈ F then 0 else 1) + if q ∈ F then 0 else 1) := by
  subst h
  by_cases h1 : q ∈ F <;> by_cases h2 : p ∈ F
  · simp [h1, h2]
  · rw [insert_eq_of_mem h1, card_insert_of_notMem h2, if_pos h1, if_neg h2]
  · rw [insert_comm, insert_eq_of_mem h2, card_insert_of_notMem h1, if_pos h2, if_neg h1]
  · rw [card_insert_of_notMem (by simp [h2, pq]), card_insert_of_notMem h1, if_neg h1, if_neg h2]

/-- the edges of a face and of its antipode -/
def ed (a b c x y : ℕ) : Prop := ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∨ ((x = b ∧ y = c) ∨ (x = c ∧ y = b)) ∨ ((x = c ∧ y = a) ∨ (x = a ∧ y = c)) ∨
  ((x = anti a ∧ y = anti b) ∨ (x = anti b ∧ y = anti a)) ∨ ((x = anti b ∧ y = anti c) ∨ (x = anti c ∧ y = anti b)) ∨ ((x = anti c ∧ y = anti a) ∨ (x = anti a ∧ y = anti c))

/-- the numbers of known neighbours after a new face -/
theorem count_add {k k' : ℕ → ℕ → Prop} (a6 : a < 64) (b6 : b < 64) (c6 : c < 64) (h : ∀ x y, k' x y ↔ k x y ∨ ed a b c x y) (sy : ∀ x y, k x y ↔ k y x) (an : ∀ x y, k (anti x) (anti y) ↔ k x y)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (ab' : a ≠ anti b) (bc' : b ≠ anti c) (ca' : c ≠ anti a) (e1 : t1 = if k a b then 0 else 1) (e2 : t2 = if k b c then 0 else 1)
    (e3 : t3 = if k c a then 0 else 1) (y : ℕ) :
    ((range 64).filter (k y)).card + (if pr a y then t1 + t3 else 0) + (if pr b y then t1 + t2 else 0) + (if pr c y then t2 + t3 else 0) = ((range 64).filter (k' y)).card := by
  have a6' := anti_lt a6
  have b6' := anti_lt b6
  have c6' := anti_lt c6
  have ne : ∀ {x y}, x ≠ y → anti x ≠ anti y := fun h k => h (anti_inj.mp k)
  have at_ : ∀ {y p q}, p ≠ q → p < 64 → q < 64 → (∀ z, k' y z ↔ k y z ∨ z = p ∨ z = q) →
      ((range 64).filter (k' y)).card = ((range 64).filter (k y)).card + ((if k y p then 0 else 1) + if k y q then 0 else 1) := fun {y p q} pq hp hq h => by
    have := card_two (F := (range 64).filter (k y)) (F' := (range 64).filter (k' y)) pq (by
      ext z; rw [mem_filter, mem_range, h, mem_insert, mem_insert, mem_filter, mem_range]
      constructor
      · rintro ⟨h1, h | h | h⟩
        exacts [Or.inr (Or.inr ⟨h1, h⟩), Or.inl h, Or.inr (Or.inl h)]
      · rintro (rfl | rfl | h)
        exacts [⟨hp, Or.inr (Or.inl rfl)⟩, ⟨hq, Or.inr (Or.inr rfl)⟩, ⟨h.1, Or.inl h.2⟩])
    simp only [mem_filter, mem_range, hp, hq, true_and] at this
    exact this
  have aa : ∀ x, anti x ≠ x := fun x => anti_ne
  have ab'' : anti a ≠ b := fun h => ab' (anti_eq_iff.mp h)
  have bc'' : anti b ≠ c := fun h => bc' (anti_eq_iff.mp h)
  have ca'' : anti c ≠ a := fun h => ca' (anti_eq_iff.mp h)
  have nab := ne ab
  have nbc := ne bc
  have nca := ne ca
  have pab : ¬ pr a b := by rintro (h | h); exacts [ab h.symm, ab'' h.symm]
  have pbc : ¬ pr b c := by rintro (h | h); exacts [bc h.symm, bc'' h.symm]
  have pca : ¬ pr c a := by rintro (h | h); exacts [ca h.symm, ca'' h.symm]
  have pba : ¬ pr b a := by rintro (h | h); exacts [ab h, ab' h]
  have pcb : ¬ pr c b := by rintro (h | h); exacts [bc h, bc' h]
  have pac : ¬ pr a c := by rintro (h | h); exacts [ca h, ca' h]
  have pn : ∀ {x y}, ¬ pr x y → ¬ pr x (anti y) := fun h k => h (k.elim (fun e => Or.inr (by rw [← e, anti_anti])) fun e => Or.inl (anti_inj.mp e))
  have p1 : ∀ x, pr x x := fun x => Or.inl rfl
  have p2 : ∀ x, pr x (anti x) := fun x => Or.inr rfl
  by_cases pa : pr a y
  · rcases pa with e | e <;> subst e
    · rw [if_pos (p1 _), if_neg pba, if_neg pca, at_ bc b6 c6 fun z => by rw [h]; simp [ed, ab, ab', ca.symm, ca''.symm, (aa _).symm], e1, e3, sy c]; omega
    · rw [if_pos (p2 _), if_neg (pn pba), if_neg (pn pca), at_ nbc b6' c6' fun z => by rw [h]; simp [ed, ab'', ca'.symm, nab, nca.symm, aa], e1, e3, an, an, sy c]; omega
  by_cases pb : pr b y
  · rcases pb with e | e <;> subst e
    · rw [if_neg pab, if_pos (p1 _), if_neg pcb, at_ ca.symm a6 c6 fun z => by rw [h]; simp [ed, ab.symm, ab''.symm, bc, bc', (aa _).symm], e1, e2, sy a]; omega
    · rw [if_neg (pn pab), if_pos (p2 _), if_neg (pn pcb), at_ nca.symm a6' c6' fun z => by rw [h]; simp [ed, ab'.symm, bc'', nab.symm, nbc, aa], e1, e2, an, an, sy a]; omega
  by_cases pc : pr c y
  · rcases pc with e | e <;> subst e
    · rw [if_neg pac, if_neg pbc, if_pos (p1 _), at_ ab.symm b6 a6 fun z => by rw [h]; simp [ed, bc.symm, bc''.symm, ca, ca', (aa _).symm], e2, e3, sy b]; omega
    · rw [if_neg (pn pac), if_neg (pn pbc), if_pos (p2 _), at_ nab.symm b6' a6' fun z => by rw [h]; simp [ed, bc'.symm, ca'', nbc.symm, nca, aa], e2, e3, an, an, sy b]; omega
  rw [if_neg pa, if_neg pb, if_neg pc, Nat.add_zero]
  refine congrArg card (Finset.ext fun z => ?_)
  unfold pr at pa pb pc
  simp only [not_or] at pa pb pc
  rw [mem_filter, mem_filter, h]
  simp [ed, pa, pb, pc]

namespace Real
variable (R : Real T τ D cost n K H Z G s φ)
include R

theorem kn_lab (h : kn H x y) : Lb G x ∧ Lb G y := by
  rcases h with h | h
  · exact ⟨(R.part.dom _ _ h).1, (R.part.dom _ _ h).2.1⟩
  · exact ⟨(R.part.dom _ _ h).2.1, (R.part.dom _ _ h).1⟩
theorem kn_edge (r : T.Regular) (h : kn H x y) : T.edge (φ x) (φ y) := by
  rcases h with h | h
  · exact (R.part.edge _ _ h).1
  · exact r.rev (R.part.edge _ _ h).1
theorem kn_anti : kn H (anti x) (anti y) ↔ kn H x y := by
  have one : ∀ x y, kn H x y → kn H (anti x) (anti y) := fun x y h => by
    have key : ∀ x y, tf H x y ≠ 0 → tf H (anti y) (anti x) ≠ 0 := fun x y h => by
      rw [R.part.sym _ _ h]; exact R.part.ne0 (R.part.anti _ (R.part.dom _ _ h).2.2).1
    rcases h with h | h
    · exact Or.inr (key _ _ h)
    · exact Or.inl (key _ _ h)
  refine ⟨fun h => ?_, one x y⟩
  have := one _ _ h; rwa [anti_anti, anti_anti] at this

/-- the known neighbours are neighbours -/
theorem img (r : T.Regular) : ((ks H x).image φ) ⊆ T.nbr (φ x) := fun v hv => by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
  exact mem_nbr.mpr (R.kn_edge r (mem_ks.mp hz).2)
theorem img_card : ((ks H x).image φ).card = gn H x :=
  card_image_of_injOn fun _ hy _ hz e => R.part.inj _ _ (R.kn_lab (mem_ks.mp hy).2).2 (R.kn_lab (mem_ks.mp hz).2).2 e
theorem gn_le (r : T.Regular) : gn H x ≤ (T.nbr (φ x)).card := by rw [← R.img_card]; exact card_le_card (R.img r)
theorem gn_lt (r : T.Regular) (e : T.edge (φ x) w) (new : ∀ z, kn H x z → φ z ≠ w) : gn H x < (T.nbr (φ x)).card := by
  rw [← R.img_card]
  refine card_lt_card ⟨R.img r, fun h => ?_⟩
  obtain ⟨z, hz, e⟩ := mem_image.mp (h (mem_nbr.mpr e)); exact new z (mem_ks.mp hz).2 e
theorem gn_lt2 (r : T.Regular) (e : T.edge (φ x) w) (f : T.edge (φ x) v) (ne : w ≠ v) (new : ∀ z, kn H x z → φ z ≠ w ∧ φ z ≠ v) : gn H x + 2 ≤ (T.nbr (φ x)).card := by
  rw [← R.img_card]
  have h1 : v ∉ (ks H x).image φ := fun h => by obtain ⟨z, hz, e⟩ := mem_image.mp h; exact (new z (mem_ks.mp hz).2).2 e
  have h2 : w ∉ insert v ((ks H x).image φ) := fun h => by
    rcases mem_insert.mp h with h | h
    · exact ne h
    · obtain ⟨z, hz, e⟩ := mem_image.mp h; exact (new z (mem_ks.mp hz).2).1 e
  have : insert w (insert v ((ks H x).image φ)) ⊆ T.nbr (φ x) := by
    intro u hu
    simp only [mem_insert] at hu
    rcases hu with rfl | rfl | hu
    exacts [mem_nbr.mpr e, mem_nbr.mpr f, R.img r hu]
  have := card_le_card this
  rw [card_insert_of_notMem h2, card_insert_of_notMem h1] at this; omega

/-- **One more face** -/
theorem add (E : Quo T τ) (D9 : D ≤ 9) (hD : ∀ v, (T.nbr v).card ≤ D) (ha : Lb G a) (hb : Lb G b) (hc : Lb G c) (h0 : tf H a b = 0) (e : T.edge (φ a) (φ b)) (tn : T.turn (φ a) (φ b) = φ c)
    (e1 : t1 = if kn H a b then 0 else 1) (e2 : t2 = if kn H b c then 0 else 1) (e3 : t3 = if kn H c a then 0 else 1) :
    Real T τ D cost n (K ||| (pat3 a b c ||| pat3 (anti b) (anti a) (anti c))) (H ||| (hat3 a b c ||| hat3 (anti b) (anti a) (anti c)))
      (dec (dec (dec Z a (t1 + t3)) b (t1 + t2)) c (t2 + t3)) G s φ := by
  obtain ⟨P, iff_, ⟨z1, z2, z3⟩, ⟨z4, z5, z6⟩, ⟨ab, bc, ca⟩, ab', bc', ca'⟩ := R.part.add E ha hb hc h0 e tn
  have a6 := ha.1
  have b6 := hb.1
  have c6 := hc.1
  have a6' := anti_lt a6
  have b6' := anti_lt b6
  have c6' := anti_lt c6
  have ne : ∀ {x y}, x ≠ y → anti x ≠ anti y := fun h k => h (anti_inj.mp k)
  have new : tf (H ||| (hat3 a b c ||| hat3 (anti b) (anti a) (anti c))) = tri2 (tf H) a b c := by
    funext x y
    by_cases hxy : x < 64 ∧ y < 64
    · obtain ⟨hx, hy⟩ := hxy
      rw [tf_eq hx hy, ← Nat.or_assoc]
      rw [tf_eq a6 b6] at z1; rw [tf_eq b6 c6] at z2; rw [tf_eq c6 a6] at z3
      have T1 : ∀ x y, x < 64 → y < 64 → th (H ||| hat3 a b c) x y = tri (tf H) a b c x y := fun x y hx hy => by
        rw [th_tri hx a6 b6 c6 ab bc ca z1 z2 z3]; exact tri_congr (tf_eq hx hy).symm
      rw [th_tri hx b6' a6' c6' (ne ab.symm) (ne ca.symm) (ne bc.symm) (by rw [T1 _ _ b6' a6', z4]) (by rw [T1 _ _ a6' c6', z5]) (by rw [T1 _ _ c6' b6', z6])]
      exact tri_congr (T1 x y hx hy)
    · have h1 : tf H x y = 0 := if_neg hxy
      rw [tf, if_neg hxy]
      by_contra h
      rcases (iff_ x y).mp (Ne.symm h) with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h h1
      all_goals exact hxy ⟨by assumption, by assumption⟩
  have kn' : ∀ x y, kn (H ||| (hat3 a b c ||| hat3 (anti b) (anti a) (anti c))) x y ↔ kn H x y ∨ ed a b c x y := fun x y => by
    unfold kn ed; rw [new, iff_, iff_]
    constructor
    · rintro ((h | h | h | h | h | h | h) | (h | h | h | h | h | h | h)) <;> simp [h]
    · rintro ((h | h) | (h | h) | (h | h) | (h | h) | (h | h) | (h | h) | (h | h)) <;> simp [h]
  refine ⟨new ▸ P, R.top, fun x hx y hy => ?_, ?_, R.dg, R.dga, R.num, R.pm, R.paid⟩
  · rw [new, iff_]
    have k := R.kv x hx y hy
    have p := pat3_bit hx hy a6 b6 c6
    have q := pat3_bit hx hy b6' a6' c6'
    unfold cv cv2 at k ⊢
    simp only [Nat.testBit_or, Bool.or_eq_true]
    rw [k.1, k.2, p.1, p.2, q.1, q.2]
    simp only [or_assoc, and_self]
  -- the rooms
  have t1' : t1 ≤ 1 := by rw [e1]; split_ifs <;> omega
  have t2' : t2 ≤ 1 := by rw [e2]; split_ifs <;> omega
  have t3' : t3 ≤ 1 := by rw [e3]; split_ifs <;> omega
  have f9 : ∀ y < 64, fd D G y ≤ 9 := fun y hy => by
    unfold fd; split_ifs with h
    · exact D9
    · rw [← (R.dg y hy h).2]
      exact (hD _).trans D9
  have step : ∀ {Z g x t}, Rooms Z (fd D G) g → x < 64 → t ≤ 9 → Rooms (dec Z x t) (fd D G) fun y => g y + if pr x y then t else 0 := fun h hx ht =>
    h.dec hx ht (fun y hy => ⟨f9 y hy, f9 y hy⟩) fun y _ => by omega
  have Q := step (step (step R.rooms a6 (t := t1 + t3) (by omega)) b6 (t := t1 + t2) (by omega)) c6 (t := t2 + t3) (by omega)
  intro j hj y hy
  rw [Q j hj y hy]
  suffices h : gn H y + (if pr a y then t1 + t3 else 0) + (if pr b y then t1 + t2 else 0) + (if pr c y then t2 + t3 else 0) = gn (H ||| (hat3 a b c ||| hat3 (anti b) (anti a) (anti c))) y by
    simp only [h]
  exact count_add a6 b6 c6 kn' (fun _ _ => kn_comm) (fun _ _ => R.kn_anti) ab bc ca ab' bc' ca' e1 e2 e3 y

end Real
end Lines.Gen
