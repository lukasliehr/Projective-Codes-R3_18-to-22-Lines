import Tammes.CertBoxK
import Tammes.CertSound
import Tammes.MainGrid

/-! # Certificates with bounds for the edges: soundness of one certificate

`oneB_sound`: an accepted certificate excludes the box `Z` for the triangulation. The masks leave out only nodes for which no neighbour reaches the interval of a side
(`KF`), and the theorem `Grid.box` needs exactly the other nodes. -/

noncomputable section
namespace Tammes.CertK
open FaceK (force and2 nd)
open scoped RealInnerProductSpace

/-! ### Lanes -/
theorem lor_split (a b c d : ℕ) (ha : a < 4294967296) (hc : c < 4294967296) :
    Nat.lor (a + 4294967296 * b) (c + 4294967296 * d) = Nat.lor a c + 4294967296 * Nat.lor b d := by
  have e : (4294967296 : ℕ) = 2 ^ 32 := by norm_num
  show (a + 4294967296 * b) ||| (c + 4294967296 * d) = (a ||| c) + 4294967296 * (b ||| d)
  have h1 : ((a + 4294967296 * b) ||| (c + 4294967296 * d)) % 2 ^ 32 = a ||| c := by
    rw [Nat.or_mod_two_pow, ← e, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]
  have h2 : ((a + 4294967296 * b) ||| (c + 4294967296 * d)) / 2 ^ 32 = b ||| d := by
    rw [Nat.or_div_two_pow, ← e, Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hc, zero_add, zero_add]
  have := Nat.mod_add_div ((a + 4294967296 * b) ||| (c + 4294967296 * d)) (2 ^ 32)
  rw [h1, h2, ← e] at this
  exact this.symm

theorem lor_lt {a b : ℕ} (ha : a < 4294967296) (hb : b < 4294967296) : Nat.lor a b < 4294967296 := by
  have e : (4294967296 : ℕ) = 2 ^ 32 := by norm_num
  rw [e] at ha hb ⊢; exact Nat.or_lt_two_pow ha hb
theorem lor_high {a b : ℕ} (h : 2147483648 ≤ Nat.lor a b) : 2147483648 ≤ a ∨ 2147483648 ≤ b := by
  by_contra k
  have e : (2147483648 : ℕ) = 2 ^ 31 := by norm_num
  have ha : a < 2 ^ 31 := by omega
  have hb : b < 2 ^ 31 := by omega
  have : a ||| b < 2 ^ 31 := Nat.or_lt_two_pow ha hb
  rw [e] at h; exact absurd h (not_le.mpr this)

section
variable {ι : Type}
theorem ofL_lor {l : List ι} {f g : ι → ℕ} (hf : ∀ x ∈ l, f x < 4294967296) (hg : ∀ x ∈ l, g x < 4294967296) :
    Nat.lor (ofL (l.map f)) (ofL (l.map g)) = ofL (l.map fun x => Nat.lor (f x) (g x)) := by
  induction l with
  | nil => exact (by decide : Nat.lor 0 0 = 0)
  | cons a l ih =>
    simp only [List.map_cons, ofL_cons]
    rw [lor_split _ _ _ _ (hf a (List.mem_cons_self ..)) (hg a (List.mem_cons_self ..)), ih (fun x h => hf x (List.mem_cons_of_mem _ h)) (fun x h => hg x (List.mem_cons_of_mem _ h))]

/-- the lanes of a mask -/
structure Msk (l : List ι) (A : ℕ) (a : ι → ℕ) : Prop where
  eq : A = ofL (l.map a)
  lt : ∀ x ∈ l, a x < 4294967296

theorem msk_zero (l : List ι) : Msk l 0 fun _ => 0 where
  eq := by induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, ofL_cons, ← ih]
  lt _ _ := by norm_num

theorem orLe_ok {l : List ι} {A P b : ℕ} {a p : ι → ℕ} (h : Msk l A a) (hP : P = ofL (l.map p)) (hb : b ≤ 2147483647) (hp : ∀ x ∈ l, p x ≤ 2147483648) :
    ∃ a', Msk l (orLe (ofL (l.map fun _ => 1)) P b A) a' ∧ ∀ x ∈ l, 2147483648 ≤ a' x → 2147483648 ≤ a x ∨ p x ≤ b := by
  have e : (2147483648 + b) * ofL (l.map fun _ => 1) - P = ofL (l.map fun x => 2147483648 + b - p x) := by
    have : ofL (l.map p) + ofL (l.map fun x => 2147483648 + b - p x) = ofL (l.map fun _ => (2147483648 + b) * 1) := by
      rw [ofL_add]; congr 1; exact List.map_congr_left fun x hx => by have := hp x hx; omega
    rw [ofL_mul, hP]; omega
  have g : ∀ x ∈ l, 2147483648 + b - p x < 4294967296 := fun x _ => by omega
  refine ⟨fun x => Nat.lor (a x) (2147483648 + b - p x), ⟨?_, fun x hx => lor_lt (h.lt x hx) (g x hx)⟩, fun x hx k => ?_⟩
  · show Nat.lor A ((2147483648 + b) * ofL (l.map fun _ => 1) - P) = _
    rw [e, h.eq, ofL_lor h.lt g]
  · rcases lor_high k with k | k
    · exact Or.inl k
    · have := hp x hx; exact Or.inr (by omega)

theorem land_high {l : List ι} {a : ι → ℕ} (ha : ∀ x ∈ l, a x < 4294967296)
    (h : Nat.land (ofL (l.map a)) (ofL (l.map fun _ => 2147483648 * 1)) = ofL (l.map fun _ => 2147483648 * 1)) : ∀ x ∈ l, 2147483648 ≤ a x := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons c l ih =>
    simp only [List.map_cons, ofL_cons] at h
    rw [land_split _ _ _ _ (ha c (List.mem_cons_self ..)) (by norm_num)] at h
    have b1 : Nat.land (a c) (2147483648 * 1) ≤ 2147483648 * 1 := Nat.and_le_right
    have b2 : Nat.land (a c) (2147483648 * 1) ≤ a c := Nat.and_le_left
    have b3 : Nat.land (ofL (l.map a)) (ofL (l.map fun _ => 2147483648 * 1)) ≤ ofL (l.map fun _ => 2147483648 * 1) := Nat.and_le_right
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih (fun y hy => ha y (List.mem_cons_of_mem _ hy)) (by omega) x hx

theorem leB_ok {l : List ι} {A S M : ℕ} {a f : ι → ℕ} (h : Msk l A a) (hS : S = ofL (l.map f)) (hM : M ≤ 2147483647) (hf : ∀ x ∈ l, f x ≤ 2147483648)
    (k : leB (ofL (l.map fun _ => 1)) S M A = true) : ∀ x ∈ l, f x ≤ M ∨ 2147483648 ≤ a x := by
  obtain ⟨a', h1, h2⟩ := orLe_ok h hS hM hf
  have k : Nat.land (orLe (ofL (l.map fun _ => 1)) S M A) (2147483648 * ofL (l.map fun _ => 1)) = 2147483648 * ofL (l.map fun _ => 1) := Nat.eq_of_beq_eq_true k
  rw [h1.eq, ofL_mul] at k
  intro x hx
  exact (h2 x hx (land_high h1.lt k x hx)).symm

theorem orIf_eq (c : Bool) (one P b A : ℕ) : orIf c one P b A = if c = true then A else orLe one P b A := by cases c <;> rfl

theorem sMask_ok {l : List ι} {A f : ℕ} {D : Dk} {a u v : ι → ℕ} (h : Msk l A a) (hU : D.U = ofL (l.map u)) (hL : D.L = ofL (l.map v))
    (u1 : ∀ x ∈ l, u x ≤ 524287) (v1 : ∀ x ∈ l, v x ≤ 524287) :
    ∃ a', Msk l (sMask (ofL (l.map fun _ => 1)) D f A) a' ∧ ∀ x ∈ l, 2147483648 ≤ a' x → 2147483648 ≤ a x ∨
      (f % 4096 ≠ 0 ∧ u x ≤ 262143 + 64 * (f % 4096)) ∨ (f / 4096 ≠ 3072 ∧ v x ≤ 262143 - 64 * (f / 4096)) := by
  have e : sMask (ofL (l.map fun _ => 1)) D f A = orIf (Nat.beq (f / 4096) 3072) (ofL (l.map fun _ => 1)) D.L (262143 - 64 * (f / 4096))
    (orIf (Nat.beq (f % 4096) 0) (ofL (l.map fun _ => 1)) D.U (262143 + 64 * (f % 4096)) A) := rfl
  rw [e, orIf_eq, orIf_eq]
  have m := Nat.mod_lt f (y := 4096) (by norm_num)
  obtain ⟨b, hb, kb⟩ : ∃ b, Msk l (if Nat.beq (f % 4096) 0 = true then A else orLe (ofL (l.map fun _ => 1)) D.U (262143 + 64 * (f % 4096)) A) b ∧
      ∀ x ∈ l, 2147483648 ≤ b x → 2147483648 ≤ a x ∨ (f % 4096 ≠ 0 ∧ u x ≤ 262143 + 64 * (f % 4096)) := by
    by_cases c : Nat.beq (f % 4096) 0 = true
    · rw [if_pos c]; exact ⟨a, h, fun x _ k => Or.inl k⟩
    · rw [if_neg c]
      obtain ⟨b, h1, h2⟩ := orLe_ok h hU (b := 262143 + 64 * (f % 4096)) (by omega) fun x hx => (u1 x hx).trans (by norm_num)
      exact ⟨b, h1, fun x hx k => (h2 x hx k).imp id fun k => ⟨fun z => c (by rw [z]; rfl), k⟩⟩
  by_cases c : Nat.beq (f / 4096) 3072 = true
  · rw [if_pos c]; exact ⟨b, hb, fun x hx k => (kb x hx k).imp id Or.inl⟩
  · rw [if_neg c]
    obtain ⟨b', h1, h2⟩ := orLe_ok hb hL (b := 262143 - 64 * (f / 4096)) (by omega) fun x hx => (v1 x hx).trans (by norm_num)
    refine ⟨b', h1, fun x hx k => ?_⟩
    rcases h2 x hx k with k | k
    · exact (kb x hx k).imp id Or.inl
    · exact Or.inr (Or.inr ⟨fun z => c (by rw [z]; rfl), k⟩)
end

/-! ### The extreme values of the neighbours -/
theorem leI_iff {a b : ℤ} : FaceK.leI a b = true ↔ a ≤ b := by
  have : FaceK.leI a b = match b - a with | Int.ofNat _ => true | Int.negSucc _ => false := by
    show Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false) (b - a) = _
    cases b - a <;> rfl
  rw [this]
  constructor
  · intro h; cases k : b - a with
    | ofNat n => have := Int.natCast_nonneg n; rw [Int.ofNat_eq_natCast] at k; omega
    | negSucc n => rw [k] at h; exact absurd h (by simp)
  · intro h; cases k : b - a with
    | ofNat n => rfl
    | negSucc n => have := Int.negSucc_lt_zero n; omega

theorem forceI_eq {α : Type} (e : ℤ) (f : ℤ → α) : FaceK.forceI e f = f e := by cases e <;> rfl

theorem dilCk_ok {n r j : ℕ} {U L : ℤ} (h : dilCk n r U L j = true) (hj : j < n) : nd r j 7 ≤ U ∧ L ≤ nd r j 8 := by
  have b : Nat.blt j n = true := by simpa using hj
  unfold dilCk at h; rw [b] at h
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  exact ⟨leI_iff.mp h1, leI_iff.mp h2⟩

theorem dilNode_ok {n p r q d i : ℕ} (h : dilNode n p r q d i = true) {j x : ℕ} (hj : j < n) (h1 : j ≤ i + 1) (h2 : i ≤ j + 1) (hx : x = p ∨ x = r ∨ x = q) :
    nd x j 7 ≤ nd d i 7 ∧ nd d i 8 ≤ nd x j 8 := by
  unfold dilNode at h
  rw [forceI_eq, forceI_eq] at h
  obtain ⟨a1, h⟩ := and2_iff.mp h
  obtain ⟨a2, a3⟩ := and2_iff.mp h
  have key : ∀ j', and2 (dilCk n p (nd d i 7) (nd d i 8) j') (and2 (dilCk n r (nd d i 7) (nd d i 8) j') (dilCk n q (nd d i 7) (nd d i 8) j')) = true → j = j' →
      nd x j 7 ≤ nd d i 7 ∧ nd d i 8 ≤ nd x j 8 := by
    rintro j' h rfl
    obtain ⟨b1, h⟩ := and2_iff.mp h
    obtain ⟨b2, b3⟩ := and2_iff.mp h
    rcases hx with rfl | rfl | rfl
    · exact dilCk_ok b1 hj
    · exact dilCk_ok b2 hj
    · exact dilCk_ok b3 hj
  have : j = i - 1 ∨ j = i ∨ j = i + 1 := by omega
  rcases this with e | e | e
  · exact key _ a1 e
  · exact key _ a2 e
  · exact key _ a3 e

/-- the rows `d` contain the extreme values of the neighbours -/
def Dil (n : ℕ) (l d : List ℕ) : Prop := d.length = l.length ∧ ∀ k < l.length, ∀ i < n, ∀ k' i', k' ≤ k + 1 → k ≤ k' + 1 → i' ≤ i + 1 → i ≤ i' + 1 → k' < l.length → i' < n →
  nd (l.getD k' 0) i' 7 ≤ nd (d.getD k 0) i 7 ∧ nd (d.getD k 0) i 8 ≤ nd (l.getD k' 0) i' 8

theorem dilOK_aux {n : ℕ} : ∀ {l d : List ℕ} {p : ℕ}, dilOK n p l d = true → d.length = l.length ∧ ∀ k < l.length, ∀ i < n, ∀ i' < n, i' ≤ i + 1 → i ≤ i' + 1 → ∀ x,
    (x = (p :: l).getD k 0 ∨ x = l.getD k 0 ∨ k + 1 < l.length ∧ x = l.getD (k + 1) 0) → nd x i' 7 ≤ nd (d.getD k 0) i 7 ∧ nd (d.getD k 0) i 8 ≤ nd x i' 8
  | [], [], p, _ => ⟨rfl, fun k hk => by simp at hk⟩
  | [], _ :: _, p, h => by simp [dilOK] at h
  | _ :: _, [], p, h => by simp [dilOK] at h
  | r :: l, d :: D, p, h => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    obtain ⟨g1, g2⟩ := dilOK_aux h2
    refine ⟨by simp [g1], fun k hk i hi i' hi' a b x hx => ?_⟩
    cases k with
    | zero =>
      refine dilNode_ok (all_iff.mp h1 i hi) hi' a b ?_
      rcases hx with hx | hx | ⟨c, hx⟩
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · right; right
        cases l with
        | nil => simp at c
        | cons q l => exact hx
    | succ k => exact g2 k (by simpa using hk) i hi i' hi' a b x (by simpa using hx)

theorem dilOK_sound {n r : ℕ} {l d : List ℕ} (h : dilOK n r (r :: l) d = true) : Dil n (r :: l) d := by
  obtain ⟨h1, h2⟩ := dilOK_aux h
  refine ⟨h1, fun k hk i hi k' i' a b c d' hk' hi' => h2 k hk i hi i' hi' c d' _ ?_⟩
  rcases Nat.lt_or_ge k k' with e | e
  · obtain rfl : k' = k + 1 := by omega
    exact Or.inr (Or.inr ⟨hk', rfl⟩)
  · rcases Nat.eq_or_lt_of_le e with rfl | e
    · exact Or.inr (Or.inl rfl)
    · obtain rfl : k = k' + 1 := by omega
      exact Or.inl (by simp)

structure DkOk (n : ℕ) (d : List ℕ) (s : ℕ × ℕ → ℕ) (P : Dk) : Prop where
  U : P.U = ofL ((lan n d).map fun x => up 2 x.1 (s x.2))
  L : P.L = ofL ((lan n d).map fun x => lw 3 x.1 (s x.2))
structure DbOk (n : ℕ) (d : List ℕ) (D : Db) : Prop where
  a : DkOk n d (fun p => p.1) D.a
  b : DkOk n d (fun p => p.2) D.b
  c : DkOk n d (fun p => n - 1 - p.1 - p.2) D.c

theorem dkOf_ok {n : ℕ} (hn : (idx n).length = lanes n) {l : List ℕ} (h : Small n l) (s : ℕ × ℕ → ℕ) (lv : (ℕ → ℕ) → ℕ)
    (hl : ∀ g : ℕ → ℕ, (∀ i < n, g i < 4294967296) → lv g = ofL ((idx n).map fun p => g (s p))) : DkOk n l s (dkOf lv (4294967296 ^ lanes n) l) :=
  ⟨levs_eq hn (v := fun r p => up 2 r (s p)) l fun r hr => hl _ fun i hi => lt_of_le_of_lt (up_eq h hr hi (by norm_num)).2 (by norm_num),
   levs_eq hn (v := fun r p => lw 3 r (s p)) l fun r hr => hl _ fun i hi => lt_of_le_of_lt (lw_eq h hr hi (by norm_num)).2 (by norm_num)⟩

theorem eqD_sound {a b : Dk} (h : eqD a b = true) : a = b := by
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  cases a; cases b
  simp only [Dk.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩

theorem dbOK_sound {n : ℕ} (hn : (idx n).length = lanes n) {d : List ℕ} {D : Db} (h : Small n d) (t : dbOK n d D = true) : DbOk n d D := by
  obtain ⟨h1, t⟩ := and2_iff.mp t
  obtain ⟨h2, h3⟩ := and2_iff.mp t
  refine ⟨?_, ?_, ?_⟩
  · rw [← eqD_sound h1]; exact dkOf_ok hn h _ _ fun g _ => lev0_eq n g
  · rw [← eqD_sound h2]; exact dkOf_ok hn h _ _ fun g hg => lev1_eq n g hg
  · rw [← eqD_sound h3]; exact dkOf_ok hn h _ _ fun g hg => lev2_eq n g hg

/-- everything about the tables that the box certificates use -/
structure Tabs (c0 : ℝ) (m : ℕ) (l d : List ℕ) (T : Tb) (D : Db) : Prop where
  cov : Grid.Cov c0 m l
  m0 : 0 < m
  sl : Small (m + 1) l
  sd : Small (m + 1) d
  t : TbOk (m + 1) l T
  db : DbOk (m + 1) d D
  dil : Dil (m + 1) l d

/-! ### Lanes with the number of the level -/
def lanK (n K : ℕ) : List (ℕ × ℕ × ℕ) := (List.range K).flatMap fun k => (idx n).map fun p => (k, p)
theorem lan_eq (n : ℕ) (l : List ℕ) : lan n l = (lanK n l.length).map fun x => (l.getD x.1 0, x.2) := by
  have e : l = (List.range l.length).map fun k => l.getD k 0 := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [List.getElem?_eq_getElem h1]
  conv_lhs => rw [e]
  unfold lan lanK
  rw [List.flatMap_map, List.map_flatMap]
  simp only [List.map_map]; rfl

/-- a node counts for a side with the interval `f` -/
def KF (l : List ℕ) (n k i f : ℕ) : Prop :=
  (f % 4096 ≠ 0 → ∃ k' i', k' ≤ k + 1 ∧ k ≤ k' + 1 ∧ i' ≤ i + 1 ∧ i ≤ i' + 1 ∧ k' < l.length ∧ i' < n ∧ ((64 * (f % 4096) : ℕ) : ℤ) ≤ nd (l.getD k' 0) i' 7) ∧
  (f / 4096 ≠ 3072 → ∃ k' i', k' ≤ k + 1 ∧ k ≤ k' + 1 ∧ i' ≤ i + 1 ∧ i ≤ i' + 1 ∧ k' < l.length ∧ i' < n ∧ nd (l.getD k' 0) i' 8 ≤ ((64 * (f / 4096) : ℕ) : ℤ))

variable {c0 : ℝ} {m : ℕ} {l d : List ℕ} {T : Tb} {D : Db}

/-- **One face in a box.** -/
theorem face_box (H : Tabs c0 m l d T D) {W0 W1 W2 e0 e1 e2 o0 o1 o2 M f0 f1 f2 : ℕ} (h0 : f0 < 16777216) (h1 : f1 < 16777216) (h2 : f2 < 16777216)
    (hA : cab W0 e0 + (cab W1 e1 + cab W2 e2) ≤ 4095) (hM : M ≤ 2147483647)
    (hl : leB T.one ((W0 * T.a.AL + fn e0 * T.a.NU + (fq e0 * T.a.QU + fb e0 * if e0 >>> 30 = o0 then T.a.XU else T.a.XL))
      + ((W1 * T.b.AL + fn e1 * T.b.NU + (fq e1 * T.b.QU + fb e1 * if e1 >>> 30 = o1 then T.b.XU else T.b.XL))
      + (W2 * T.c.AL + fn e2 * T.c.NU + (fq e2 * T.c.QU + fb e2 * if e2 >>> 30 = o2 then T.c.XU else T.c.XL)))) M
      (sMask T.one D.a f0 (sMask T.one D.b f1 (sMask T.one D.c f2 0))) = true)
    {k i0 i1 i2 : ℕ} (hk : k < l.length) (hi : i0 + i1 + i2 = m) (K0 : KF l (m + 1) k i0 f0) (K1 : KF l (m + 1) k i1 f1) (K2 : KF l (m + 1) k i2 f2) :
    ndv (l.getD k 0) i0 (cof W0 e0 o0) + ndv (l.getD k 0) i1 (cof W1 e1 o1) + ndv (l.getD k 0) i2 (cof W2 e2 o2)
      ≤ (M : ℤ) - 262144 * (cab W0 e0 + (cab W1 e1 + cab W2 e2) : ℕ) := by
  have dl := H.dil.1
  have mg : ∀ {L : List ℕ} {k}, k < L.length → L.getD k 0 ∈ L := fun {L k} hk => by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  rw [sv_pack H.t.a, sv_pack H.t.b, sv_pack H.t.c, H.t.one, ofL_add, ofL_add, lan_eq, List.map_map, List.map_map] at hl
  have ua := H.db.a.U; have la := H.db.a.L; have ub := H.db.b.U; have lb := H.db.b.L; have uc := H.db.c.U; have lc := H.db.c.L
  rw [lan_eq, List.map_map, dl] at ua la ub lb uc lc
  have mem : ∀ x ∈ lanK (m + 1) l.length, x.1 < l.length ∧ x.2.1 + x.2.2 < m + 1 := by
    intro x hx
    obtain ⟨k, hk, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    simp only [idx, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1] at hp
    obtain ⟨i, hi', j, hj, rfl⟩ := hp
    exact ⟨List.mem_range.mp hk, by simp only; omega⟩
  have sU : ∀ {k i}, k < l.length → i < m + 1 → ((up 2 (d.getD k 0) i : ℕ) : ℤ) = 262144 + nd (d.getD k 0) i 7 ∧ up 2 (d.getD k 0) i ≤ 524287 := fun {k i} a b => by
    have := up_eq H.sd (mg (L := d) (k := k) (by omega)) b (c := 2) (by norm_num); norm_num at this ⊢; exact this
  have sL : ∀ {k i}, k < l.length → i < m + 1 → ((lw 3 (d.getD k 0) i : ℕ) : ℤ) = 262144 - nd (d.getD k 0) i 8 ∧ lw 3 (d.getD k 0) i ≤ 524287 := fun {k i} a b => by
    have := lw_eq H.sd (mg (L := d) (k := k) (by omega)) b (c := 3) (by norm_num); norm_num at this ⊢; exact this
  have m3 : ∀ x ∈ lanK (m + 1) l.length, x.2.1 < m + 1 ∧ x.2.2 < m + 1 ∧ m + 1 - 1 - x.2.1 - x.2.2 < m + 1 := fun x hx => by have := (mem x hx).2; omega
  obtain ⟨a2, A2, B2⟩ := sMask_ok (f := f2) (msk_zero (lanK (m + 1) l.length)) uc lc (fun x hx => (sU (mem x hx).1 (m3 x hx).2.2).2)
    (fun x hx => (sL (mem x hx).1 (m3 x hx).2.2).2)
  obtain ⟨a1, A1, B1⟩ := sMask_ok (f := f1) A2 ub lb (fun x hx => (sU (mem x hx).1 (m3 x hx).2.1).2)
    (fun x hx => (sL (mem x hx).1 (m3 x hx).2.1).2)
  obtain ⟨a0, A0, B0⟩ := sMask_ok (f := f0) A1 ua la (fun x hx => (sU (mem x hx).1 (m3 x hx).1).2)
    (fun x hx => (sL (mem x hx).1 (m3 x hx).1).2)
  have key := leB_ok A0 rfl hM (fun x hx => ?_) hl (k, i0, i1)
    (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_map.mpr ⟨(i0, i1), mem_idx (by omega), rfl⟩⟩)
  · have no : ∀ {i f : ℕ}, i < m + 1 → f < 16777216 → KF l (m + 1) k i f →
        ¬((f % 4096 ≠ 0 ∧ up 2 (d.getD k 0) i ≤ 262143 + 64 * (f % 4096)) ∨ (f / 4096 ≠ 3072 ∧ lw 3 (d.getD k 0) i ≤ 262143 - 64 * (f / 4096))) := by
      rintro i f hi hf ⟨K1, K2⟩ (⟨c, e⟩ | ⟨c, e⟩)
      · obtain ⟨k', i', b1, b2, b3, b4, b5, b6, b7⟩ := K1 c
        have := (H.dil.2 k hk i hi k' i' b1 b2 b3 b4 b5 b6).1
        have := (sU hk hi).1
        omega
      · obtain ⟨k', i', b1, b2, b3, b4, b5, b6, b7⟩ := K2 c
        have := (H.dil.2 k hk i hi k' i' b1 b2 b3 b4 b5 b6).2
        have := (sL hk hi).1
        omega
    have r := mg hk
    have e : m + 1 - 1 - i0 - i1 = i2 := by omega
    rcases key with key | key
    · obtain ⟨a1, _⟩ := sv_ndv H.sl W0 e0 o0 r (i := i0) (by omega)
      obtain ⟨b1, _⟩ := sv_ndv H.sl W1 e1 o1 r (i := i1) (by omega)
      obtain ⟨c1, _⟩ := sv_ndv H.sl W2 e2 o2 r (i := i2) (by omega)
      simp only [Function.comp, e] at key
      push_cast at a1 b1 c1 ⊢
      omega
    · exfalso
      have hx : (k, i0, i1) ∈ lanK (m + 1) l.length := List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_map.mpr ⟨(i0, i1), mem_idx (by omega), rfl⟩⟩
      rcases B0 _ hx key with c | c
      · rcases B1 _ hx c with c | c
        · rcases B2 _ hx c with c | c
          · exact absurd c (by norm_num)
          · simp only [Function.comp, e] at c; exact no (by omega) h2 K2 c
        · exact no (by omega) h1 K1 c
      · exact no (by omega) h0 K0 c
  · obtain ⟨g1, g2⟩ := mem x hx
    have r := mg g1
    have a := (sv_ndv H.sl W0 e0 o0 r (i := x.2.1) (by omega)).2
    have b := (sv_ndv H.sl W1 e1 o1 r (i := x.2.2) (by omega)).2
    have c := (sv_ndv H.sl W2 e2 o2 r (i := m + 1 - 1 - x.2.1 - x.2.2) (by omega)).2
    simp only [Function.comp]
    omega

/-- the bounds of the field `f` for the coordinate `x` of an edge -/
def InF (f : ℕ) (x : ℝ) : Prop := ((f % 4096 : ℕ) : ℝ) ≤ 1024 * x ∧ (f / 4096 = 3072 ∨ 1024 * x ≤ ((f / 4096 : ℕ) : ℝ))

/-- `TileBound` for tiles with bounds for the sides -/
def BoxBound (c0 : ℝ) (b0 b1 b2 : ℕ) (f0 f1 f2 : ℤ × ℤ × ℤ × ℤ) (M : ℤ) : Prop := ∀ R g0 g1 g2 : ℝ, Tile c0 c0 R g0 g1 g2 →
  InF b0 (xs c0 R g0) → InF b1 (xs c0 R g1) → InF b2 (xs c0 R g2) →
  side c0 f0.1 f0.2.1 f0.2.2.1 f0.2.2.2 R g0 + side c0 f1.1 f1.2.1 f1.2.2.1 f1.2.2.2 R g1 + side c0 f2.1 f2.2.1 f2.2.2.1 f2.2.2.2 R g2 ≤ M / 2 ^ 16

/-- the bounds of a field as integers -/
def loZ (f : ℕ) (x : ℝ) : ℤ := if f % 4096 = 0 then ⌊2 ^ 16 * x⌋ else (64 * (f % 4096) : ℕ)
def hiZ (f : ℕ) (x : ℝ) : ℤ := if f / 4096 = 3072 then ⌈2 ^ 16 * x⌉ else (64 * (f / 4096) : ℕ)
theorem InF.bd {f : ℕ} {x : ℝ} (h : InF f x) : (loZ f x : ℝ) ≤ 2 ^ 16 * x ∧ 2 ^ 16 * x ≤ hiZ f x := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · unfold loZ; split_ifs
    · exact Int.floor_le _
    · have e : (((64 * (f % 4096) : ℕ) : ℤ) : ℝ) = 64 * ((f % 4096 : ℕ) : ℝ) := by rw [Int.cast_natCast, Nat.cast_mul]; norm_num
      rw [e]; linarith
  · unfold hiZ; split_ifs with c
    · exact Int.le_ceil _
    · rcases h2 with h2 | h2
      · exact absurd h2 c
      · have e : (((64 * (f / 4096) : ℕ) : ℤ) : ℝ) = 64 * ((f / 4096 : ℕ) : ℝ) := by rw [Int.cast_natCast, Nat.cast_mul]; norm_num
        rw [e]; linarith

theorem keep_KF {k i f : ℕ} {x : ℝ} (h : Grid.Keep l m k i (loZ f x) (hiZ f x)) : KF l (m + 1) k i f := by
  obtain ⟨⟨k1, i1, a1, a2, a3, a4, a5, a6, a7⟩, k2, i2, b1, b2, b3, b4, b5, b6, b7⟩ := h
  refine ⟨fun c => ⟨k1, i1, a1, a2, a3, a4, a5, by omega, ?_⟩, fun c => ⟨k2, i2, b1, b2, b3, b4, b5, by omega, ?_⟩⟩
  · unfold loZ at a7; rwa [if_neg c] at a7
  · unfold hiZ at b7; rwa [if_neg c] at b7

theorem box_of_nodes (H : Tabs c0 m l d T D) {b0 b1 b2 : ℕ} {f0 f1 f2 : ℤ × ℤ × ℤ × ℤ} {M : ℤ} (n0 : 0 ≤ f0.2.1) (n1 : 0 ≤ f1.2.1) (n2 : 0 ≤ f2.2.1)
    (q0 : 0 ≤ f0.2.2.1) (q1 : 0 ≤ f1.2.2.1) (q2 : 0 ≤ f2.2.2.1)
    (h : ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m → KF l (m + 1) k i0 b0 → KF l (m + 1) k i1 b1 → KF l (m + 1) k i2 b2 →
      ndv (l.getD k 0) i0 f0 + ndv (l.getD k 0) i1 f1 + ndv (l.getD k 0) i2 f2 ≤ M) : BoxBound c0 b0 b1 b2 f0 f1 f2 M :=
  fun _ _ _ _ t x0 x1 x2 => Grid.box H.cov H.m0 n0 n1 n2 q0 q1 q2
    (fun k hk i0 i1 i2 hi K0 K1 K2 => h k hk i0 i1 i2 hi (keep_KF K0) (keep_KF K1) (keep_KF K2)) t x0.bd x1.bd x2.bd

theorem fld_lt (X j : ℕ) : fld X j < 16777216 := Nat.mod_lt _ (by norm_num)

theorem facesB_sound (H : Tabs c0 m l d T D) (N C E Z : ℕ) (f : ℕ → ℕ → Bool) :
    ∀ k F B m1 a : ℕ, facesB T D N C E Z f k F B m1 a = true → ∃ L : List ((ℕ × ℕ × ℕ) × ℤ), L.map Prod.fst = dec k F ∧
      (∀ p ∈ L, (p.1.1 < N ∧ p.1.2.1 < N ∧ p.1.2.2 < N) ∧ BoxBound c0 (fld Z (ix p.1.1 p.1.2.1)) (fld Z (ix p.1.2.1 p.1.2.2)) (fld Z (ix p.1.2.2 p.1.1))
        (cf C E p.1.1 p.1.2.1) (cf C E p.1.2.1 p.1.2.2) (cf C E p.1.2.2 p.1.1) p.2) ∧
      ∃ m' a' : ℕ, f m' a' = true ∧ (m' : ℤ) - 262144 * a' = m1 - 262144 * a + (L.map Prod.snd).sum := by
  intro k
  induction k with
  | zero => intro F B m1 a hf; exact ⟨[], rfl, by simp, m1, a, hf, by simp⟩
  | succ k ih =>
    intro F B m1 a hf
    have e : facesB T D N C E Z f (k + 1) F B m1 a = and2 (and2 (Nat.blt (F % 32) N) (and2 (Nat.blt ((F >>> 5) % 32) N) (Nat.blt ((F >>> 10) % 32) N)))
      (edge E (F % 32) ((F >>> 5) % 32) fun e0 o0 => sd T.a (wt C (F % 32) + wt C ((F >>> 5) % 32)) e0 o0 fun S0 A0 =>
       edge E ((F >>> 5) % 32) ((F >>> 10) % 32) fun e1 o1 => sd T.b (wt C ((F >>> 5) % 32) + wt C ((F >>> 10) % 32)) e1 o1 fun S1 A1 =>
       edge E ((F >>> 10) % 32) (F % 32) fun e2 o2 => sd T.c (wt C ((F >>> 10) % 32) + wt C (F % 32)) e2 o2 fun S2 A2 =>
       and2 (Nat.ble (A0 + (A1 + A2)) 4095) (and2 (Nat.ble (B % 4294967296) 2147483647) (and2 (leB T.one (S0 + (S1 + S2)) (B % 4294967296)
          (sMask T.one D.a (fld Z (ix (F % 32) ((F >>> 5) % 32))) (sMask T.one D.b (fld Z (ix ((F >>> 5) % 32) ((F >>> 10) % 32)))
            (sMask T.one D.c (fld Z (ix ((F >>> 10) % 32) (F % 32))) 0))))
         (facesB T D N C E Z f k (F >>> 15) (B >>> 32) (m1 + B % 4294967296) (a + (A0 + (A1 + A2))))))) := rfl
    rw [e] at hf
    clear e
    simp only [edge_eq, sd_eq, and2_iff] at hf
    obtain ⟨⟨hx, hy, hz⟩, hA, hM, hl, hr⟩ := hf
    obtain ⟨L, h1, h2, m', a', h3, h4⟩ := ih _ _ _ _ hr
    have hA := Nat.le_of_ble_eq_true hA
    refine ⟨((F % 32, (F >>> 5) % 32, (F >>> 10) % 32), ((B % 4294967296 : ℕ) : ℤ) - 262144 * (cab (wt C (F % 32) + wt C ((F >>> 5) % 32)) (ef E (F % 32) ((F >>> 5) % 32))
      + (cab (wt C ((F >>> 5) % 32) + wt C ((F >>> 10) % 32)) (ef E ((F >>> 5) % 32) ((F >>> 10) % 32))
      + cab (wt C ((F >>> 10) % 32) + wt C (F % 32)) (ef E ((F >>> 10) % 32) (F % 32))) : ℕ)) :: L, ?_, ?_, m', a', h3, ?_⟩
    · rw [List.map_cons, h1]; rfl
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨⟨by simpa using hx, by simpa using hy, by simpa using hz⟩, box_of_nodes H ?_ ?_ ?_ ?_ ?_ ?_ fun k hk i0 i1 i2 hi K0 K1 K2 => ?_⟩
        iterate 6 exact Int.natCast_nonneg _
        exact face_box H (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) hA (Nat.le_of_ble_eq_true hM) hl hk hi K0 K1 K2
      · exact h2 p hp
    · rw [h4, List.map_cons, List.sum_cons]; push_cast; ring

/-- the points in the numbering of the list have the coordinates of the box `X` on all edges of the triples `l` -/
def InX {N : ℕ} (c0 : ℝ) (t : List (Triple N)) (X : ℕ) (y : Fin N → V) : Prop :=
  ∀ f ∈ t, InF (fld X (ix f.1 f.2.1)) (xc c0 ⟪y f.1, y f.2.1⟫) ∧ InF (fld X (ix f.2.1 f.2.2)) (xc c0 ⟪y f.2.1, y f.2.2⟫) ∧ InF (fld X (ix f.2.2 f.1)) (xc c0 ⟪y f.2.2, y f.1⟫)

/-- **One certificate excludes one box**: no points with this triangulation have all edges in the box `Z`. -/
theorem oneB_sound (H : Tabs c0 m l d T D) (h1 : c0 < 1) {N : ℕ} [NeZero N] {F C Z : ℕ} (hc : oneB T D N F C Z = true) (Y : Fin N → V) (s : Equiv.Perm (Fin N))
    (sep : Sep c0 Y) : ¬ ∃ (A : Hull27.Atlas N) (R g : Fin N → Fin N → ℝ), A.Regular ∧ Metric A c0 Y R g ∧ Shows A s (triples N F) ∧ InX c0 (triples N F) Z (Y ∘ s) := by
  classical
  rintro ⟨A, R, g, r, mt, S, X⟩
  have e : oneB T D N F C Z = facesB T D N C (C >>> (10 * N) >>> (32 * (2 * N - 4))) Z
    (fun m a => Nat.blt (m * 10000000000 + 4117748322926592 * sumW C N) (a * 2621440000000000)) (2 * N - 4) F (C >>> (10 * N)) 0 0 := rfl
  rw [e] at hc
  obtain ⟨L, h2, h3, m', a', h4, h5⟩ := facesB_sound H N C _ Z _ _ _ _ _ _ hc
  set E := C >>> (10 * N) >>> (32 * (2 * N - 4)) with hE
  have h6 : m' * 10000000000 + 4117748322926592 * sumW C N < a' * 2621440000000000 := by simpa using h4
  have v : ∀ x < N, ((fin N x : Fin N) : ℕ) = x := fun x hx => Nat.mod_eq_of_lt hx
  let LL : List (Triple N × ℤ) := L.map fun p => ((fin N p.1.1, fin N p.1.2.1, fin N p.1.2.2), p.2)
  have fs : LL.map Prod.fst = triples N F := by rw [triples, ← h2, List.map_map, List.map_map]; rfl
  have sn : LL.map Prod.snd = L.map Prod.snd := by rw [List.map_map]; rfl
  have nd : (LL.map Prod.fst).Nodup := by rw [fs]; exact S.nodup
  let W := wts N C E
  have ok : W.Ok := wts_ok N C E
  let B : Fin N → Fin N → ℕ := fun x u => fld Z (ix x u)
  -- the bound of every triple, for sides in the box
  have bd : ∀ t ∈ triples N F, BoxBound c0 (B t.1 t.2.1) (B t.2.1 t.2.2) (B t.2.2 t.1) (W.f t.1 t.2.1) (W.f t.2.1 t.2.2) (W.f t.2.2 t.1) (getZ LL t) := by
    intro t ht
    rw [← fs] at ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    rw [getZ_mem nd hp]
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h3 q hq
    simp only [W, B, wts_f, v _ a1, v _ a2, v _ a3]; exact a4
  -- the predicate of an edge: it is a side of a triple with its coordinate in the box
  have inB : ∀ x u, A.edge (s x) (s u) → InF (B x u) (xc c0 ⟪Y (s x), Y (s u)⟫) := by
    intro x u ed
    have cn := S.all _ _ ed
    simp only [Equiv.symm_apply_apply] at cn
    have mem := List.count_pos_iff.mp (by rw [cn]; norm_num : 0 < _)
    obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp mem
    obtain ⟨x1, x2, x3⟩ := X f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact x1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact x2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact x3
  have a := S.basic r mt sep (fun x u t => t ≤ c0 ∧ InF (B x u) (xc c0 t)) (fun x u ed => ⟨sep.2 _ _ (r.ne ed), inB x u ed⟩) (fun v => (W.w v : ℝ))
    (fun x u t => (W.n x u * xc c0 t + W.q x u * xc c0 t ^ 2) / 2) (fun x u t => W.b x u * xc c0 t)
    (fun x u t ht => by
      have := xc_nonneg h1 ht.1
      have a1 : (0 : ℝ) ≤ W.n x u := by exact_mod_cast ok.n0 x u
      have a2 : (0 : ℝ) ≤ W.q x u := by exact_mod_cast ok.q0 x u
      positivity)
    (fun x u t => by simp only [ok.ns, ok.qs]) (fun t => (getZ LL t : ℝ) / 2 ^ 16)
    (fun f hf R g0 g1 g2 t p0 p1 p2 => by
      have := bd f hf R g0 g1 g2 t p0.2 p1.2 p2.2
      simp only [side_eq] at this
      convert this using 2 <;> (simp only [Wts.f, xs, xc]; try push_cast) <;> rfl)
  have b0 := S.sum_anti r (fun x u => (W.b x u : ℝ) * xc c0 ⟪Y (s x), Y (s u)⟫) (fun x u ne => by rw [wts_b N C E x u ne, real_inner_comm]; push_cast; ring)
  have b1 : ((triples N F).map fun t => (getZ LL t : ℝ) / 2 ^ 16).sum = (((L.map Prod.snd).sum : ℤ) : ℝ) / 2 ^ 16 := by
    have k1 : ∀ M : List (Triple N), (M.map fun t => (getZ LL t : ℝ) / 2 ^ 16).sum = (((M.map (getZ LL)).sum : ℤ) : ℝ) / 2 ^ 16 := by
      intro M; induction M with
      | nil => simp
      | cons x M ih => simp only [List.map_cons, List.sum_cons]; rw [ih, Int.cast_add]; ring
    rw [k1, ← fs, List.map_map, ← sn]
    congr 3
    exact List.map_congr_left fun p hp => getZ_mem nd hp
  rw [b1] at a
  rw [b0] at a
  have w : ∑ x, (W.w x : ℝ) = -(sumW C N : ℕ) := by
    rw [sumW_eq]; simp only [W, wts]; push_cast; rw [Finset.sum_neg_distrib]
  rw [w, add_zero] at a
  have s2 : (((L.map Prod.snd).sum : ℤ) : ℝ) = m' - 262144 * a' := by
    have : (L.map Prod.snd).sum = (m' : ℤ) - 262144 * a' := by push_cast at h5; linarith
    rw [this]; push_cast; ring
  have h7 : (m' : ℝ) * 10000000000 + 4117748322926592 * (sumW C N : ℕ) < a' * 2621440000000000 := by exact_mod_cast h6
  have w0 : (0 : ℝ) ≤ (sumW C N : ℕ) := Nat.cast_nonneg _
  have p := mul_le_mul_of_nonneg_right pi_hi.le w0
  rw [s2, le_div_iff₀ (by positivity)] at a
  norm_num at p a
  nlinarith

end Tammes.CertK
