import Lines.CertPairTree

/-! # The symmetries of a map: the test of the kernel is sound

`autQ_sound`: an accepted entry of the list of symmetries belongs to a permutation of the points that commutes with the antipodes and maps faces to faces. -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Tammes.CertK.Row Hull27
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (nth co Good blt_no)

theorem tauN_eq (n x : ℕ) : tauN n x = if x < n then x + n else x - n := by
  unfold tauN
  cases a : Nat.blt x n
  · rw [if_neg (blt_no a)]; rfl
  · rw [if_pos (by simpa using a)]; rfl
theorem ap_eq (n V x : ℕ) : ap n V x = if x < n then im V x else tauN n (im V (x - n)) := by
  unfold ap
  cases a : Nat.blt x n
  · rw [if_neg (blt_no a)]; rfl
  · rw [if_pos (by simpa using a)]

/-! ### The set of the faces -/
/-- `x y z` or its antipode is a triple of the list, up to rotation -/
def InF6 (n : ℕ) (l : List (ℕ × ℕ × ℕ)) (c : ℕ) : Prop := ∃ t ∈ l, c = cod t.1 t.2.1 t.2.2 ∨ c = cod t.2.1 t.2.2 t.1 ∨ c = cod t.2.2 t.1 t.2.1 ∨
  c = cod (tauN n t.2.1) (tauN n t.1) (tauN n t.2.2) ∨ c = cod (tauN n t.1) (tauN n t.2.2) (tauN n t.2.1) ∨ c = cod (tauN n t.2.2) (tauN n t.2.1) (tauN n t.1)
theorem sb1_bit {S c i : ℕ} (h : (sb1 S c).testBit i = true) : S.testBit i = true ∨ i = c := by
  have h : (S ||| 2 ^ c).testBit i = true := h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff] at h
  exact h.imp id Eq.symm
theorem fset_bit {n : ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)) (S i : ℕ), (fset n l S).testBit i = true → S.testBit i = true ∨ InF6 n l i
  | [], S, i, h => .inl h
  | t :: l, S, i, h => by
    have h : (force (sb1 (sb1 (sb1 S (cod t.1 t.2.1 t.2.2)) (cod t.2.1 t.2.2 t.1)) (cod t.2.2 t.1 t.2.1)) fun S =>
      force (tauN n t.2.1) fun x => force (tauN n t.1) fun y => force (tauN n t.2.2) fun z =>
      force (sb1 (sb1 (sb1 S (cod x y z)) (cod y z x)) (cod z x y)) fun S => fset n l S).testBit i = true := h
    simp only [fast_force] at h
    rcases fset_bit l _ i h with h | ⟨t', a, b⟩
    · rcases sb1_bit h with h | h
      · rcases sb1_bit h with h | h
        · rcases sb1_bit h with h | h
          · rcases sb1_bit h with h | h
            · rcases sb1_bit h with h | h
              · rcases sb1_bit h with h | h
                · exact .inl h
                · exact .inr ⟨t, List.mem_cons_self .., by tauto⟩
              · exact .inr ⟨t, List.mem_cons_self .., by tauto⟩
            · exact .inr ⟨t, List.mem_cons_self .., by tauto⟩
          · exact .inr ⟨t, List.mem_cons_self .., by tauto⟩
        · exact .inr ⟨t, List.mem_cons_self .., by tauto⟩
      · exact .inr ⟨t, List.mem_cons_self .., by tauto⟩
    · exact .inr ⟨t', List.mem_cons_of_mem _ a, b⟩
theorem tb_bit {S c : ℕ} (h : tb S c = true) : S.testBit c = true := by
  have h : S >>> c &&& 1 = 1 := Nat.eq_of_beq_eq_true h
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod, h]; rfl
theorem cod_inj {x y z a b c : ℕ} (hx : x < 64) (hy : y < 64) (ha : a < 64) (hb : b < 64) (h : cod x y z = cod a b c) : x = a ∧ y = b ∧ z = c := by
  have h : x + (64 * y + 4096 * z) = a + (64 * b + 4096 * c) := h
  omega

variable {n N : ℕ} (h : N = n + n) [NeZero N] {F : ℕ} {EL : List (ℕ × ℕ)}
theorem fin_tauN {x : ℕ} (hx : x < N) : fin N (tauN n x) = tau h (fin N x) := by
  have v : ((fin N x : Fin N) : ℕ) = x := Nat.mod_eq_of_lt hx
  apply Fin.ext
  rw [tau_val, v, ← tauN_eq, fin_val]
  rw [tauN_eq]; split_ifs <;> omega
theorem hasT_mate {H : List (Triple N)} {x y z : Fin N} (k : HasT (full h H) x y z) : HasT (full h H) (tau h y) (tau h x) (tau h z) := by
  have key : ∀ f : Triple N, f ∈ full h H → mateT h f ∈ full h H := fun f hf => by
    rcases List.mem_append.mp hf with hf | hf
    · exact List.mem_append_right _ (List.mem_map_of_mem hf)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      rw [mateT_mateT]; exact List.mem_append_left _ hg
  rcases k with k | k | k
  · exact .inl (key _ k)
  · exact .inr (.inr (key _ k))
  · exact .inr (.inl (key _ k))
/-- a bit of the set is a triple of the lift -/
theorem hasT_of_bit (m : MapQ n F EL) {x y z : ℕ} (hx : x < N) (hy : y < N) (k : InF6 n (decQ (2 * n - 2) F) (cod x y z)) : HasT (full h (triQ N n F)) (fin N x) (fin N y) (fin N z) := by
  have n32 := m.n32
  obtain ⟨t, ht, k⟩ := k
  obtain ⟨d1, d2, d3⟩ := m.dart t ht
  have l1 := d1.lx; have l2 := d2.lx; have l3 := d3.lx
  have tl : ∀ {u}, u < 2 * n → tauN n u < 64 := fun {u} hu => by rw [tauN_eq]; split_ifs <;> omega
  have mem : (fin N t.1, fin N t.2.1, fin N t.2.2) ∈ full h (triQ N n F) := List.mem_append_left _ (List.mem_map_of_mem (f := fun t : ℕ × ℕ × ℕ => ((fin N t.1, fin N t.2.1, fin N t.2.2) : Triple N)) ht)
  have base : HasT (full h (triQ N n F)) (fin N t.1) (fin N t.2.1) (fin N t.2.2) := .inl mem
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

theorem autQ_sound (m : MapQ n F EL) {S V P : ℕ} (hS : ∀ c, S.testBit c = true → InF6 n (decQ (2 * n - 2) F) c) (q : autQ n F EL S V P = true) : AutQ h F EL P := by
  unfold autQ at q
  simp only [and2_iff, List.all_eq_true, List.mem_range] at q
  obtain ⟨⟨a, b⟩, c, d⟩ := q
  have n1 := m.n1
  have a : ∀ x < n, im V x < 2 * n := fun x hx => by simpa using a x hx
  have b := (bits_spec _ _ _ b).2.1
  have inj : ∀ x < n, ∀ u < n, im V x % n = im V u % n → x = u := fun x hx u hu e =>
    List.inj_on_of_nodup_map b (List.mem_range.mpr hx) (List.mem_range.mpr hu) e
  have tl : ∀ {u}, u < 2 * n → tauN n u < 2 * n := fun {u} hu => by rw [tauN_eq]; split_ifs <;> omega
  have al : ∀ {x}, x < 2 * n → ap n V x < 2 * n := fun {x} hx => by
    rw [ap_eq]; split_ifs with k
    · exact a x k
    · exact tl (a _ (by omega))
  have tm : ∀ x, x < 2 * n → tauN n x % n = x % n := fun x hx => by
    rw [tauN_eq]; split_ifs with c
    · exact Nat.add_mod_right _ _
    · conv_rhs => rw [show x = x - n + n by omega, Nat.add_mod_right]
  -- the permutation
  let f : Fin N → Fin N := fun x => ⟨ap n V x.1, by have := al (x := x.1) (by have := x.2; omega); omega⟩
  have comm : ∀ x, f (tau h x) = tau h (f x) := fun x => by
    apply Fin.ext
    rw [tau_val]
    show ap n V (tau h x).1 = if ap n V x.1 < n then ap n V x.1 + n else ap n V x.1 - n
    rw [← tauN_eq, ap_eq, ap_eq, tau_val]
    have := x.2
    by_cases k : x.1 < n
    · rw [if_pos k, if_neg (by omega), if_pos k, Nat.add_sub_cancel]
    · rw [if_neg k, if_pos (by omega), if_neg k]
      have := a (x.1 - n) (by omega)
      generalize im V (x.1 - n) = u at *
      rw [tauN_eq, tauN_eq]; split_ifs <;> omega
  have md : ∀ x : Fin N, (f x).1 % n = im V (x.1 % n) % n := fun x => by
    show ap n V x.1 % n = _
    have := x.2
    rw [ap_eq]
    by_cases k : x.1 < n
    · rw [if_pos k, Nat.mod_eq_of_lt k]
    · rw [if_neg k, tm _ (a _ (by omega)), show x.1 % n = x.1 - n by rw [show x.1 = x.1 - n + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega]
  have fi : Function.Injective f := fun x u e => by
    have k := inj _ (Nat.mod_lt x.1 (by omega)) _ (Nat.mod_lt u.1 (by omega)) (by rw [← md, ← md, e])
    by_contra ne
    have : x = tau h u := by
      apply Fin.ext
      rw [tau_val]
      have hx := x.2; have hu := u.2
      have ne' : x.1 ≠ u.1 := fun c => ne (Fin.ext c)
      have low : ∀ k : ℕ, k < N → ¬ k < n → k % n = k - n := fun k hk hn => by
        rw [show k = k - n + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      by_cases c1 : x.1 < n <;> by_cases c2 : u.1 < n
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at k; exact absurd k ne'
      · rw [Nat.mod_eq_of_lt c1, low _ hu c2] at k; rw [if_neg c2]; exact k
      · rw [low _ hx c1, Nat.mod_eq_of_lt c2] at k; rw [if_pos c2]; omega
      · rw [low _ hx c1, low _ hu c2] at k; omega
    rw [this, comm] at e
    exact (lift_anti h (fun _ => 0)).ne _ e
  let ρ : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  have ρv : ∀ {x : ℕ}, x < 2 * n → ρ (fin N x) = fin N (ap n V x) := fun {x} hx => by
    apply Fin.ext
    rw [fin_val (by have := al hx; omega)]
    show ap n V (fin N x : Fin N).1 = _
    rw [fin_val (by omega)]
  have cρ : Comm h ρ := comm
  refine ⟨ρ, cρ, fun f hf => ?_, fun i hi => ?_⟩
  · have key : ∀ t ∈ decQ (2 * n - 2) F, HasT (full h (triQ N n F)) (ρ (fin N t.1)) (ρ (fin N t.2.1)) (ρ (fin N t.2.2)) := fun t ht => by
      obtain ⟨d1, d2, d3⟩ := m.dart t ht
      rw [ρv d1.lx, ρv d2.lx, ρv d3.lx]
      have := al d1.lx; have := al d2.lx
      exact hasT_of_bit h m (by omega) (by omega) (hS _ (tb_bit (c t ht)))
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
      exact key t ht
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
      have := hasT_mate h (key t ht)
      simp only [mateT]
      rw [cρ, cρ, cρ]; exact this
  · obtain ⟨p, q⟩ := d i hi
    have p : im P i < EL.length := by simpa using p
    obtain ⟨q1, q2⟩ := q
    obtain ⟨l1, l2, l3⟩ := m.lab i hi
    refine ⟨p, ?_⟩
    rw [ρv (by omega), ρv (by omega), fin_val (by have := al (x := (nth (0, 0) EL i).1) (by omega); omega), fin_val (by have := al (x := (nth (0, 0) EL i).2) (by omega); omega)]
    exact (Prod.ext (Nat.eq_of_beq_eq_true q1) (Nat.eq_of_beq_eq_true q2)).symm
end Lines.Pair
