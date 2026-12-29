import Lines.ForbidRimP1
import Lines.RimOk

/-! # The packed rows with rim layer: from the lanes to the readable tests `layer1`, `layer2`, `paid`, `total2` -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Forbid.G.Rr
open Lines.Gen (anti distinct)
open Lines.Forbid.G.Pe (edJ LanQ grow' side_ok)
open Tammes.CertK.Blk (Bk Sd)
local notation "dg" => dig 40 1099511627775

/-! ### Lanes of a list of darts -/
structure Ln (X : ℕ) (l : List (ℕ × ℕ)) : Prop where
  eq : ∀ k, dg X k = at_ Prod.fst lnV l k
  lt : ∀ e ∈ l, e.1 < 4096 ∧ e.2 < 268435456
  nd : (l.map Prod.fst).Nodup
section
variable {X : ℕ} {l : List (ℕ × ℕ)} (H : Ln X l)
include H
theorem Ln.val {e : ℕ × ℕ} (he : e ∈ l) : dg X e.1 = 268435456 + e.2 := by rw [H.eq, at_in H.nd e he]; rfl
theorem Ln.out {k : ℕ} (h : k ∉ l.map Prod.fst) : dg X k = 0 := by rw [H.eq, at_out _ _ h]
theorem Ln.ne {k : ℕ} : dg X k ≠ 0 ↔ k ∈ l.map Prod.fst := by
  refine ⟨fun h => by by_contra c; exact h (H.out c), fun h => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  rw [H.val he]; omega
theorem Ln.up (k : ℕ) : dg X k < 536870912 := by
  by_cases h : k ∈ l.map Prod.fst
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    have := (H.lt e he).2
    rw [H.val he]; omega
  · rw [H.out h]; norm_num
theorem Ln.on (k : ℕ) : on (dg X k) = 1 ↔ k ∈ l.map Prod.fst := by
  by_cases h : k ∈ l.map Prod.fst
  · refine ⟨fun _ => h, fun _ => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    have := (H.lt e he).2
    rw [H.val he]; unfold G.on; omega
  · rw [H.out h, on0]
    exact ⟨fun j => absurd j (by norm_num), fun j => absurd j h⟩
theorem Ln.lt' {k : ℕ} (h : k ∈ l.map Prod.fst) : k < 4096 := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  exact (H.lt e he).1
end
theorem long_lt {l : List (ℕ × ℕ)} (h : ∀ e ∈ l, e.1 < 4096 ∧ e.2 < 268435456) (n : l.length ≤ 1000) : num 40 Prod.fst lnV l < 2 ^ (40 * 4096) := by
  refine lt_of_le_of_lt (num_lt40 l h) ?_
  have e : 2 ^ (40 * 4096) = 2 ^ 40 * 2 ^ (40 * 4095) := by rw [← pow_add]
  have p : 0 < 2 ^ (40 * 4095) := Nat.two_pow_pos _
  rw [e]
  generalize 2 ^ (40 * 4095) = P at *
  have : l.length * 536870912 < 2 ^ 40 := by rw [show (2 : ℕ) ^ 40 = 1099511627776 by norm_num]; omega
  exact Nat.mul_lt_mul_of_pos_right this p
theorem long_dg {l : List (ℕ × ℕ)} (h : ∀ e ∈ l, e.2 < 268435456) (n : l.length ≤ 1000) (k : ℕ) : dg (num 40 Prod.fst lnV l) k = at_ Prod.fst lnV l k := by
  rw [show (1099511627775 : ℕ) = 2 ^ 40 - 1 by norm_num]
  refine dig_num 40 _ _ _ (fun k => lt_of_le_of_lt (at_len l h k) ?_) k
  rw [show (2 : ℕ) ^ 40 = 1099511627776 by norm_num]; omega
theorem ln_of {l : List (ℕ × ℕ)} (h : ∀ e ∈ l, e.1 < 4096 ∧ e.2 < 268435456) (n : l.length ≤ 1000) (nd : (l.map Prod.fst).Nodup) : Ln (num 40 Prod.fst lnV l) l :=
  ⟨long_dg (fun e he => (h e he).2) n, h, nd⟩

/-! ### Every dart has its opposite dart -/
theorem ev_dich {k : ℕ} (h : k < 4096) : ev k = true ∨ ev (k ^^^ 65) = true := by
  cases e : even k with
  | true => exact .inl (ev_even.mpr ⟨h, e⟩)
  | false => exact .inr (ev_even.mpr ⟨Nat.xor_lt_two_pow (n := 12) h (by norm_num), by rw [even_xor, e]; rfl⟩)
theorem sub_ok {a b k : ℕ} (h : sub a b = true) (x : dg a k = 1) (y : dg b k ≤ 1) : dg b k = 1 := by
  have t : dg (Nat.lor a b) k = dg b k := by rw [beq_iff.mp h]
  rw [dg_lor, x] at t
  have : dg b k = 0 ∨ dg b k = 1 := by omega
  rcases this with z | z
  · rw [z] at t; exact absurd t (by decide)
  · exact z
theorem rimT_ok {Z T R : ℕ} {lZ lT lR : List (ℕ × ℕ)} (HZ : Ln Z lZ) (HT : Ln T lT) (HR : Ln R lR) (h : rimT Z T R = true) :
    (∀ k ∈ lZ.map Prod.fst, k ^^^ 65 ∈ lZ.map Prod.fst) ∧ ∀ k ∈ lR.map Prod.fst, k ^^^ 65 ∈ lT.map Prod.fst := by
  obtain ⟨h1, h⟩ := and2_iff.mp h
  obtain ⟨h2, h3⟩ := and2_iff.mp h
  have o {X : ℕ} {l : List (ℕ × ℕ)} (H : Ln X l) {k : ℕ} (hk : ev k = true) : dg (pre (opp X)) k = on (dg X (k ^^^ 65)) := by
    rw [pre_dg, hk, cond_true, opp_dg, hk, cond_true, Nat.mod_eq_of_lt (H.up _)]
  have p {X k : ℕ} (hk : ev k = true) : dg (pre X) k = on (dg X k) := by rw [pre_dg, hk, cond_true]
  have a1 {k : ℕ} (hk : ev k = true) : k ∈ lZ.map Prod.fst ↔ k ^^^ 65 ∈ lZ.map Prod.fst := by
    have t : dg (pre Z) k = dg (pre (opp Z)) k := congrArg (fun X => dg X k) (beq_iff.mp h1)
    rw [p hk, o HZ hk] at t
    rw [← HZ.on, ← HZ.on, t]
  have a2 {k : ℕ} (hk : ev k = true) (m : k ∈ lR.map Prod.fst) : k ^^^ 65 ∈ lT.map Prod.fst := by
    have t := sub_ok h2 (k := k) (by rw [p hk]; exact (HR.on k).mpr m) (by rw [o HT hk]; exact on_le _)
    rw [o HT hk] at t; exact (HT.on _).mp t
  have a3 {k : ℕ} (hk : ev k = true) (m : k ^^^ 65 ∈ lR.map Prod.fst) : k ∈ lT.map Prod.fst := by
    have t := sub_ok h3 (k := k) (by rw [o HR hk]; exact (HR.on _).mpr m) (by rw [p hk]; exact on_le _)
    rw [p hk] at t; exact (HT.on _).mp t
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rcases ev_dich (HZ.lt' hk) with e | e
    · exact (a1 e).mp hk
    · exact (a1 e).mpr (by rw [xor_xor65]; exact hk)
  · rcases ev_dich (HR.lt' hk) with e | e
    · exact a2 e hk
    · exact a3 e (by rw [xor_xor65]; exact hk)

/-! ### The payments -/
def pmk (l : List (ℕ × ℤ)) (k : ℕ) : ℤ := List.rec 0 (fun e _ ih => bif Nat.beq e.1 k then e.2 else ih) l
theorem pmk_of : ∀ {l : List (ℕ × ℤ)}, (l.map Prod.fst).Nodup → ∀ e ∈ l, pmk l e.1 = e.2
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, nd, e, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    have s : pmk (a :: l) e.1 = bif Nat.beq a.1 e.1 then a.2 else pmk l e.1 := rfl
    rw [s]
    rcases List.mem_cons.mp h with rfl | h
    · rw [beq_iff.mpr rfl, cond_true]
    · have : a.1 ≠ e.1 := fun j => nd.1 (j ▸ List.mem_map_of_mem h)
      rw [show Nat.beq a.1 e.1 = false from by rw [Bool.eq_false_iff]; exact fun j => this (beq_iff.mp j), cond_false]
      exact pmk_of nd.2 e h
theorem pm_eq (R : Rim.Rw) (x y : ℕ) : Rim.pm R x y = pmk R.pay (key (code x y)) := rfl
theorem seen_iff' {F : Rim.Fs} {a b : ℕ} : Rim.seen F a b = true ↔ code a b ∈ codes F := by unfold Rim.seen; exact List.contains_iff_mem
theorem paid_ok {R : Rim.Rw} {F : Rim.Fs} {l : List Ri} {f : Ri → ℤ} (hp : R.pay = l.map fun e => (key (rcd e), f e)) (nk : (l.map fun e => key (rcd e)).Nodup) (nd : (codes F).Nodup)
    (hl : ∀ k, k ∈ l.map (fun e => rcd e ^^^ 65) ↔ k ∈ codes F ∧ k ^^^ 65 ∉ codes F) (ne : ∀ c ∈ crns F, c.1 < 64 ∧ c.2.1 < 64 ∧ c.1 / 2 ≠ c.2.1 / 2) : Rim.paid R F = (l.map f).sum := by
  have e1 : Rim.paid R F = ((((crns F).filter fun c => !Rim.seen F c.2.1 c.1).map fun c => code c.1 c.2.1).map fun k => pmk R.pay (key k)).sum := by
    unfold Rim.paid; rw [List.map_map]; rfl
  have e2 : (l.map f) = (l.map fun e => rcd e ^^^ 65).map fun k => pmk R.pay (key k) := by
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    show f e = pmk R.pay (key (rcd e ^^^ 65))
    rw [key_xor, hp]
    exact (pmk_of (by rw [List.map_map]; exact nk) _ (List.mem_map_of_mem (f := fun e => (key (rcd e), f e)) he)).symm
  rw [e1, e2]
  refine List.Perm.sum_eq (List.Perm.map _ ((List.perm_ext_iff_of_nodup ?_ ?_).mpr fun k => ?_))
  · exact List.Nodup.sublist (List.filter_sublist.map _) nd
  · refine List.Nodup.of_map key ?_
    rw [List.map_map]
    have : (key ∘ fun e => rcd e ^^^ 65) = fun e => key (rcd e) := funext fun e => key_xor _
    rw [this]; exact nk
  · rw [hl, List.mem_map]
    have s {c : ℕ × ℕ × ℕ} (hc : c ∈ crns F) : code c.1 c.2.1 ^^^ 65 = code c.2.1 c.1 := by obtain ⟨a, b, d⟩ := ne c hc; exact code_swap a b d
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨m, u⟩ := List.mem_filter.mp hc
      refine ⟨code_mem m, fun j => ?_⟩
      rw [s m] at j
      rw [seen_iff'.mpr j] at u
      exact absurd u (by decide)
    · rintro ⟨h1, h2⟩
      obtain ⟨c, m, rfl⟩ := List.mem_map.mp h1
      refine ⟨c, List.mem_filter.mpr ⟨m, ?_⟩, rfl⟩
      rw [s m] at h2
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      exact fun j => h2 (seen_iff'.mp j)
theorem total2_pos {pr : Rows.Sparse.Prices} {lo hi : ℤ} {p : Pat} {R R0 : Rim.Rw} {n r z X U G x y B a b : ℕ} (hx : (x : ℤ) - y = base R.cls) (hn : R.s.length = n) (hz : R.z = z) (hX : (X : ℤ) ≤ ∑ j ∈ range n, (Rim.low2 lo hi p R0 j + B))
    (lm : ∀ i, Rim.low2 lo hi p R0 i ≤ Rim.low2 lo hi p R i) (hG : gain pr p R.toRow = G) (hm : R.m.sum + Rim.paid R p.faces = (U : ℤ) - r * a) (hb : b = a * 10000000000)
    (h : y + (n * B + (2 * z * pr.budget * 655360000 + U * 10000000000)) < x + (X + (G * 655360000 + r * b))) : 0 < Rim.total2 pr lo hi p R := by
  unfold Rim.total2
  rw [isum_sum, hn, hG, hz, hm, ← hx]
  have k : ∑ j ∈ range n, (Rim.low2 lo hi p R0 j + (B : ℤ)) ≤ ∑ j ∈ range n, Rim.low2 lo hi p R j + n * B := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    exact Int.add_le_add_right (sum_le_sum fun j _ => lm j) _
  have h : (y : ℤ) + (n * B + (2 * z * pr.budget * 655360000 + U * 10000000000)) < x + (X + (G * 655360000 + r * b)) := by exact_mod_cast h
  rw [hb] at h
  unfold scl
  push_cast at h hX ⊢
  linarith only [h, hX, k]

/-! ### The row, as far as the missing triangles need it -/
structure Rm (Z Q P T z h0 nq : ℕ) (F : Rim.Fs) (l5 lE : List (ℕ × ℕ)) (li : List Ri) (LL : List (ℕ × ℕ)) (R : Rim.Rw) (V Wr n : ℕ) : Prop where
  F1 : ∀ c ∈ crns F, (c.1 < 64 ∧ c.2.1 < 64) ∧ c.1 / 2 ≠ c.2.1 / 2 ∧ c.1 / 2 < n ∧ c.2.1 / 2 < n
  c5 : l5.map Prod.fst = codes F
  cE : lE.map Prod.fst = codes F
  lnT : Ln T l5
  lnZ : Ln Z (l5 ++ li.map sZ)
  lnQ : Ln Q (lE ++ li.map sQ)
  lnP : ∀ e ∈ li, dg P (rcd e) = e.2.2.2
  li_lt : ∀ e ∈ li, (e.1.1 < 64 ∧ e.1.2 < 64) ∧ e.2.1 < 268435456 ∧ e.2.2.1 < 268435456 ∧ e.2.2.2 < 1099511627776
  op : ∀ k ∈ codes F ++ li.map rcd, k ^^^ 65 ∈ codes F ++ li.map rcd
  opT : ∀ e ∈ li, rcd e ^^^ 65 ∈ codes F
  H : Lan Z z (h0 * 16384) (codes F ++ li.map rcd) LL
  HQ : LanQ Q nq (codes F ++ li.map rcd)
  tab : R.tab = (tbl Z).map (edJ Z Q)
  p0 : R.p0 = ((h0 : ℤ), ((nq % 16384 : ℕ) : ℤ), ((nq / 16384 : ℕ) : ℤ))
  z0 : R.z = z
  z8 : z ≤ 8192
  hs : ∀ a < n, R.s.getD a 0 = (dig 16 65535 V a : ℤ) - 32768
  hv : ∀ a < n, R.rv.getD a 0 = (dig 40 1099511627775 Wr a : ℤ) - 549755813888
  pay : R.pay = li.map fun e => (key (rcd e), (e.2.2.2 : ℤ) - 17179869184)
section
variable {Z Q P T z h0 nq : ℕ} {F : Rim.Fs} {l5 lE : List (ℕ × ℕ)} {li : List Ri} {LL : List (ℕ × ℕ)} {R : Rim.Rw} {V Wr n : ℕ} (X : Rm Z Q P T z h0 nq F l5 lE li LL R V Wr n)
include X
theorem Rm.cs : (l5 ++ li.map sZ).map Prod.fst = codes F ++ li.map rcd := by rw [List.map_append, X.c5, List.map_map]; rfl
theorem Rm.cq : (lE ++ li.map sQ).map Prod.fst = codes F ++ li.map rcd := by rw [List.map_append, X.cE, List.map_map]; rfl
theorem Rm.nd : (codes F ++ li.map rcd).Nodup := X.cs ▸ X.lnZ.nd
theorem Rm.lt {k : ℕ} (h : k ∈ codes F ++ li.map rcd) : k < 4096 := X.lnZ.lt' (by rw [X.cs]; exact h)
theorem Rm.dis {k : ℕ} (h : k ∈ li.map rcd) : k ∉ codes F := fun j => (List.nodup_append.mp X.nd).2.2 _ j _ h rfl
/-- the keys of the rim sides are different -/
theorem Rm.nk : (li.map fun e => key (rcd e)).Nodup := by
  have n2 : (li.map rcd).Nodup := (List.nodup_append.mp X.nd).2.1
  have e : (li.map fun e => key (rcd e)) = (li.map rcd).map key := by rw [List.map_map]; rfl
  rw [e]
  refine List.Nodup.map_on (fun a ha b hb h => ?_) n2
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
  rcases Rim.key_inj h with h | h
  · exact h
  · exact absurd (h ▸ X.opT f hf) (X.dis (List.mem_map_of_mem he))
/-- a dart of the pattern -/
theorem Rm.dart {a b : ℕ} (ha : a < 64) (hb : b < 64) (h : code a b ∈ codes F) : a / 2 ≠ b / 2 ∧ a / 2 < n ∧ b / 2 < n := by
  obtain ⟨c, hc, e⟩ := List.mem_map.mp h
  obtain ⟨⟨l1, l2⟩, ne, n1, n2⟩ := X.F1 c hc
  rcases code_inj l1 l2 ha hb e with ⟨rfl, rfl⟩ | ⟨e1, e2⟩
  · exact ⟨ne, n1, n2⟩
  · rw [e1, anti_div] at n1; rw [e2, anti_div] at n2; rw [e1, e2, anti_div, anti_div] at ne
    exact ⟨ne.symm, n2, n1⟩
/-- a rim side: the ends of its missing dart -/
theorem Rm.rim {e : Ri} (he : e ∈ li) : e.1.1 / 2 ≠ e.1.2 / 2 ∧ e.1.1 / 2 < n ∧ e.1.2 / 2 < n ∧ code e.1.2 e.1.1 ∈ codes F := by
  obtain ⟨⟨l1, l2⟩, -⟩ := X.li_lt e he
  have ne : e.1.1 / 2 ≠ e.1.2 / 2 := fun c => by
    have o := X.H.one (rcd e) (List.mem_append_right _ (List.mem_map_of_mem he))
    rw [show rcd e = code e.1.1 e.1.2 from rfl, X.H.same _ (code_lt l1 l2) (half_code _ _ l1 l2 c), on0] at o
    exact absurd o (by norm_num)
  have m := X.opT e he
  unfold rcd at m
  rw [code_swap l1 l2 ne] at m
  obtain ⟨-, n1, n2⟩ := X.dart l2 l1 m
  exact ⟨ne, n2, n1, m⟩
/-- the missing dart of a side with one triangle -/
theorem Rm.find {a v : ℕ} (ha : a < 64) (hv : v < 64) (h : code a v ∈ codes F) (k : code v a ∉ codes F) : ∃ e ∈ li, code v a = rcd e ∧ ((v = e.1.1 ∧ a = e.1.2) ∨ (v = anti e.1.2 ∧ a = anti e.1.1)) := by
  have ne := (X.dart ha hv h).1
  have m := X.op _ (List.mem_append_left _ h)
  rw [code_swap ha hv ne] at m
  obtain ⟨e, he, j⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_left k)
  obtain ⟨⟨l1, l2⟩, -⟩ := X.li_lt e he
  exact ⟨e, he, j.symm, code_inj hv ha l1 l2 j.symm⟩
theorem Rm.pm {e : Ri} (he : e ∈ li) {x y : ℕ} (h : key (code x y) = key (rcd e)) : Rim.pm R x y = (e.2.2.2 : ℤ) - 17179869184 := by
  rw [pm_eq, h, X.pay]
  refine pmk_of ?_ _ (List.mem_map_of_mem (f := fun e : Ri => (key (rcd e), (e.2.2.2 : ℤ) - 17179869184)) he)
  rw [List.map_map]
  exact X.nk
theorem Rm.wt {a : ℕ} (h : a / 2 < n) : Forbid.wt R.toRow a = (wt V (a / 2) : ℤ) - 32768 := X.hs _ h
theorem Rm.rc {a : ℕ} (h : a / 2 < n) : Rim.rc R a = (rt Wr (a / 2) : ℤ) - 549755813888 := X.hv _ h
/-- the missing dart of a rim side -/
theorem Rm.side {e : Ri} (he : e ∈ li) {x y : ℕ} (h : code x y = rcd e) (hx : x / 2 < n) (hy : y / 2 < n) :
    sd R.toRow x y = sG (Rr.wt V (x / 2) + Rr.wt V (y / 2) + e.2.1 / 16384) (e.2.1 % 16384) (e.2.2.1 % 16384) (e.2.2.1 / 16384) := by
  obtain ⟨-, l1, l2, -⟩ := X.li_lt e he
  refine side_ok X.H X.HQ X.tab l1 l2 (by rw [h]; exact List.mem_append_right _ (List.mem_map_of_mem he)) ?_ ?_ (X.wt hx) (X.wt hy)
  · rw [h]; exact X.lnZ.val (e := sZ e) (List.mem_append_right _ (List.mem_map_of_mem he))
  · rw [h]; exact X.lnQ.val (e := sQ e) (List.mem_append_right _ (List.mem_map_of_mem he))
/-- a side of the triangles outside -/
theorem Rm.free {w1 w2 : ℕ} : sG (w1 + w2 + (h0 * 16384 + (8192 - z)) / 16384) ((h0 * 16384 + (8192 - z)) % 16384) (nq % 16384) (nq / 16384) = Forbid.mk (((w1 : ℤ) - 32768) + ((w2 : ℤ) - 32768)) R.p0 (-R.z) := by
  have e1 : (h0 * 16384 + (8192 - z)) / 16384 = h0 := by omega
  have e2 : (h0 * 16384 + (8192 - z)) % 16384 = 8192 - z := by omega
  rw [e1, e2, X.p0, X.z0]; exact side_sG X.z8
/-- an edge that the pattern does not have -/
theorem Rm.none {a b : ℕ} (ha : a < 64) (hb : b < 64) (h : code a b ∉ codes F ++ li.map rcd) : sd R.toRow a b = Forbid.mk (Forbid.wt R.toRow a + Forbid.wt R.toRow b) R.p0 (-R.z) := by
  have nk : ∀ k, ev k = true → k ∉ codes F ++ li.map rcd → k ^^^ 65 ∉ codes F ++ li.map rcd → Forbid.find R.toRow k = ⟨k, R.p0, -R.z, -R.z⟩ := fun k _ h1 h2 => by
    have nd : (R.tab.map Ed.k).Nodup := by rw [X.tab]; exact (grow_spec (grow' X.H)).2
    rcases find_spec (r := R.toRow) nd k with ⟨m, e⟩ | ⟨e, -⟩
    · rw [X.tab] at m
      obtain ⟨j, hj, i⟩ := List.mem_map.mp m
      have : j = k := by rw [← e, ← i]; rfl
      subst this
      exact absurd (X.H.mem.mp hj).2 (not_or.mpr ⟨h1, h2⟩)
    · exact e
  have h2 : code a b ^^^ 65 ∉ codes F ++ li.map rcd := fun j => h (by have := X.op _ j; rwa [xor_xor65] at this)
  have l := code_lt ha hb
  unfold sd pol
  rw [chg_eq, key_eq]
  cases e : even (code a b) with
  | true => rw [if_pos rfl, if_pos rfl, nk _ (ev_even.mpr ⟨l, e⟩) h h2]
  | false =>
    have e' : ev (code a b ^^^ 65) = true := ev_even.mpr ⟨Nat.xor_lt_two_pow (n := 12) l (by norm_num), by rw [even_xor, e]; rfl⟩
    rw [if_neg (by decide), if_neg (by decide), nk _ e' h2 (by rw [xor_xor65]; exact h)]

/-! ### (R1) -/
theorem Rm.one {B : Bk} {cw i : ℕ} {e : Ri} (he : e ∈ li) {f : Cl} (hw : f.w = (wV cw i : ℤ) - 32768) (hP : f.P = (prL cw i : ℤ) - 549755813888)
    (t : ∀ {k : ℤ}, ((e.2.2.2 + (rt Wr (e.1.1 / 2) + rt Wr (e.1.2 / 2)) + prL cw i : ℕ) : ℤ) = k + 1666447310848 →
      TileS B (Rr.wt V (e.1.1 / 2)) (Rr.wt V (e.1.2 / 2)) (wV cw i) e.2.1 (h0 * 16384 + (8192 - z)) (h0 * 16384 + (8192 - z)) e.2.2.1 nq nq k) : Rim.one1 [B] R e.1.2 e.1.1 f = true := by
  obtain ⟨ne, n1, n2, -⟩ := X.rim he
  have l := (X.li_lt e he).1
  have pay := X.pm he (x := e.1.2) (y := e.1.1) (by rw [← code_swap l.1 l.2 ne, key_xor]; rfl)
  have f1 := X.free (w1 := Rr.wt V (e.1.2 / 2)) (w2 := wV cw i)
  have f2 := X.free (w1 := wV cw i) (w2 := Rr.wt V (e.1.1 / 2))
  unfold Rim.one1
  rw [X.side he rfl n1 n2, pay, X.rc n2, X.rc n1, X.wt n1, X.wt n2, hw, hP, ← f1, ← f2]
  exact t (by push_cast; ring)
theorem Rm.layer1 {p : Pat} (pF : p.faces = F) {B : Bk} {cw c : ℕ} {Ds : List Dg}
    (L1 : ∀ e ∈ li, bit c (e.1.1 / 2) = true ∨ bit c (e.1.2 / 2) = true ∨ ∀ i < Ds.length, ∀ {k : ℤ}, ((e.2.2.2 + (rt Wr (e.1.1 / 2) + rt Wr (e.1.2 / 2)) + prL cw i : ℕ) : ℤ) = k + 1666447310848 →
      TileS B (Rr.wt V (e.1.1 / 2)) (Rr.wt V (e.1.2 / 2)) (wV cw i) e.2.1 (h0 * 16384 + (8192 - z)) (h0 * 16384 + (8192 - z)) e.2.2.1 nq nq k)
    (cl : ∀ a, bit c (a / 2) = true → Rim.closes R p a = true) (hc : ∀ f ∈ R.cls, ∃ i < Ds.length, f.w = (wV cw i : ℤ) - 32768 ∧ f.P = (prL cw i : ℤ) - 549755813888) : Rim.layer1 [B] R p = true := by
  unfold Rim.layer1
  rw [List.all_eq_true]
  intro d hd
  rw [pF] at hd ⊢
  obtain ⟨⟨l1, l2⟩, ne, n1, n2⟩ := X.F1 d hd
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
  by_cases s : Rim.seen F d.2.1 d.1 = true
  · exact .inl s
  right
  obtain ⟨e, he, -, j⟩ := X.find l1 l2 (code_mem hd) (fun j => s (seen_iff'.mpr j))
  have hv : (d.2.1 / 2 = e.1.1 / 2 ∧ d.1 / 2 = e.1.2 / 2) ∨ (d.2.1 / 2 = e.1.2 / 2 ∧ d.1 / 2 = e.1.1 / 2) := by
    rcases j with ⟨a, b⟩ | ⟨a, b⟩
    · left; rw [a, b]; exact ⟨rfl, rfl⟩
    · right; rw [a, b, anti_div, anti_div]; exact ⟨rfl, rfl⟩
  rcases L1 e he with b | b | t
  · rcases hv with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact .inr (.inl (cl _ (by rw [a1]; exact b)))
    · exact .inl (cl _ (by rw [a2]; exact b))
  · rcases hv with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact .inl (cl _ (by rw [a2]; exact b))
    · exact .inr (.inl (cl _ (by rw [a1]; exact b)))
  · refine .inr (.inr (List.all_eq_true.mpr fun f hf => ?_))
    obtain ⟨i, hi, hw, hP⟩ := hc f hf
    have o := X.one he hw hP (t i hi)
    rw [Bool.or_eq_true, Bool.or_eq_true]
    rcases j with ⟨a, b⟩ | ⟨a, b⟩
    · right; left; rw [a, b]; exact o
    · right; right; rw [a, b, anti_anti, anti_anti]; exact o

/-! ### (R2), (R3) -/
theorem Rm.two {B : Bk} {a v b : ℕ} (la : a < 64) (lv : v < 64) (lb : b < 64) (ma : code a v ∈ codes F) (mb : code v b ∈ codes F) {e e' : Ri} (he : e ∈ li) (he' : e' ∈ li) (ke : code v a = rcd e) (ke' : code b v = rcd e')
    (t : Two B (h0 * 16384 + (8192 - z)) nq T Z Q P V Wr v a b e e') : Rim.joined F a b = true ∨ Rim.two1 [B] R F a v b = true := by
  obtain ⟨na, a1, v1⟩ := X.dart la lv ma
  obtain ⟨nb, -, b1⟩ := X.dart lv lb mb
  have s1 := X.side he ke v1 a1
  have s3 := X.side he' ke' b1 v1
  have p1 := X.pm he (x := a) (y := v) (by rw [← ke, ← code_swap la lv na, key_xor])
  have p2 := X.pm he' (x := v) (y := b) (by rw [← ke', ← code_swap lv lb nb, key_xor])
  have half {x y : ℕ} (lx : x < 64) (ly : y < 64) (h : dg Z (code x y) ≠ 0) : x / 2 ≠ y / 2 := fun c => h (X.H.same _ (code_lt lx ly) (half_code _ _ lx ly c))
  unfold Rim.joined
  rw [Bool.or_eq_true, Bool.or_eq_true]
  unfold Two at t
  rcases t with t | ⟨t0, t⟩ | ⟨tT, tZ, t⟩
  · exact .inl (.inl (seen_iff'.mpr (by rw [← X.c5]; exact X.lnT.ne.mp t)))
  · have nin : code a b ∉ codes F ++ li.map rcd := fun j => (X.lnZ.ne.mpr (by rw [X.cs]; exact j)) t0
    rcases t with t | t
    · left; right
      have ne := half la (anti_lt lb) t
      have m := X.lnZ.ne.mp t
      rw [X.cs] at m
      rcases List.mem_append.mp m with m | m
      · exact .inl (seen_iff'.mpr m)
      · obtain ⟨f, hf, k⟩ := List.mem_map.mp m
        have := X.opT f hf
        rw [k, code_swap la (anti_lt lb) ne] at this
        exact .inr (seen_iff'.mpr this)
    · right
      have u : Rim.seen F b a = false := by
        rw [Bool.eq_false_iff]
        intro j
        have j := seen_iff'.mp j
        have := X.op _ (List.mem_append_left _ j)
        rw [code_swap lb la (X.dart lb la j).1] at this
        exact nin this
      have f1 := X.free (w1 := Rr.wt V (a / 2)) (w2 := Rr.wt V (b / 2))
      unfold Rim.two1
      rw [s1, s3, X.none la lb nin, p1, p2, u, cond_false, X.wt a1, X.wt b1, X.rc a1, X.rc b1, X.rc v1, ← f1]
      exact t (by push_cast; ring)
  · right
    have ne := half la lb tZ
    have m := X.lnZ.ne.mp tZ
    rw [X.cs] at m
    have m := (List.mem_append.mp m).resolve_left fun j => (X.lnT.ne.mpr (by rw [X.c5]; exact j)) tT
    obtain ⟨f, hf, k⟩ := List.mem_map.mp m
    have u : Rim.seen F b a = true := by
      have := X.opT f hf
      rw [k, code_swap la lb ne] at this
      exact seen_iff'.mpr this
    obtain ⟨-, l1, l2, -⟩ := X.li_lt f hf
    have dZ : Nat.land (dg Z (code a b)) 268435455 = f.2.1 := by
      have := X.lnZ.val (e := sZ f) (List.mem_append_right _ (List.mem_map_of_mem hf))
      rw [← k, show rcd f = (sZ f).1 from rfl, this, mask28]; show (268435456 + f.2.1) % 268435456 = _; omega
    have dQ : Nat.land (dg Q (code a b)) 268435455 = f.2.2.1 := by
      have := X.lnQ.val (e := sQ f) (List.mem_append_right _ (List.mem_map_of_mem hf))
      rw [← k, show rcd f = (sQ f).1 from rfl, this, mask28]; show (268435456 + f.2.2.1) % 268435456 = _; omega
    have dP : dg P (code a b) = f.2.2.2 := by rw [← k]; exact X.lnP f hf
    rw [dZ, dQ, dP] at t
    unfold Rim.two1
    rw [s1, s3, X.side hf k.symm a1 b1, p1, p2, u, cond_true, X.pm hf (by rw [k]), X.rc a1, X.rc b1, X.rc v1]
    exact t (by push_cast; ring)
theorem Rm.rims {d : ℕ × ℕ} (hd : d ∈ Rim.rims F) : (d.1 < 64 ∧ d.2 < 64) ∧ code d.1 d.2 ∈ codes F ∧ code d.2 d.1 ∉ codes F := by
  obtain ⟨m, u⟩ := List.mem_filter.mp hd
  have u : code d.2 d.1 ∉ codes F := fun j => by rw [seen_iff'.mpr j] at u; exact absurd u (by decide)
  obtain ⟨c, hc, m⟩ := List.mem_flatMap.mp m
  obtain ⟨⟨l1, l2⟩, ne, -⟩ := X.F1 c hc
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨⟨l1, l2⟩, code_mem hc, u⟩
  · rw [List.mem_singleton] at m
    subst m
    refine ⟨⟨anti_lt l2, anti_lt l1⟩, ?_, u⟩
    show code (anti c.2.1) (anti c.1) ∈ _
    rw [code_anti ne]; exact code_mem hc
theorem Rm.layer2 {p : Pat} (pF : p.faces = F) {B : Bk} {w : ℕ} (L2 : ∀ e ∈ li, Side2 B (h0 * 16384 + (8192 - z)) nq T Z Q P V Wr w e.1.1 e.1.2 e li ∧ Side2 B (h0 * 16384 + (8192 - z)) nq T Z Q P V Wr w (anti e.1.2) (anti e.1.1) e li)
    (wd : ∀ a, bit w (a / 2) = true → Rim.wide R p a = true) : Rim.layer2 [B] R p = true := by
  unfold Rim.layer2
  rw [List.all_eq_true]
  intro d hd
  rw [pF] at hd ⊢
  obtain ⟨⟨la, lv⟩, m, u⟩ := X.rims hd
  obtain ⟨e, he, ke, j⟩ := X.find la lv m u
  have S : Side2 B (h0 * 16384 + (8192 - z)) nq T Z Q P V Wr w d.2 d.1 e li := by
    rcases j with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]; exact (L2 e he).1
    · rw [a, b]; exact (L2 e he).2
  rw [Bool.or_eq_true, Bool.or_eq_true]
  rcases S with o | o | S
  · exact .inl (beq_iff.mpr (by rw [mask1]; exact o))
  · exact .inr (.inl (wd _ o))
  · refine .inr (.inr (List.all_eq_true.mpr fun q hq => ?_))
    rw [Bool.or_eq_true, Bool.or_eq_true]
    by_cases eq : q.1 = d.2
    · right
      obtain ⟨⟨-, lb⟩, m', u'⟩ := X.rims hq
      rw [eq] at m' u'
      obtain ⟨e', he', ke', j'⟩ := X.find lv lb m' u'
      have two : Two B (h0 * 16384 + (8192 - z)) nq T Z Q P V Wr d.2 d.1 q.2 e e' := by
        rcases j' with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a]; exact (S e' he').1 b.symm
        · rw [a]; exact (S e' he').2 (by rw [b, anti_anti])
      exact X.two la lv lb m m' he he' ke ke' two
    · left
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      exact fun j => eq (beq_iff.mp j)
end
end Lines.Forbid.G.Rr
end
#print axioms Lines.Forbid.G.Rr.Rm.layer1
#print axioms Lines.Forbid.G.Rr.Rm.layer2
#print axioms Lines.Forbid.G.Rr.rimT_ok
#print axioms Lines.Forbid.G.Rr.paid_ok
#print axioms Lines.Forbid.G.Rr.total2_pos
#print axioms Lines.Forbid.G.Rr.Rm.side
#print axioms Lines.Forbid.G.Rr.Rm.none
