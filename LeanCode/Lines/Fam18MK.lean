module
public import Lines.GenEndK
public import Lines.CertPairTreeK

/-! # The test of the complete maps with numbers only, Init only

`disAll N n l i`: the darts of every map of the list `l` are different. The kernel uses the last 64 bits of a number as its address in the tables, and these bits are equal for all maps of a register and for all sets of darts of a map;
so the sets `M` of `dis2` count in their last 64 bits, and every map is used only as `v >>> 64`, where the last bits of `v` are the number of the map. -/

@[expose] public noncomputable section
namespace Lines.Gen
open Lines.Pair
open Tammes.FaceK (force and2)
/-- the numbers of the list are different and not in the set `M`; the last 64 bits of `M` count -/
def dis2 (l : List Nat) (M : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun c _ ih M => and2 (Nat.beq (Nat.land (Nat.shiftRight M (Nat.add c 64)) 1) 0) (force (Nat.add (Nat.lor M (Nat.shiftLeft 1 (Nat.add c 64))) 1) ih)) l M
/-- the darts of the map `w` and of its antipodal half, as numbers -/
def codeL (N n w : Nat) : List Nat :=
  ((decQ (2 * n - 2) w).flatMap fun t => [64 * (t.1 % N) + t.2.1 % N, 64 * (t.2.1 % N) + t.2.2 % N, 64 * (t.2.2 % N) + t.1 % N]) ++
    (decQ (2 * n - 2) w).flatMap fun t => [64 * tauN n (t.2.1 % N) + tauN n (t.1 % N), 64 * tauN n (t.1 % N) + tauN n (t.2.2 % N), 64 * tauN n (t.2.2 % N) + tauN n (t.2.1 % N)]
/-- the test of the maps of a list, `i`: number of the first one -/
def disAll (N n : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | w :: l, i => and2 (force (Nat.add (Nat.shiftLeft w 64) (Nat.mod i 1048576)) fun v => dis2 (codeL N n (Nat.shiftRight v 64)) (Nat.mul (Nat.mod i 1048576) 65536)) (force (Nat.add i 1) (disAll N n l))

/-! The maps of a batch are in the register: `I` holds the places, 12 bits each, so there is one comparison for each map. (A search through the register compares numbers with equal last 64 bits, all in one place of the table of the kernel.) -/

/-- entry `i` of a list, 0 behind the end -/
def nth (l : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih i => Nat.rec (motive := fun _ => Nat) a (fun j _ => ih j) i) l i
/-- the numbers `f 0 … f (m - 1)` are not 0 and are the entries `I` of the list -/
def memT (l : List Nat) (I : Nat) (f : Nat → Nat) (m : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => and2 (and2 (Nat.ble 1 (f k)) (Nat.beq (nth l (Nat.land (Nat.shiftRight I (Nat.mul 12 k)) 4095)) (f k))) ih) m
theorem and2T : ∀ {a b : Bool}, and2 a b = true → a = true ∧ b = true := by decide
theorem nth_mem : ∀ (l : List Nat) (i : Nat), nth l i ≠ 0 → nth l i ∈ l
  | [], _, h => absurd rfl h
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: l, i + 1, h => List.mem_cons_of_mem _ (nth_mem l i h)
theorem mem_ok {l : List Nat} (I : Nat) {f : Nat → Nat} : ∀ {m : Nat}, memT l I f m = true → ∀ k, k < m → f k ∈ l
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, t, k, h => by
    obtain ⟨t1, t2⟩ := and2T t
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact mem_ok I t2 k h
    · subst h
      obtain ⟨a, b⟩ := and2T t1
      have a := Nat.le_of_ble_eq_true a
      have b := Nat.eq_of_beq_eq_true b
      rw [← b]; exact nth_mem _ _ (by rw [b]; omega)
end Lines.Gen
end
