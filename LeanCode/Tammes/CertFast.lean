module

public import Tammes.CertBoxK

/-! # Faster checks of the packed tables, Init only

The same statements as `small`, `tbOK`, `dbOK`, `dilOK`, but with natural numbers only (one operation of `Int` costs the kernel as much as 20 to 40 operations of `Nat`), and the levels are joined in a balanced way (with one level after the other every partial number stays in memory). The old checks stay as the
specification; the theorems at the end say that the new ones imply them. -/

@[expose] public noncomputable section
namespace Tammes.CertK
open FaceK (force forceI and2)
set_option linter.unusedVariables false

/-- the field `c` of the node `i` as it is stored: the entry plus `2 ^ 38` -/
def raw (r i c : Nat) : Nat := Nat.land (Nat.shiftRight r (Nat.mul 40 (Nat.add 1 (Nat.add (Nat.mul 21 i) c)))) 1099511627775
def upN (c r i : Nat) : Nat := Nat.sub (raw r i (Nat.add 5 c)) 274877644800
def lwN (c r i : Nat) : Nat := Nat.sub 274878169088 (raw r i (Nat.add 5 c))
/-- the first `2 ^ d` rows as in `levs` -/
def levF (w : Nat) (h : Nat → Nat) (d : Nat) : List Nat → Nat :=
  Nat.rec (motive := fun _ => List Nat → Nat) (fun l => List.rec (motive := fun _ => Nat) 0 (fun r _ _ => h r) l)
    (fun d ih l => Nat.add (ih l) (Nat.mul (Nat.pow w (Nat.pow 2 d)) (ih (List.drop (Nat.pow 2 d) l)))) d
def pkF (lv : (Nat → Nat) → Nat) (n d : Nat) (l : List Nat) (P : Pk) : Bool :=
  and2 (Nat.ble (List.length l) (Nat.pow 2 d)) (force (Nat.pow 4294967296 (lanes n)) fun w =>
    and2 (Nat.beq (levF w (fun r => lv (lwN 1 r)) d l) P.AL) (and2 (Nat.beq (levF w (fun r => lv (upN 2 r)) d l) P.XU)
      (and2 (Nat.beq (levF w (fun r => lv (lwN 3 r)) d l) P.XL) (and2 (Nat.beq (levF w (fun r => lv (upN 4 r)) d l) P.NU) (Nat.beq (levF w (fun r => lv (upN 6 r)) d l) P.QU)))))
def oneF (n d : Nat) (l : List Nat) (o : Nat) : Bool :=
  and2 (Nat.ble (List.length l) (Nat.pow 2 d)) (force (Nat.pow 4294967296 (lanes n)) fun w => force (lev0 n fun _ => 1) fun a => Nat.beq (levF w (fun _ => a) d l) o)
def dkF (lv : (Nat → Nat) → Nat) (n d : Nat) (l : List Nat) (P : Dk) : Bool :=
  and2 (Nat.ble (List.length l) (Nat.pow 2 d)) (force (Nat.pow 4294967296 (lanes n)) fun w =>
    and2 (Nat.beq (levF w (fun r => lv (upN 2 r)) d l) P.U) (Nat.beq (levF w (fun r => lv (lwN 3 r)) d l) P.L))
def smallF (n : Nat) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun r _ ih => and2 (FaceK.all n fun i => FaceK.all 8 fun c => force (raw r i (Nat.add 5 c)) fun f =>
    and2 (Nat.ble 274877644801 f) (Nat.ble f 274878169087)) ih) l
def dilCkF (n r U L j : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) true (and2 (Nat.ble (raw r j 7) U) (Nat.ble L (raw r j 8))) (Nat.blt j n)
def dilNodeF (n p r q d i : Nat) : Bool :=
  force (raw d i 7) fun U => force (raw d i 8) fun L => force (Nat.sub i 1) fun a => force (Nat.succ i) fun b =>
  let f := fun j => and2 (dilCkF n p U L j) (and2 (dilCkF n r U L j) (dilCkF n q U L j))
  and2 (f a) (and2 (f i) (f b))
def dilF (n : Nat) : Nat → List Nat → List Nat → Bool
  | p, r :: l, d :: D => and2 (FaceK.all n fun i => dilNodeF n p r (l.headD r) d i) (dilF n r l D)
  | _, [], [] => true
  | _, _, _ => false

/-! ### They imply the old checks -/
theorem fast_force {α : Type} (e : Nat) (f : Nat → α) : force e f = f e := by cases e <;> rfl
theorem fast_forceI {α : Type} (e : Int) (f : Int → α) : forceI e f = f e := by
  cases e with
  | ofNat n => exact fast_force n fun n => f (Int.ofNat n)
  | negSucc n => exact fast_force n fun n => f (Int.negSucc n)
theorem fast_and {a b : Bool} : and2 a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [and2]
theorem nd_raw (r i c : Nat) : FaceK.nd r i c = (raw r i c : Int) - 274877906944 := rfl
theorem upN_eq : upN = up := by
  funext c r i
  show raw r i (5 + c) - 274877644800 = Int.toNat (262144 + FaceK.nd r i (5 + c))
  rw [nd_raw]; omega
theorem lwN_eq : lwN = lw := by
  funext c r i
  show 274878169088 - raw r i (5 + c) = Int.toNat (262144 - FaceK.nd r i (5 + c))
  rw [nd_raw]; omega

theorem levs_append (w : Nat) (h : Nat → Nat) : ∀ a b : List Nat, levs w h (a ++ b) = levs w h a + w ^ a.length * levs w h b
  | [], b => by show levs w h b = 0 + w ^ 0 * levs w h b; simp
  | r :: a, b => by
    show h r + w * levs w h (a ++ b) = h r + w * levs w h a + w ^ (a.length + 1) * levs w h b
    rw [levs_append w h a b, Nat.mul_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm w, ← Nat.mul_assoc _ w, Nat.add_assoc, Nat.mul_assoc]
theorem levF_eq (w : Nat) (h : Nat → Nat) : ∀ (d : Nat) (l : List Nat), levF w h d l = levs w h (l.take (2 ^ d))
  | 0, [] => rfl
  | 0, r :: l => by show h r = h r + w * 0; simp
  | d + 1, l => by
    show levF w h d l + w ^ (2 ^ d) * levF w h d (l.drop (2 ^ d)) = _
    rw [levF_eq w h d, levF_eq w h d]
    have e : l.take (2 ^ (d + 1)) = l.take (2 ^ d) ++ (l.drop (2 ^ d)).take (2 ^ d) := by rw [Nat.pow_succ, Nat.mul_two, List.take_add]
    rw [e, levs_append]
    by_cases c : 2 ^ d ≤ l.length
    · rw [List.length_take, Nat.min_eq_left c]
    · rw [List.drop_eq_nil_of_le (by omega)]; simp [levs]
theorem levF_all {w : Nat} {h : Nat → Nat} {d : Nat} {l : List Nat} (c : Nat.ble l.length (Nat.pow 2 d) = true) : levF w h d l = levs w h l := by
  rw [levF_eq, List.take_of_length_le (show l.length ≤ 2 ^ d from Nat.le_of_ble_eq_true c)]

theorem pkF_sound {lv : (Nat → Nat) → Nat} {n d : Nat} {l : List Nat} {P : Pk} (h : pkF lv n d l P = true) : eqP (pkOf lv (Nat.pow 4294967296 (lanes n)) l) P = true := by
  unfold pkF at h
  rw [fast_force, fast_and] at h
  obtain ⟨c, h⟩ := h
  simp only [levF_all c, upN_eq, lwN_eq] at h
  exact h
theorem dkF_sound {lv : (Nat → Nat) → Nat} {n d : Nat} {l : List Nat} {P : Dk} (h : dkF lv n d l P = true) : eqD (dkOf lv (Nat.pow 4294967296 (lanes n)) l) P = true := by
  unfold dkF at h
  rw [fast_force, fast_and] at h
  obtain ⟨c, h⟩ := h
  simp only [levF_all c, upN_eq, lwN_eq] at h
  exact h
theorem tbF_sound {n d : Nat} {l : List Nat} {T : Tb} (a : pkF (lev0 n) n d l T.a = true) (b : pkF (lev1 n) n d l T.b = true) (c : pkF (lev2 n) n d l T.c = true)
    (o : oneF n d l T.one = true) : tbOK n l T = true := by
  unfold oneF at o
  rw [fast_force, fast_force, fast_and] at o
  obtain ⟨e, o⟩ := o
  rw [levF_all e] at o
  have t : tbOf n l = ⟨pkOf (lev0 n) (Nat.pow 4294967296 (lanes n)) l, pkOf (lev1 n) (Nat.pow 4294967296 (lanes n)) l, pkOf (lev2 n) (Nat.pow 4294967296 (lanes n)) l,
    levs (Nat.pow 4294967296 (lanes n)) (fun _ => lev0 n fun _ => 1) l⟩ := fast_force _ _
  unfold tbOK
  rw [t]
  exact fast_and.mpr ⟨pkF_sound a, fast_and.mpr ⟨pkF_sound b, fast_and.mpr ⟨pkF_sound c, o⟩⟩⟩
theorem dbF_sound {n d : Nat} {l : List Nat} {D : Db} (a : dkF (lev0 n) n d l D.a = true) (b : dkF (lev1 n) n d l D.b = true) (c : dkF (lev2 n) n d l D.c = true) : dbOK n l D = true := by
  have t : dbOf n l = ⟨dkOf (lev0 n) (Nat.pow 4294967296 (lanes n)) l, dkOf (lev1 n) (Nat.pow 4294967296 (lanes n)) l, dkOf (lev2 n) (Nat.pow 4294967296 (lanes n)) l⟩ := fast_force _ _
  unfold dbOK
  rw [t]
  exact fast_and.mpr ⟨dkF_sound a, fast_and.mpr ⟨dkF_sound b, dkF_sound c⟩⟩

theorem all_mono {f g : Nat → Bool} (h : ∀ i, f i = true → g i = true) : ∀ n, FaceK.all n f = true → FaceK.all n g = true
  | 0, _ => rfl
  | n + 1, k => by
    have k : and2 (f n) (FaceK.all n f) = true := k
    obtain ⟨a, b⟩ := fast_and.mp k
    exact fast_and.mpr ⟨h n a, all_mono h n b⟩
theorem smallF_sound {n : Nat} : ∀ {l : List Nat}, smallF n l = true → small n l = true
  | [], _ => rfl
  | r :: l, h => by
    obtain ⟨a, b⟩ := fast_and.mp h
    refine fast_and.mpr ⟨all_mono (fun i => all_mono (fun c k => ?_) 8) n a, smallF_sound b⟩
    rw [fast_force, fast_and] at k
    obtain ⟨u, v⟩ := k
    have u := Nat.le_of_ble_eq_true u
    have v := Nat.le_of_ble_eq_true v
    show Nat.ble (Int.natAbs (FaceK.nd r i (5 + c))) 262143 = true
    rw [nd_raw]
    have u : 274877644801 ≤ raw r i (5 + c) := u
    have v : raw r i (5 + c) ≤ 274878169087 := v
    exact Nat.ble_eq_true_of_le (by omega)
theorem leI_raw {a b : Nat} (h : Nat.ble a b = true) : FaceK.leI ((a : Int) - 274877906944) ((b : Int) - 274877906944) = true := by
  have h := Nat.le_of_ble_eq_true h
  have e : Int.sub ((b : Int) - 274877906944) ((a : Int) - 274877906944) = Int.ofNat (b - a) := by
    show ((b : Int) - 274877906944) - ((a : Int) - 274877906944) = ((b - a : Nat) : Int); omega
  unfold FaceK.leI; rw [e]
theorem dilCkF_sound {n r U L j : Nat} (h : dilCkF n r U L j = true) : dilCk n r ((U : Int) - 274877906944) ((L : Int) - 274877906944) j = true := by
  unfold dilCkF at h; unfold dilCk
  cases c : Nat.blt j n with
  | false => rfl
  | true =>
    rw [c] at h
    obtain ⟨a, b⟩ := fast_and.mp h
    rw [nd_raw, nd_raw]
    exact fast_and.mpr ⟨leI_raw a, leI_raw b⟩
theorem dilNodeF_sound {n p r q d i : Nat} (h : dilNodeF n p r q d i = true) : dilNode n p r q d i = true := by
  unfold dilNodeF at h; unfold dilNode
  simp only [fast_force, fast_and] at h
  simp only [fast_forceI, fast_and, nd_raw d]
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := h
  exact ⟨⟨dilCkF_sound a1, dilCkF_sound a2, dilCkF_sound a3⟩, ⟨dilCkF_sound b1, dilCkF_sound b2, dilCkF_sound b3⟩, dilCkF_sound c1, dilCkF_sound c2, dilCkF_sound c3⟩
theorem dilF_sound {n : Nat} : ∀ {l D : List Nat} {p : Nat}, dilF n p l D = true → dilOK n p l D = true
  | [], [], p, _ => by simp [dilOK]
  | [], _ :: _, p, h => by simp [dilF] at h
  | _ :: _, [], p, h => by simp [dilF] at h
  | r :: l, d :: D, p, h => by
    unfold dilF at h; unfold dilOK
    obtain ⟨a, b⟩ := fast_and.mp h
    exact fast_and.mpr ⟨all_mono (fun i => dilNodeF_sound) n a, dilF_sound b⟩
end Tammes.CertK
end
