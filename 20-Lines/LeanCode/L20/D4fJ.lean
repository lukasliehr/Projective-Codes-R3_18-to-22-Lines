import L20.S4f0
import L20.S4f1
import L20.S4f2
import L20.S4f3
import L20.S4f4
import L20.S4f5
import L20.S4f6
import L20.S4f7
import L20.S4f8
import L20.S4ft
import Lines.FamPartK

/-! # 20 lines, family 4f: 30 of 55 root stars are finished, from 10 batches, Init only

`Tabs`: the small maps of the batches do not occur. `Maps`: the complete maps of the batches are allowed. -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L20.D4f
open Lines.Gen
structure Tabs (No : Nat → Prop) : Prop where
  t0 : S4f0.Tab No
  t1 : S4f1.Tab No
  t2 : S4f2.Tab No
  t3 : S4f3.Tab No
  t4 : S4f4.Tab No
  t5 : S4f5.Tab No
  t6 : S4f6.Tab No
  t7 : S4f7.Tab No
  t8 : S4f8.Tab No
  tt : S4ft.Tab No
structure Maps (Ok : Nat → Prop) : Prop where
  q : Fast
  m0 : S4f0.Mp Ok
  m1 : S4f1.Mp Ok
  m2 : S4f2.Mp Ok
  m3 : S4f3.Mp Ok
  m4 : S4f4.Mp Ok
  m5 : S4f5.Mp Ok
  m6 : S4f6.Mp Ok
  m7 : S4f7.Mp Ok
  m8 : S4f8.Mp Ok
  mt : S4ft.Mp Ok
variable {No Ok : Nat → Prop}
theorem i0 (t : Tabs No) (m : Maps Ok) : S4f0.Im F No Ok := ⟨m.q, trivial⟩
theorem i1 (t : Tabs No) (m : Maps Ok) : S4f1.Im F No Ok := ⟨m.q, S4f0.s31 t.t0 m.m0 (i0 t m), S4f0.s32 t.t0 m.m0 (i0 t m), S4f0.s8 t.t0 m.m0 (i0 t m), S4f0.s9 t.t0 m.m0 (i0 t m), S4f0.s13 t.t0 m.m0 (i0 t m), S4f0.s15 t.t0 m.m0 (i0 t m), S4f0.s30 t.t0 m.m0 (i0 t m), S4f0.s26 t.t0 m.m0 (i0 t m), trivial⟩
theorem i2 (t : Tabs No) (m : Maps Ok) : S4f2.Im F No Ok := ⟨m.q, trivial⟩
theorem i3 (t : Tabs No) (m : Maps Ok) : S4f3.Im F No Ok := ⟨m.q, S4f2.s25 t.t2 m.m2 (i2 t m), S4f2.s18 t.t2 m.m2 (i2 t m), S4f2.s24 t.t2 m.m2 (i2 t m), S4f2.s15 t.t2 m.m2 (i2 t m), S4f2.s16 t.t2 m.m2 (i2 t m), S4f2.s17 t.t2 m.m2 (i2 t m), S4f2.s14 t.t2 m.m2 (i2 t m), S4f2.s4 t.t2 m.m2 (i2 t m), S4f2.s19 t.t2 m.m2 (i2 t m), S4f2.s1 t.t2 m.m2 (i2 t m), S4f2.s0 t.t2 m.m2 (i2 t m), S4f2.s5 t.t2 m.m2 (i2 t m), trivial⟩
theorem i4 (t : Tabs No) (m : Maps Ok) : S4f4.Im F No Ok := ⟨m.q, S4f3.s24 t.t3 m.m3 (i3 t m), S4f3.s25 t.t3 m.m3 (i3 t m), S4f3.s22 t.t3 m.m3 (i3 t m), S4f3.s11 t.t3 m.m3 (i3 t m), S4f3.s8 t.t3 m.m3 (i3 t m), S4f3.s19 t.t3 m.m3 (i3 t m), S4f3.s23 t.t3 m.m3 (i3 t m), S4f3.s17 t.t3 m.m3 (i3 t m), S4f3.s9 t.t3 m.m3 (i3 t m), S4f3.s13 t.t3 m.m3 (i3 t m), S4f3.s21 t.t3 m.m3 (i3 t m), S4f3.s20 t.t3 m.m3 (i3 t m), S4f2.s14 t.t2 m.m2 (i2 t m), S4f3.s4 t.t3 m.m3 (i3 t m), S4f2.s0 t.t2 m.m2 (i2 t m), S4f3.s5 t.t3 m.m3 (i3 t m), S4f3.s6 t.t3 m.m3 (i3 t m), S4f3.s0 t.t3 m.m3 (i3 t m), trivial⟩
theorem i5 (t : Tabs No) (m : Maps Ok) : S4f5.Im F No Ok := ⟨m.q, S4f4.s25 t.t4 m.m4 (i4 t m), S4f4.s17 t.t4 m.m4 (i4 t m), S4f4.s20 t.t4 m.m4 (i4 t m), S4f4.s22 t.t4 m.m4 (i4 t m), S4f4.s23 t.t4 m.m4 (i4 t m), S4f4.s24 t.t4 m.m4 (i4 t m), S4f3.s11 t.t3 m.m3 (i3 t m), S4f3.s13 t.t3 m.m3 (i3 t m), S4f3.s14 t.t3 m.m3 (i3 t m), S4f3.s17 t.t3 m.m3 (i3 t m), S4f3.s22 t.t3 m.m3 (i3 t m), S4f4.s16 t.t4 m.m4 (i4 t m), S4f4.s5 t.t4 m.m4 (i4 t m), S4f4.s15 t.t4 m.m4 (i4 t m), S4f4.s21 t.t4 m.m4 (i4 t m), S4f3.s21 t.t3 m.m3 (i3 t m), S4f2.s21 t.t2 m.m2 (i2 t m), S4f2.s14 t.t2 m.m2 (i2 t m), S4f4.s2 t.t4 m.m4 (i4 t m), S4f3.s3 t.t3 m.m3 (i3 t m), S4f2.s0 t.t2 m.m2 (i2 t m), S4f3.s4 t.t3 m.m3 (i3 t m), S4f4.s3 t.t4 m.m4 (i4 t m), S4f3.s25 t.t3 m.m3 (i3 t m), S4f3.s19 t.t3 m.m3 (i3 t m), S4f3.s9 t.t3 m.m3 (i3 t m), S4f2.s17 t.t2 m.m2 (i2 t m), S4f2.s1 t.t2 m.m2 (i2 t m), trivial⟩
theorem i6 (t : Tabs No) (m : Maps Ok) : S4f6.Im F No Ok := ⟨m.q, S4f5.s24 t.t5 m.m5 (i5 t m), S4f5.s9 t.t5 m.m5 (i5 t m), S4f5.s16 t.t5 m.m5 (i5 t m), S4f5.s22 t.t5 m.m5 (i5 t m), S4f2.s0 t.t2 m.m2 (i2 t m), S4f2.s1 t.t2 m.m2 (i2 t m), S4f2.s14 t.t2 m.m2 (i2 t m), S4f3.s4 t.t3 m.m3 (i3 t m), S4f3.s5 t.t3 m.m3 (i3 t m), S4f5.s7 t.t5 m.m5 (i5 t m), S4f5.s13 t.t5 m.m5 (i5 t m), S4f5.s11 t.t5 m.m5 (i5 t m), S4f5.s21 t.t5 m.m5 (i5 t m), S4f3.s3 t.t3 m.m3 (i3 t m), S4f5.s14 t.t5 m.m5 (i5 t m), S4f5.s17 t.t5 m.m5 (i5 t m), S4f5.s6 t.t5 m.m5 (i5 t m), S4f2.s21 t.t2 m.m2 (i2 t m), S4f4.s16 t.t4 m.m4 (i4 t m), S4f4.s6 t.t4 m.m4 (i4 t m), S4f4.s15 t.t4 m.m4 (i4 t m), S4f3.s22 t.t3 m.m3 (i3 t m), S4f4.s21 t.t4 m.m4 (i4 t m), S4f2.s24 t.t2 m.m2 (i2 t m), S4f3.s21 t.t3 m.m3 (i3 t m), S4f3.s18 t.t3 m.m3 (i3 t m), S4f4.s5 t.t4 m.m4 (i4 t m), trivial⟩
theorem i7 (t : Tabs No) (m : Maps Ok) : S4f7.Im F No Ok := ⟨m.q, S4f6.s24 t.t6 m.m6 (i6 t m), S4f6.s25 t.t6 m.m6 (i6 t m), S4f6.s22 t.t6 m.m6 (i6 t m), S4f6.s23 t.t6 m.m6 (i6 t m), S4f6.s7 t.t6 m.m6 (i6 t m), S4f6.s16 t.t6 m.m6 (i6 t m), S4f6.s21 t.t6 m.m6 (i6 t m), S4f5.s7 t.t5 m.m5 (i5 t m), S4f6.s5 t.t6 m.m6 (i6 t m), S4f4.s16 t.t4 m.m4 (i4 t m), S4f3.s22 t.t3 m.m3 (i3 t m), S4f6.s4 t.t6 m.m6 (i6 t m), S4f6.s9 t.t6 m.m6 (i6 t m), S4f6.s14 t.t6 m.m6 (i6 t m), S4f4.s10 t.t4 m.m4 (i4 t m), S4f6.s12 t.t6 m.m6 (i6 t m), S4f6.s6 t.t6 m.m6 (i6 t m), S4f6.s11 t.t6 m.m6 (i6 t m), S4f5.s22 t.t5 m.m5 (i5 t m), S4f6.s1 t.t6 m.m6 (i6 t m), S4f4.s15 t.t4 m.m4 (i4 t m), S4f3.s18 t.t3 m.m3 (i3 t m), S4f3.s21 t.t3 m.m3 (i3 t m), S4f4.s6 t.t4 m.m4 (i4 t m), S4f6.s15 t.t6 m.m6 (i6 t m), S4f5.s17 t.t5 m.m5 (i5 t m), S4f6.s2 t.t6 m.m6 (i6 t m), S4f6.s8 t.t6 m.m6 (i6 t m), S4f5.s9 t.t5 m.m5 (i5 t m), S4f2.s8 t.t2 m.m2 (i2 t m), S4f5.s24 t.t5 m.m5 (i5 t m), S4f5.s21 t.t5 m.m5 (i5 t m), S4f5.s6 t.t5 m.m5 (i5 t m), S4f5.s19 t.t5 m.m5 (i5 t m), S4f5.s20 t.t5 m.m5 (i5 t m), trivial⟩
theorem i8 (t : Tabs No) (m : Maps Ok) : S4f8.Im F No Ok := ⟨m.q, S4f7.s23 t.t7 m.m7 (i7 t m), S4f7.s19 t.t7 m.m7 (i7 t m), S4f7.s17 t.t7 m.m7 (i7 t m), S4f7.s15 t.t7 m.m7 (i7 t m), S4f6.s5 t.t6 m.m6 (i6 t m), S4f6.s6 t.t6 m.m6 (i6 t m), S4f6.s4 t.t6 m.m6 (i6 t m), S4f7.s7 t.t7 m.m7 (i7 t m), S4f7.s21 t.t7 m.m7 (i7 t m), S4f7.s20 t.t7 m.m7 (i7 t m), S4f6.s19 t.t6 m.m6 (i6 t m), S4f6.s1 t.t6 m.m6 (i6 t m), S4f5.s6 t.t5 m.m5 (i5 t m), S4f4.s20 t.t4 m.m4 (i4 t m), S4f5.s21 t.t5 m.m5 (i5 t m), S4f6.s3 t.t6 m.m6 (i6 t m), S4f5.s17 t.t5 m.m5 (i5 t m), S4f6.s2 t.t6 m.m6 (i6 t m), S4f5.s7 t.t5 m.m5 (i5 t m), S4f7.s14 t.t7 m.m7 (i7 t m), S4f4.s6 t.t4 m.m4 (i4 t m), S4f5.s9 t.t5 m.m5 (i5 t m), S4f7.s18 t.t7 m.m7 (i7 t m), S4f4.s16 t.t4 m.m4 (i4 t m), S4f5.s20 t.t5 m.m5 (i5 t m), S4f5.s19 t.t5 m.m5 (i5 t m), S4f5.s22 t.t5 m.m5 (i5 t m), trivial⟩
theorem it (t : Tabs No) (m : Maps Ok) : S4ft.Im F No Ok := ⟨m.q, S4f0.s0 t.t0 m.m0 (i0 t m), S4f0.s1 t.t0 m.m0 (i0 t m), S4f0.s2 t.t0 m.m0 (i0 t m), S4f0.s3 t.t0 m.m0 (i0 t m), S4f0.s4 t.t0 m.m0 (i0 t m), S4f0.s5 t.t0 m.m0 (i0 t m), S4f0.s6 t.t0 m.m0 (i0 t m), S4f1.s13 t.t1 m.m1 (i1 t m), S4f8.s21 t.t8 m.m8 (i8 t m), trivial⟩
/-- the numbers of the finished root stars -/
def part : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 27, 46, 47, 48, 49, 50, 51, 52, 53, 54]
/-- **The root stars with the numbers `part` are finished** -/
theorem all (t : Tabs No) (m : Maps Ok) : PartD F No Ok Ws part := .cons rfl (S4ft.s0 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s1 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s2 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s3 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s4 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s5 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s6 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s7 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s8 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s9 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s10 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s11 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s12 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s13 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s14 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s15 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s16 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s18 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s19 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s20 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s23 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s17 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s21 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s22 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s24 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s25 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s26 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s27 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s28 t.tt m.mt (it t m)) <| .cons rfl (S4ft.s29 t.tt m.mt (it t m)) <| .nil
end L20.D4f
#print axioms L20.D4f.all
