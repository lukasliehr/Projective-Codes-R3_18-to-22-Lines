import L20.S4n0
import L20.S4n1
import L20.S4n2
import L20.S4n3
import L20.S4n4
import L20.S4n5
import L20.S4n6
import L20.S4n7
import L20.S4n8
import L20.S4n9
import L20.S4n10
import L20.S4n11
import L20.S4n12
import L20.S4n13
import L20.S4n14
import L20.S4n15
import L20.S4n16
import L20.S4n17
import L20.S4n18
import L20.S4n19
import L20.S4n20
import L20.S4n21
import L20.S4n22
import L20.S4n23
import L20.S4n24
import L20.S4n25
import L20.S4n26
import L20.S4n27
import L20.S4n28
import L20.S4n29
import L20.S4n30
import L20.S4n31
import L20.S4n32
import L20.S4n33
import L20.S4n34
import L20.S4n35
import L20.S4n36
import L20.S4n37
import L20.S4n38
import L20.S4n39
import L20.S4n40
import L20.S4n41
import L20.S4n42
import L20.S4n43
import L20.S4n44
import L20.S4n45
import L20.S4n46
import L20.S4n47
import L20.S4n48
import L20.S4n49
import L20.S4n50
import L20.S4n51
import L20.D4nL
import Lines.FamLevK

/-! # 20 lines, family 4n: all 108 root stars are finished, from 52 batches, Init only

`Tabs`: the small maps of the batches do not occur. `Maps`: the complete maps of the batches are allowed. -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace L20.D4n
open Lines.Gen
structure Tabs (No : Nat → Prop) : Prop where
  t0 : S4n0.Tab No
  t1 : S4n1.Tab No
  t2 : S4n2.Tab No
  t3 : S4n3.Tab No
  t4 : S4n4.Tab No
  t5 : S4n5.Tab No
  t6 : S4n6.Tab No
  t7 : S4n7.Tab No
  t8 : S4n8.Tab No
  t9 : S4n9.Tab No
  t10 : S4n10.Tab No
  t11 : S4n11.Tab No
  t12 : S4n12.Tab No
  t13 : S4n13.Tab No
  t14 : S4n14.Tab No
  t15 : S4n15.Tab No
  t16 : S4n16.Tab No
  t17 : S4n17.Tab No
  t18 : S4n18.Tab No
  t19 : S4n19.Tab No
  t20 : S4n20.Tab No
  t21 : S4n21.Tab No
  t22 : S4n22.Tab No
  t23 : S4n23.Tab No
  t24 : S4n24.Tab No
  t25 : S4n25.Tab No
  t26 : S4n26.Tab No
  t27 : S4n27.Tab No
  t28 : S4n28.Tab No
  t29 : S4n29.Tab No
  t30 : S4n30.Tab No
  t31 : S4n31.Tab No
  t32 : S4n32.Tab No
  t33 : S4n33.Tab No
  t34 : S4n34.Tab No
  t35 : S4n35.Tab No
  t36 : S4n36.Tab No
  t37 : S4n37.Tab No
  t38 : S4n38.Tab No
  t39 : S4n39.Tab No
  t40 : S4n40.Tab No
  t41 : S4n41.Tab No
  t42 : S4n42.Tab No
  t43 : S4n43.Tab No
  t44 : S4n44.Tab No
  t45 : S4n45.Tab No
  t46 : S4n46.Tab No
  t47 : S4n47.Tab No
  t48 : S4n48.Tab No
  t49 : S4n49.Tab No
  t50 : S4n50.Tab No
  t51 : S4n51.Tab No
structure Maps (Ok : Nat → Prop) : Prop where
  q : Fast
  m0 : S4n0.Mp Ok
  m1 : S4n1.Mp Ok
  m2 : S4n2.Mp Ok
  m3 : S4n3.Mp Ok
  m4 : S4n4.Mp Ok
  m5 : S4n5.Mp Ok
  m6 : S4n6.Mp Ok
  m7 : S4n7.Mp Ok
  m8 : S4n8.Mp Ok
  m9 : S4n9.Mp Ok
  m10 : S4n10.Mp Ok
  m11 : S4n11.Mp Ok
  m12 : S4n12.Mp Ok
  m13 : S4n13.Mp Ok
  m14 : S4n14.Mp Ok
  m15 : S4n15.Mp Ok
  m16 : S4n16.Mp Ok
  m17 : S4n17.Mp Ok
  m18 : S4n18.Mp Ok
  m19 : S4n19.Mp Ok
  m20 : S4n20.Mp Ok
  m21 : S4n21.Mp Ok
  m22 : S4n22.Mp Ok
  m23 : S4n23.Mp Ok
  m24 : S4n24.Mp Ok
  m25 : S4n25.Mp Ok
  m26 : S4n26.Mp Ok
  m27 : S4n27.Mp Ok
  m28 : S4n28.Mp Ok
  m29 : S4n29.Mp Ok
  m30 : S4n30.Mp Ok
  m31 : S4n31.Mp Ok
  m32 : S4n32.Mp Ok
  m33 : S4n33.Mp Ok
  m34 : S4n34.Mp Ok
  m35 : S4n35.Mp Ok
  m36 : S4n36.Mp Ok
  m37 : S4n37.Mp Ok
  m38 : S4n38.Mp Ok
  m39 : S4n39.Mp Ok
  m40 : S4n40.Mp Ok
  m41 : S4n41.Mp Ok
  m42 : S4n42.Mp Ok
  m43 : S4n43.Mp Ok
  m44 : S4n44.Mp Ok
  m45 : S4n45.Mp Ok
  m46 : S4n46.Mp Ok
  m47 : S4n47.Mp Ok
  m48 : S4n48.Mp Ok
  m49 : S4n49.Mp Ok
  m50 : S4n50.Mp Ok
  m51 : S4n51.Mp Ok
variable {No Ok : Nat → Prop}
theorem i0 (t : Tabs No) (m : Maps Ok) : S4n0.Im F No Ok := ⟨m.q, trivial⟩
theorem i1 (t : Tabs No) (m : Maps Ok) : S4n1.Im F No Ok := ⟨m.q, S4n0.s9 t.t0 m.m0 (i0 t m), S4n0.s23 t.t0 m.m0 (i0 t m), S4n0.s7 t.t0 m.m0 (i0 t m), S4n0.s6 t.t0 m.m0 (i0 t m), trivial⟩
theorem i2 (t : Tabs No) (m : Maps Ok) : S4n2.Im F No Ok := ⟨m.q, S4n1.s23 t.t1 m.m1 (i1 t m), S4n1.s24 t.t1 m.m1 (i1 t m), S4n1.s25 t.t1 m.m1 (i1 t m), S4n1.s21 t.t1 m.m1 (i1 t m), S4n1.s22 t.t1 m.m1 (i1 t m), trivial⟩
theorem i3 (t : Tabs No) (m : Maps Ok) : S4n3.Im F No Ok := ⟨m.q, S4n2.s23 t.t2 m.m2 (i2 t m), S4n2.s25 t.t2 m.m2 (i2 t m), S4n2.s22 t.t2 m.m2 (i2 t m), S4n1.s19 t.t1 m.m1 (i1 t m), trivial⟩
theorem i4 (t : Tabs No) (m : Maps Ok) : S4n4.Im F No Ok := ⟨m.q, S4n3.s25 t.t3 m.m3 (i3 t m), S4n3.s21 t.t3 m.m3 (i3 t m), S4n3.s18 t.t3 m.m3 (i3 t m), S4n3.s22 t.t3 m.m3 (i3 t m), trivial⟩
theorem i5 (t : Tabs No) (m : Maps Ok) : S4n5.Im F No Ok := ⟨m.q, S4n4.s25 t.t4 m.m4 (i4 t m), S4n4.s26 t.t4 m.m4 (i4 t m), S4n4.s23 t.t4 m.m4 (i4 t m), S4n4.s24 t.t4 m.m4 (i4 t m), S4n4.s18 t.t4 m.m4 (i4 t m), S4n4.s21 t.t4 m.m4 (i4 t m), S4n4.s22 t.t4 m.m4 (i4 t m), S4n4.s17 t.t4 m.m4 (i4 t m), S4n4.s15 t.t4 m.m4 (i4 t m), trivial⟩
theorem i6 (t : Tabs No) (m : Maps Ok) : S4n6.Im F No Ok := ⟨m.q, S4n5.s21 t.t5 m.m5 (i5 t m), S4n5.s14 t.t5 m.m5 (i5 t m), S4n5.s15 t.t5 m.m5 (i5 t m), S4n5.s16 t.t5 m.m5 (i5 t m), S4n5.s17 t.t5 m.m5 (i5 t m), S4n5.s19 t.t5 m.m5 (i5 t m), S4n5.s20 t.t5 m.m5 (i5 t m), S4n5.s10 t.t5 m.m5 (i5 t m), S4n5.s11 t.t5 m.m5 (i5 t m), S4n4.s16 t.t4 m.m4 (i4 t m), S4n3.s24 t.t3 m.m3 (i3 t m), S4n3.s25 t.t3 m.m3 (i3 t m), S4n4.s0 t.t4 m.m4 (i4 t m), S4n3.s21 t.t3 m.m3 (i3 t m), S4n3.s18 t.t3 m.m3 (i3 t m), S4n5.s9 t.t5 m.m5 (i5 t m), S4n3.s22 t.t3 m.m3 (i3 t m), S4n4.s15 t.t4 m.m4 (i4 t m), S4n1.s3 t.t1 m.m1 (i1 t m), S4n3.s23 t.t3 m.m3 (i3 t m), S4n3.s17 t.t3 m.m3 (i3 t m), trivial⟩
theorem i7 (t : Tabs No) (m : Maps Ok) : S4n7.Im F No Ok := ⟨m.q, S4n3.s22 t.t3 m.m3 (i3 t m), S4n6.s15 t.t6 m.m6 (i6 t m), S4n6.s20 t.t6 m.m6 (i6 t m), S4n6.s21 t.t6 m.m6 (i6 t m), S4n3.s16 t.t3 m.m3 (i3 t m), S4n1.s3 t.t1 m.m1 (i1 t m), S4n4.s15 t.t4 m.m4 (i4 t m), trivial⟩
theorem i8 (t : Tabs No) (m : Maps Ok) : S4n8.Im F No Ok := ⟨m.q, S4n7.s24 t.t7 m.m7 (i7 t m), S4n7.s25 t.t7 m.m7 (i7 t m), S4n7.s26 t.t7 m.m7 (i7 t m), S4n7.s27 t.t7 m.m7 (i7 t m), S4n7.s21 t.t7 m.m7 (i7 t m), S4n7.s23 t.t7 m.m7 (i7 t m), S4n1.s3 t.t1 m.m1 (i1 t m), S4n1.s19 t.t1 m.m1 (i1 t m), S4n4.s15 t.t4 m.m4 (i4 t m), trivial⟩
theorem i9 (t : Tabs No) (m : Maps Ok) : S4n9.Im F No Ok := ⟨m.q, S4n8.s21 t.t8 m.m8 (i8 t m), S4n8.s22 t.t8 m.m8 (i8 t m), S4n8.s17 t.t8 m.m8 (i8 t m), S4n8.s20 t.t8 m.m8 (i8 t m), S4n8.s16 t.t8 m.m8 (i8 t m), S4n8.s14 t.t8 m.m8 (i8 t m), S4n8.s15 t.t8 m.m8 (i8 t m), S4n8.s13 t.t8 m.m8 (i8 t m), S4n8.s12 t.t8 m.m8 (i8 t m), S4n8.s10 t.t8 m.m8 (i8 t m), S4n8.s11 t.t8 m.m8 (i8 t m), S4n4.s15 t.t4 m.m4 (i4 t m), S4n1.s19 t.t1 m.m1 (i1 t m), S4n8.s9 t.t8 m.m8 (i8 t m), S4n8.s8 t.t8 m.m8 (i8 t m), trivial⟩
theorem i10 (t : Tabs No) (m : Maps Ok) : S4n10.Im F No Ok := ⟨m.q, S4n9.s22 t.t9 m.m9 (i9 t m), S4n9.s24 t.t9 m.m9 (i9 t m), S4n9.s26 t.t9 m.m9 (i9 t m), S4n9.s21 t.t9 m.m9 (i9 t m), S4n8.s9 t.t8 m.m8 (i8 t m), S4n9.s9 t.t9 m.m9 (i9 t m), S4n9.s10 t.t9 m.m9 (i9 t m), S4n9.s16 t.t9 m.m9 (i9 t m), S4n9.s20 t.t9 m.m9 (i9 t m), S4n6.s11 t.t6 m.m6 (i6 t m), S4n4.s15 t.t4 m.m4 (i4 t m), S4n9.s25 t.t9 m.m9 (i9 t m), S4n9.s17 t.t9 m.m9 (i9 t m), S4n9.s19 t.t9 m.m9 (i9 t m), S4n9.s18 t.t9 m.m9 (i9 t m), S4n1.s19 t.t1 m.m1 (i1 t m), S4n3.s14 t.t3 m.m3 (i3 t m), S4n2.s22 t.t2 m.m2 (i2 t m), S4n7.s2 t.t7 m.m7 (i7 t m), trivial⟩
theorem i11 (t : Tabs No) (m : Maps Ok) : S4n11.Im F No Ok := ⟨m.q, S4n10.s27 t.t10 m.m10 (i10 t m), S4n10.s28 t.t10 m.m10 (i10 t m), S4n10.s24 t.t10 m.m10 (i10 t m), S4n10.s25 t.t10 m.m10 (i10 t m), S4n10.s26 t.t10 m.m10 (i10 t m), S4n10.s23 t.t10 m.m10 (i10 t m), S4n10.s16 t.t10 m.m10 (i10 t m), S4n1.s19 t.t1 m.m1 (i1 t m), S4n10.s22 t.t10 m.m10 (i10 t m), S4n2.s22 t.t2 m.m2 (i2 t m), S4n10.s15 t.t10 m.m10 (i10 t m), S4n3.s2 t.t3 m.m3 (i3 t m), trivial⟩
theorem i12 (t : Tabs No) (m : Maps Ok) : S4n12.Im F No Ok := ⟨m.q, S4n10.s15 t.t10 m.m10 (i10 t m), S4n11.s23 t.t11 m.m11 (i11 t m), S4n7.s12 t.t7 m.m7 (i7 t m), S4n4.s15 t.t4 m.m4 (i4 t m), S4n1.s3 t.t1 m.m1 (i1 t m), S4n7.s20 t.t7 m.m7 (i7 t m), S4n6.s11 t.t6 m.m6 (i6 t m), S4n8.s8 t.t8 m.m8 (i8 t m), S4n1.s19 t.t1 m.m1 (i1 t m), S4n9.s7 t.t9 m.m9 (i9 t m), S4n11.s16 t.t11 m.m11 (i11 t m), S4n2.s22 t.t2 m.m2 (i2 t m), S4n3.s2 t.t3 m.m3 (i3 t m), trivial⟩
theorem i13 (t : Tabs No) (m : Maps Ok) : S4n13.Im F No Ok := ⟨m.q, S4n12.s27 t.t12 m.m12 (i12 t m), S4n12.s24 t.t12 m.m12 (i12 t m), S4n1.s19 t.t1 m.m1 (i1 t m), S4n6.s11 t.t6 m.m6 (i6 t m), S4n11.s16 t.t11 m.m11 (i11 t m), S4n1.s3 t.t1 m.m1 (i1 t m), S4n2.s22 t.t2 m.m2 (i2 t m), S4n12.s9 t.t12 m.m12 (i12 t m), S4n12.s15 t.t12 m.m12 (i12 t m), S4n9.s7 t.t9 m.m9 (i9 t m), S4n12.s10 t.t12 m.m12 (i12 t m), S4n12.s6 t.t12 m.m12 (i12 t m), trivial⟩
theorem i14 (t : Tabs No) (m : Maps Ok) : S4n14.Im F No Ok := ⟨m.q, S4n12.s18 t.t12 m.m12 (i12 t m), S4n12.s19 t.t12 m.m12 (i12 t m), S4n12.s20 t.t12 m.m12 (i12 t m), S4n12.s21 t.t12 m.m12 (i12 t m), S4n12.s22 t.t12 m.m12 (i12 t m), S4n12.s23 t.t12 m.m12 (i12 t m), S4n13.s23 t.t13 m.m13 (i13 t m), S4n12.s6 t.t12 m.m12 (i12 t m), S4n12.s7 t.t12 m.m12 (i12 t m), S4n12.s9 t.t12 m.m12 (i12 t m), S4n12.s10 t.t12 m.m12 (i12 t m), S4n12.s15 t.t12 m.m12 (i12 t m), S4n0.s4 t.t0 m.m0 (i0 t m), S4n11.s16 t.t11 m.m11 (i11 t m), S4n7.s12 t.t7 m.m7 (i7 t m), S4n4.s15 t.t4 m.m4 (i4 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n1.s19 t.t1 m.m1 (i1 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n8.s11 t.t8 m.m8 (i8 t m), S4n9.s7 t.t9 m.m9 (i9 t m), S4n6.s11 t.t6 m.m6 (i6 t m), trivial⟩
theorem i15 (t : Tabs No) (m : Maps Ok) : S4n15.Im F No Ok := ⟨m.q, S4n14.s27 t.t14 m.m14 (i14 t m), S4n14.s24 t.t14 m.m14 (i14 t m), S4n14.s23 t.t14 m.m14 (i14 t m), S4n14.s22 t.t14 m.m14 (i14 t m), S4n14.s10 t.t14 m.m14 (i14 t m), S4n14.s11 t.t14 m.m14 (i14 t m), S4n14.s16 t.t14 m.m14 (i14 t m), S4n14.s3 t.t14 m.m14 (i14 t m), S4n14.s9 t.t14 m.m14 (i14 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n4.s15 t.t4 m.m4 (i4 t m), S4n7.s12 t.t7 m.m7 (i7 t m), S4n9.s7 t.t9 m.m9 (i9 t m), S4n1.s19 t.t1 m.m1 (i1 t m), S4n6.s11 t.t6 m.m6 (i6 t m), S4n12.s14 t.t12 m.m12 (i12 t m), trivial⟩
theorem i16 (t : Tabs No) (m : Maps Ok) : S4n16.Im F No Ok := ⟨m.q, S4n15.s26 t.t15 m.m15 (i15 t m), S4n15.s25 t.t15 m.m15 (i15 t m), S4n12.s14 t.t12 m.m12 (i12 t m), S4n3.s14 t.t3 m.m3 (i3 t m), S4n3.s2 t.t3 m.m3 (i3 t m), S4n11.s16 t.t11 m.m11 (i11 t m), S4n9.s7 t.t9 m.m9 (i9 t m), S4n8.s8 t.t8 m.m8 (i8 t m), S4n1.s19 t.t1 m.m1 (i1 t m), trivial⟩
theorem i17 (t : Tabs No) (m : Maps Ok) : S4n17.Im F No Ok := ⟨m.q, S4n16.s22 t.t16 m.m16 (i16 t m), S4n16.s20 t.t16 m.m16 (i16 t m), S4n16.s21 t.t16 m.m16 (i16 t m), S4n1.s3 t.t1 m.m1 (i1 t m), S4n2.s22 t.t2 m.m2 (i2 t m), S4n6.s11 t.t6 m.m6 (i6 t m), S4n0.s4 t.t0 m.m0 (i0 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n7.s12 t.t7 m.m7 (i7 t m), trivial⟩
theorem i18 (t : Tabs No) (m : Maps Ok) : S4n18.Im F No Ok := ⟨m.q, S4n10.s12 t.t10 m.m10 (i10 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n1.s3 t.t1 m.m1 (i1 t m), S4n11.s16 t.t11 m.m11 (i11 t m), S4n17.s19 t.t17 m.m17 (i17 t m), S4n3.s2 t.t3 m.m3 (i3 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n6.s11 t.t6 m.m6 (i6 t m), S4n8.s8 t.t8 m.m8 (i8 t m), S4n5.s9 t.t5 m.m5 (i5 t m), trivial⟩
theorem i19 (t : Tabs No) (m : Maps Ok) : S4n19.Im F No Ok := ⟨m.q, S4n18.s27 t.t18 m.m18 (i18 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n2.s22 t.t2 m.m2 (i2 t m), S4n18.s22 t.t18 m.m18 (i18 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n6.s11 t.t6 m.m6 (i6 t m), S4n8.s8 t.t8 m.m8 (i8 t m), S4n1.s3 t.t1 m.m1 (i1 t m), S4n18.s23 t.t18 m.m18 (i18 t m), S4n18.s24 t.t18 m.m18 (i18 t m), S4n4.s15 t.t4 m.m4 (i4 t m), trivial⟩
theorem i20 (t : Tabs No) (m : Maps Ok) : S4n20.Im F No Ok := ⟨m.q, S4n18.s25 t.t18 m.m18 (i18 t m), S4n18.s26 t.t18 m.m18 (i18 t m), S4n19.s1 t.t19 m.m19 (i19 t m), S4n19.s3 t.t19 m.m19 (i19 t m), S4n19.s24 t.t19 m.m19 (i19 t m), S4n18.s11 t.t18 m.m18 (i18 t m), S4n18.s12 t.t18 m.m18 (i18 t m), S4n18.s14 t.t18 m.m18 (i18 t m), S4n18.s20 t.t18 m.m18 (i18 t m), S4n18.s21 t.t18 m.m18 (i18 t m), S4n18.s22 t.t18 m.m18 (i18 t m), S4n18.s23 t.t18 m.m18 (i18 t m), S4n18.s24 t.t18 m.m18 (i18 t m), S4n17.s28 t.t17 m.m17 (i17 t m), S4n18.s1 t.t18 m.m18 (i18 t m), S4n18.s2 t.t18 m.m18 (i18 t m), S4n18.s3 t.t18 m.m18 (i18 t m), S4n18.s7 t.t18 m.m18 (i18 t m), S4n10.s22 t.t10 m.m10 (i10 t m), S4n11.s16 t.t11 m.m11 (i11 t m), S4n3.s2 t.t3 m.m3 (i3 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n4.s15 t.t4 m.m4 (i4 t m), S4n0.s4 t.t0 m.m0 (i0 t m), S4n7.s12 t.t7 m.m7 (i7 t m), S4n9.s7 t.t9 m.m9 (i9 t m), S4n1.s3 t.t1 m.m1 (i1 t m), trivial⟩
theorem i21 (t : Tabs No) (m : Maps Ok) : S4n21.Im F No Ok := ⟨m.q, S4n20.s26 t.t20 m.m20 (i20 t m), S4n20.s22 t.t20 m.m20 (i20 t m), S4n20.s20 t.t20 m.m20 (i20 t m), S4n20.s21 t.t20 m.m20 (i20 t m), S4n20.s6 t.t20 m.m20 (i20 t m), S4n20.s7 t.t20 m.m20 (i20 t m), S4n20.s8 t.t20 m.m20 (i20 t m), S4n20.s9 t.t20 m.m20 (i20 t m), S4n20.s13 t.t20 m.m20 (i20 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n7.s12 t.t7 m.m7 (i7 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n6.s11 t.t6 m.m6 (i6 t m), S4n1.s19 t.t1 m.m1 (i1 t m), S4n1.s3 t.t1 m.m1 (i1 t m), S4n11.s16 t.t11 m.m11 (i11 t m), trivial⟩
theorem i22 (t : Tabs No) (m : Maps Ok) : S4n22.Im F No Ok := ⟨m.q, S4n10.s12 t.t10 m.m10 (i10 t m), S4n12.s3 t.t12 m.m12 (i12 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n1.s19 t.t1 m.m1 (i1 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n3.s2 t.t3 m.m3 (i3 t m), S4n4.s15 t.t4 m.m4 (i4 t m), S4n5.s9 t.t5 m.m5 (i5 t m), trivial⟩
theorem i23 (t : Tabs No) (m : Maps Ok) : S4n23.Im F No Ok := ⟨m.q, S4n22.s12 t.t22 m.m22 (i22 t m), S4n22.s15 t.t22 m.m22 (i22 t m), S4n22.s16 t.t22 m.m22 (i22 t m), S4n22.s17 t.t22 m.m22 (i22 t m), S4n22.s26 t.t22 m.m22 (i22 t m), S4n22.s6 t.t22 m.m22 (i22 t m), S4n22.s9 t.t22 m.m22 (i22 t m), S4n22.s10 t.t22 m.m22 (i22 t m), S4n22.s4 t.t22 m.m22 (i22 t m), S4n22.s5 t.t22 m.m22 (i22 t m), S4n22.s0 t.t22 m.m22 (i22 t m), S4n22.s1 t.t22 m.m22 (i22 t m), S4n9.s7 t.t9 m.m9 (i9 t m), S4n10.s22 t.t10 m.m10 (i10 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n12.s3 t.t12 m.m12 (i12 t m), S4n14.s2 t.t14 m.m14 (i14 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n17.s14 t.t17 m.m17 (i17 t m), S4n17.s27 t.t17 m.m17 (i17 t m), trivial⟩
theorem i24 (t : Tabs No) (m : Maps Ok) : S4n24.Im F No Ok := ⟨m.q, S4n23.s23 t.t23 m.m23 (i23 t m), S4n23.s24 t.t23 m.m23 (i23 t m), S4n23.s25 t.t23 m.m23 (i23 t m), S4n23.s26 t.t23 m.m23 (i23 t m), S4n23.s18 t.t23 m.m23 (i23 t m), S4n23.s22 t.t23 m.m23 (i23 t m), S4n23.s10 t.t23 m.m23 (i23 t m), S4n23.s11 t.t23 m.m23 (i23 t m), S4n23.s17 t.t23 m.m23 (i23 t m), S4n23.s9 t.t23 m.m23 (i23 t m), S4n23.s16 t.t23 m.m23 (i23 t m), S4n4.s15 t.t4 m.m4 (i4 t m), S4n23.s7 t.t23 m.m23 (i23 t m), S4n23.s8 t.t23 m.m23 (i23 t m), S4n23.s6 t.t23 m.m23 (i23 t m), S4n14.s2 t.t14 m.m14 (i14 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n23.s5 t.t23 m.m23 (i23 t m), S4n12.s3 t.t12 m.m12 (i12 t m), S4n6.s14 t.t6 m.m6 (i6 t m), trivial⟩
theorem i25 (t : Tabs No) (m : Maps Ok) : S4n25.Im F No Ok := ⟨m.q, S4n24.s25 t.t24 m.m24 (i24 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n7.s12 t.t7 m.m7 (i7 t m), trivial⟩
theorem i26 (t : Tabs No) (m : Maps Ok) : S4n26.Im F No Ok := ⟨m.q, S4n25.s19 t.t25 m.m25 (i25 t m), S4n25.s25 t.t25 m.m25 (i25 t m), S4n25.s10 t.t25 m.m25 (i25 t m), S4n25.s11 t.t25 m.m25 (i25 t m), S4n25.s12 t.t25 m.m25 (i25 t m), S4n25.s13 t.t25 m.m25 (i25 t m), S4n25.s14 t.t25 m.m25 (i25 t m), S4n25.s15 t.t25 m.m25 (i25 t m), S4n25.s18 t.t25 m.m25 (i25 t m), S4n25.s8 t.t25 m.m25 (i25 t m), S4n25.s5 t.t25 m.m25 (i25 t m), S4n25.s1 t.t25 m.m25 (i25 t m), S4n25.s2 t.t25 m.m25 (i25 t m), S4n10.s22 t.t10 m.m10 (i10 t m), S4n9.s7 t.t9 m.m9 (i9 t m), S4n3.s2 t.t3 m.m3 (i3 t m), S4n5.s9 t.t5 m.m5 (i5 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n12.s3 t.t12 m.m12 (i12 t m), S4n12.s14 t.t12 m.m12 (i12 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n6.s11 t.t6 m.m6 (i6 t m), S4n2.s22 t.t2 m.m2 (i2 t m), S4n6.s14 t.t6 m.m6 (i6 t m), S4n11.s16 t.t11 m.m11 (i11 t m), S4n1.s3 t.t1 m.m1 (i1 t m), S4n7.s12 t.t7 m.m7 (i7 t m), S4n4.s15 t.t4 m.m4 (i4 t m), S4n1.s19 t.t1 m.m1 (i1 t m), trivial⟩
theorem i27 (t : Tabs No) (m : Maps Ok) : S4n27.Im F No Ok := ⟨m.q, S4n26.s22 t.t26 m.m26 (i26 t m), S4n26.s26 t.t26 m.m26 (i26 t m), S4n26.s14 t.t26 m.m26 (i26 t m), S4n26.s16 t.t26 m.m26 (i26 t m), S4n26.s19 t.t26 m.m26 (i26 t m), S4n26.s20 t.t26 m.m26 (i26 t m), S4n24.s24 t.t24 m.m24 (i24 t m), S4n25.s0 t.t25 m.m25 (i25 t m), S4n26.s7 t.t26 m.m26 (i26 t m), S4n26.s11 t.t26 m.m26 (i26 t m), S4n26.s4 t.t26 m.m26 (i26 t m), S4n6.s11 t.t6 m.m6 (i6 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n8.s8 t.t8 m.m8 (i8 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n7.s12 t.t7 m.m7 (i7 t m), S4n4.s15 t.t4 m.m4 (i4 t m), S4n1.s3 t.t1 m.m1 (i1 t m), S4n7.s20 t.t7 m.m7 (i7 t m), S4n26.s6 t.t26 m.m26 (i26 t m), S4n12.s3 t.t12 m.m12 (i12 t m), S4n7.s2 t.t7 m.m7 (i7 t m), trivial⟩
theorem i28 (t : Tabs No) (m : Maps Ok) : S4n28.Im F No Ok := ⟨m.q, S4n27.s25 t.t27 m.m27 (i27 t m), S4n27.s22 t.t27 m.m27 (i27 t m), S4n27.s15 t.t27 m.m27 (i27 t m), S4n27.s16 t.t27 m.m27 (i27 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n7.s12 t.t7 m.m7 (i7 t m), S4n27.s21 t.t27 m.m27 (i27 t m), S4n17.s15 t.t17 m.m17 (i17 t m), trivial⟩
theorem i29 (t : Tabs No) (m : Maps Ok) : S4n29.Im F No Ok := ⟨m.q, S4n28.s25 t.t28 m.m28 (i28 t m), S4n28.s24 t.t28 m.m28 (i28 t m), S4n26.s4 t.t26 m.m26 (i26 t m), S4n5.s9 t.t5 m.m5 (i5 t m), S4n14.s2 t.t14 m.m14 (i14 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n0.s4 t.t0 m.m0 (i0 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n17.s15 t.t17 m.m17 (i17 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n12.s3 t.t12 m.m12 (i12 t m), trivial⟩
theorem i30 (t : Tabs No) (m : Maps Ok) : S4n30.Im F No Ok := ⟨m.q, S4n29.s26 t.t29 m.m29 (i29 t m), S4n29.s28 t.t29 m.m29 (i29 t m), S4n29.s4 t.t29 m.m29 (i29 t m), S4n29.s6 t.t29 m.m29 (i29 t m), S4n29.s9 t.t29 m.m29 (i29 t m), S4n29.s11 t.t29 m.m29 (i29 t m), S4n29.s17 t.t29 m.m29 (i29 t m), S4n29.s18 t.t29 m.m29 (i29 t m), S4n29.s25 t.t29 m.m29 (i29 t m), S4n28.s20 t.t28 m.m28 (i28 t m), S4n28.s21 t.t28 m.m28 (i28 t m), S4n29.s1 t.t29 m.m29 (i29 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n6.s11 t.t6 m.m6 (i6 t m), S4n14.s2 t.t14 m.m14 (i14 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n26.s4 t.t26 m.m26 (i26 t m), S4n17.s27 t.t17 m.m17 (i17 t m), trivial⟩
theorem i31 (t : Tabs No) (m : Maps Ok) : S4n31.Im F No Ok := ⟨m.q, S4n30.s25 t.t30 m.m30 (i30 t m), S4n30.s23 t.t30 m.m30 (i30 t m), S4n30.s24 t.t30 m.m30 (i30 t m), S4n0.s4 t.t0 m.m0 (i0 t m), S4n6.s11 t.t6 m.m6 (i6 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n15.s5 t.t15 m.m15 (i15 t m), S4n14.s2 t.t14 m.m14 (i14 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n15.s1 t.t15 m.m15 (i15 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n12.s3 t.t12 m.m12 (i12 t m), S4n1.s3 t.t1 m.m1 (i1 t m), S4n15.s24 t.t15 m.m15 (i15 t m), S4n16.s15 t.t16 m.m16 (i16 t m), S4n7.s12 t.t7 m.m7 (i7 t m), trivial⟩
theorem i32 (t : Tabs No) (m : Maps Ok) : S4n32.Im F No Ok := ⟨m.q, S4n31.s25 t.t31 m.m31 (i31 t m), S4n31.s6 t.t31 m.m31 (i31 t m), S4n31.s12 t.t31 m.m31 (i31 t m), S4n31.s5 t.t31 m.m31 (i31 t m), S4n31.s2 t.t31 m.m31 (i31 t m), S4n31.s3 t.t31 m.m31 (i31 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n0.s4 t.t0 m.m0 (i0 t m), S4n1.s19 t.t1 m.m1 (i1 t m), S4n2.s22 t.t2 m.m2 (i2 t m), trivial⟩
theorem i33 (t : Tabs No) (m : Maps Ok) : S4n33.Im F No Ok := ⟨m.q, S4n32.s5 t.t32 m.m32 (i32 t m), S4n32.s21 t.t32 m.m32 (i32 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n14.s2 t.t14 m.m14 (i14 t m), S4n3.s2 t.t3 m.m3 (i3 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n7.s2 t.t7 m.m7 (i7 t m), S4n15.s6 t.t15 m.m15 (i15 t m), S4n13.s11 t.t13 m.m13 (i13 t m), trivial⟩
theorem i34 (t : Tabs No) (m : Maps Ok) : S4n34.Im F No Ok := ⟨m.q, S4n33.s25 t.t33 m.m33 (i33 t m), S4n33.s27 t.t33 m.m33 (i33 t m), S4n33.s28 t.t33 m.m33 (i33 t m), S4n33.s21 t.t33 m.m33 (i33 t m), S4n33.s10 t.t33 m.m33 (i33 t m), S4n33.s12 t.t33 m.m33 (i33 t m), S4n33.s14 t.t33 m.m33 (i33 t m), S4n33.s16 t.t33 m.m33 (i33 t m), S4n13.s11 t.t13 m.m13 (i13 t m), S4n15.s6 t.t15 m.m15 (i15 t m), S4n13.s15 t.t13 m.m13 (i13 t m), S4n0.s4 t.t0 m.m0 (i0 t m), S4n14.s2 t.t14 m.m14 (i14 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n15.s24 t.t15 m.m15 (i15 t m), S4n33.s18 t.t33 m.m33 (i33 t m), S4n7.s2 t.t7 m.m7 (i7 t m), trivial⟩
theorem i35 (t : Tabs No) (m : Maps Ok) : S4n35.Im F No Ok := ⟨m.q, S4n34.s21 t.t34 m.m34 (i34 t m), S4n34.s23 t.t34 m.m34 (i34 t m), S4n34.s25 t.t34 m.m34 (i34 t m), S4n34.s19 t.t34 m.m34 (i34 t m), S4n34.s20 t.t34 m.m34 (i34 t m), S4n34.s13 t.t34 m.m34 (i34 t m), S4n34.s14 t.t34 m.m34 (i34 t m), S4n34.s18 t.t34 m.m34 (i34 t m), S4n34.s12 t.t34 m.m34 (i34 t m), S4n14.s2 t.t14 m.m14 (i14 t m), S4n10.s12 t.t10 m.m10 (i10 t m), S4n12.s3 t.t12 m.m12 (i12 t m), S4n15.s24 t.t15 m.m15 (i15 t m), trivial⟩
theorem i36 (t : Tabs No) (m : Maps Ok) : S4n36.Im F No Ok := ⟨m.q, S4n35.s25 t.t35 m.m35 (i35 t m), S4n35.s24 t.t35 m.m35 (i35 t m), S4n35.s23 t.t35 m.m35 (i35 t m), S4n7.s2 t.t7 m.m7 (i7 t m), trivial⟩
theorem i37 (t : Tabs No) (m : Maps Ok) : S4n37.Im F No Ok := ⟨m.q, S4n36.s23 t.t36 m.m36 (i36 t m), S4n36.s22 t.t36 m.m36 (i36 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n9.s7 t.t9 m.m9 (i9 t m), S4n16.s7 t.t16 m.m16 (i16 t m), trivial⟩
theorem i38 (t : Tabs No) (m : Maps Ok) : S4n38.Im F No Ok := ⟨m.q, S4n14.s2 t.t14 m.m14 (i14 t m), S4n15.s24 t.t15 m.m15 (i15 t m), S4n7.s20 t.t7 m.m7 (i7 t m), S4n7.s2 t.t7 m.m7 (i7 t m), trivial⟩
theorem i39 (t : Tabs No) (m : Maps Ok) : S4n39.Im F No Ok := ⟨m.q, S4n38.s27 t.t38 m.m38 (i38 t m), S4n38.s25 t.t38 m.m38 (i38 t m), S4n3.s8 t.t3 m.m3 (i3 t m), S4n38.s26 t.t38 m.m38 (i38 t m), trivial⟩
theorem i40 (t : Tabs No) (m : Maps Ok) : S4n40.Im F No Ok := ⟨m.q, S4n39.s25 t.t39 m.m39 (i39 t m), S4n39.s21 t.t39 m.m39 (i39 t m), S4n39.s22 t.t39 m.m39 (i39 t m), S4n39.s23 t.t39 m.m39 (i39 t m), S4n17.s27 t.t17 m.m17 (i17 t m), S4n14.s2 t.t14 m.m14 (i14 t m), S4n3.s2 t.t3 m.m3 (i3 t m), trivial⟩
theorem i41 (t : Tabs No) (m : Maps Ok) : S4n41.Im F No Ok := ⟨m.q, S4n40.s23 t.t40 m.m40 (i40 t m), S4n40.s24 t.t40 m.m40 (i40 t m), S4n40.s27 t.t40 m.m40 (i40 t m), S4n40.s19 t.t40 m.m40 (i40 t m), S4n40.s20 t.t40 m.m40 (i40 t m), S4n40.s21 t.t40 m.m40 (i40 t m), S4n40.s22 t.t40 m.m40 (i40 t m), S4n40.s11 t.t40 m.m40 (i40 t m), S4n40.s12 t.t40 m.m40 (i40 t m), S4n40.s14 t.t40 m.m40 (i40 t m), S4n40.s18 t.t40 m.m40 (i40 t m), S4n16.s15 t.t16 m.m16 (i16 t m), S4n40.s15 t.t40 m.m40 (i40 t m), S4n40.s17 t.t40 m.m40 (i40 t m), S4n40.s26 t.t40 m.m40 (i40 t m), S4n40.s16 t.t40 m.m40 (i40 t m), S4n23.s5 t.t23 m.m23 (i23 t m), S4n5.s9 t.t5 m.m5 (i5 t m), trivial⟩
theorem i42 (t : Tabs No) (m : Maps Ok) : S4n42.Im F No Ok := ⟨m.q, S4n41.s23 t.t41 m.m41 (i41 t m), S4n15.s1 t.t15 m.m15 (i15 t m), trivial⟩
theorem i43 (t : Tabs No) (m : Maps Ok) : S4n43.Im F No Ok := ⟨m.q, S4n42.s25 t.t42 m.m42 (i42 t m), S4n42.s26 t.t42 m.m42 (i42 t m), S4n42.s24 t.t42 m.m42 (i42 t m), S4n42.s23 t.t42 m.m42 (i42 t m), S4n42.s22 t.t42 m.m42 (i42 t m), trivial⟩
theorem i44 (t : Tabs No) (m : Maps Ok) : S4n44.Im F No Ok := ⟨m.q, S4n43.s24 t.t43 m.m43 (i43 t m), trivial⟩
theorem i45 (t : Tabs No) (m : Maps Ok) : S4n45.Im F No Ok := ⟨m.q, S4n44.s25 t.t44 m.m44 (i44 t m), S4n37.s5 t.t37 m.m37 (i37 t m), trivial⟩
theorem i46 (t : Tabs No) (m : Maps Ok) : S4n46.Im F No Ok := ⟨m.q, S4n45.s26 t.t45 m.m45 (i45 t m), S4n45.s25 t.t45 m.m45 (i45 t m), S4n45.s24 t.t45 m.m45 (i45 t m), S4n45.s22 t.t45 m.m45 (i45 t m), S4n45.s23 t.t45 m.m45 (i45 t m), trivial⟩
theorem i47 (t : Tabs No) (m : Maps Ok) : S4n47.Im F No Ok := ⟨m.q, S4n46.s23 t.t46 m.m46 (i46 t m), trivial⟩
theorem i48 (t : Tabs No) (m : Maps Ok) : S4n48.Im F No Ok := ⟨m.q, S4n47.s22 t.t47 m.m47 (i47 t m), trivial⟩
theorem i49 (t : Tabs No) (m : Maps Ok) : S4n49.Im F No Ok := ⟨m.q, S4n48.s21 t.t48 m.m48 (i48 t m), S4n3.s8 t.t3 m.m3 (i3 t m), trivial⟩
theorem i50 (t : Tabs No) (m : Maps Ok) : S4n50.Im F No Ok := ⟨m.q, S4n49.s22 t.t49 m.m49 (i49 t m), trivial⟩
theorem i51 (t : Tabs No) (m : Maps Ok) : S4n51.Im F No Ok := ⟨m.q, trivial⟩
theorem rim0 (t : Tabs No) (m : Maps Ok) : RimE F No Ok R0 := .cons (S4n0.s24 t.t0 m.m0 (i0 t m)) <| .cons (S4n7.s28 t.t7 m.m7 (i7 t m)) <| .cons (S4n10.s29 t.t10 m.m10 (i10 t m)) <| .cons (S4n12.s28 t.t12 m.m12 (i12 t m)) <| .cons (S4n14.s28 t.t14 m.m14 (i14 t m)) <| .cons (S4n15.s28 t.t15 m.m15 (i15 t m)) <| .cons (S4n16.s24 t.t16 m.m16 (i16 t m)) <| .cons (S4n17.s29 t.t17 m.m17 (i17 t m)) <| .cons (S4n20.s27 t.t20 m.m20 (i20 t m)) <| .cons (S4n21.s26 t.t21 m.m21 (i21 t m)) <| .cons (S4n23.s27 t.t23 m.m23 (i23 t m)) <| .cons (S4n24.s26 t.t24 m.m24 (i24 t m)) <| .cons (S4n1.s27 t.t1 m.m1 (i1 t m)) <| .cons (S4n24.s27 t.t24 m.m24 (i24 t m)) <| .cons (S4n3.s28 t.t3 m.m3 (i3 t m)) <| .cons (S4n24.s28 t.t24 m.m24 (i24 t m)) <| .cons (S4n12.s29 t.t12 m.m12 (i12 t m)) <| .cons (S4n24.s29 t.t24 m.m24 (i24 t m)) <| .cons (S4n15.s27 t.t15 m.m15 (i15 t m)) <| .cons (S4n24.s30 t.t24 m.m24 (i24 t m)) <| .cons (S4n27.s26 t.t27 m.m27 (i27 t m)) <| .cons (S4n28.s26 t.t28 m.m28 (i28 t m)) <| .cons (S4n4.s27 t.t4 m.m4 (i4 t m)) <| .cons (S4n7.s29 t.t7 m.m7 (i7 t m)) <| .cons (S4n30.s26 t.t30 m.m30 (i30 t m)) <| .cons (S4n11.s24 t.t11 m.m11 (i11 t m)) <| .cons (S4n32.s22 t.t32 m.m32 (i32 t m)) <| .cons (S4n2.s26 t.t2 m.m2 (i2 t m)) <| .cons (S4n33.s29 t.t33 m.m33 (i33 t m)) <| .cons (S4n3.s27 t.t3 m.m3 (i3 t m)) <| .cons (S4n33.s30 t.t33 m.m33 (i33 t m)) <| .cons (S4n3.s26 t.t3 m.m3 (i3 t m)) <| .cons (S4n33.s31 t.t33 m.m33 (i33 t m)) <| .cons (S4n9.s27 t.t9 m.m9 (i9 t m)) <| .cons (S4n10.s30 t.t10 m.m10 (i10 t m)) <| .cons (S4n33.s32 t.t33 m.m33 (i33 t m)) <| .cons (S4n26.s27 t.t26 m.m26 (i26 t m)) <| .cons (S4n16.s23 t.t16 m.m16 (i16 t m)) <| .cons (S4n33.s33 t.t33 m.m33 (i33 t m)) <| .cons (S4n34.s26 t.t34 m.m34 (i34 t m)) <| .cons (S4n6.s22 t.t6 m.m6 (i6 t m)) <| .cons (S4n1.s26 t.t1 m.m1 (i1 t m)) <| .cons (S4n35.s26 t.t35 m.m35 (i35 t m)) <| .cons (S4n7.s30 t.t7 m.m7 (i7 t m)) <| .cons (S4n35.s27 t.t35 m.m35 (i35 t m)) <| .cons (S4n35.s28 t.t35 m.m35 (i35 t m)) <| .cons (S4n35.s29 t.t35 m.m35 (i35 t m)) <| .cons (S4n36.s24 t.t36 m.m36 (i36 t m)) <| .cons (S4n36.s25 t.t36 m.m36 (i36 t m)) <| .cons (S4n8.s23 t.t8 m.m8 (i8 t m)) <| .cons (S4n36.s26 t.t36 m.m36 (i36 t m)) <| .cons (S4n36.s27 t.t36 m.m36 (i36 t m)) <| .cons (S4n37.s24 t.t37 m.m37 (i37 t m)) <| .cons (S4n37.s25 t.t37 m.m37 (i37 t m)) <| .cons (S4n37.s26 t.t37 m.m37 (i37 t m)) <| .cons (S4n37.s27 t.t37 m.m37 (i37 t m)) <| .cons (S4n38.s28 t.t38 m.m38 (i38 t m)) <| .cons (S4n38.s29 t.t38 m.m38 (i38 t m)) <| .cons (S4n38.s31 t.t38 m.m38 (i38 t m)) <| .cons (S4n38.s32 t.t38 m.m38 (i38 t m)) <| .cons (S4n38.s33 t.t38 m.m38 (i38 t m)) <| .cons (S4n5.s22 t.t5 m.m5 (i5 t m)) <| .cons (S4n39.s26 t.t39 m.m39 (i39 t m)) <| .cons (S4n40.s28 t.t40 m.m40 (i40 t m)) <| .cons (S4n40.s29 t.t40 m.m40 (i40 t m)) <| .cons (S4n38.s30 t.t38 m.m38 (i38 t m)) <| .cons (S4n40.s30 t.t40 m.m40 (i40 t m)) <| .cons (S4n41.s24 t.t41 m.m41 (i41 t m)) <| .cons (S4n41.s25 t.t41 m.m41 (i41 t m)) <| .cons (S4n42.s27 t.t42 m.m42 (i42 t m)) <| .cons (S4n42.s28 t.t42 m.m42 (i42 t m)) <| .cons (S4n42.s29 t.t42 m.m42 (i42 t m)) <| .cons (S4n43.s25 t.t43 m.m43 (i43 t m)) <| .cons (S4n43.s26 t.t43 m.m43 (i43 t m)) <| .cons (S4n44.s26 t.t44 m.m44 (i44 t m)) <| .cons (S4n44.s27 t.t44 m.m44 (i44 t m)) <| .cons (S4n44.s28 t.t44 m.m44 (i44 t m)) <| .cons (S4n44.s29 t.t44 m.m44 (i44 t m)) <| .cons (S4n44.s30 t.t44 m.m44 (i44 t m)) <| .cons (S4n44.s31 t.t44 m.m44 (i44 t m)) <| .cons (S4n45.s27 t.t45 m.m45 (i45 t m)) <| .cons (S4n45.s28 t.t45 m.m45 (i45 t m)) <| .cons (S4n45.s29 t.t45 m.m45 (i45 t m)) <| .cons (S4n46.s24 t.t46 m.m46 (i46 t m)) <| .cons (S4n46.s25 t.t46 m.m46 (i46 t m)) <| .cons (S4n46.s26 t.t46 m.m46 (i46 t m)) <| .cons (S4n47.s23 t.t47 m.m47 (i47 t m)) <| .cons (S4n47.s24 t.t47 m.m47 (i47 t m)) <| .cons (S4n47.s25 t.t47 m.m47 (i47 t m)) <| .cons (S4n47.s26 t.t47 m.m47 (i47 t m)) <| .cons (S4n48.s22 t.t48 m.m48 (i48 t m)) <| .cons (S4n48.s23 t.t48 m.m48 (i48 t m)) <| .cons (S4n48.s24 t.t48 m.m48 (i48 t m)) <| .cons (S4n48.s25 t.t48 m.m48 (i48 t m)) <| .cons (S4n48.s26 t.t48 m.m48 (i48 t m)) <| .cons (S4n49.s23 t.t49 m.m49 (i49 t m)) <| .cons (S4n49.s24 t.t49 m.m49 (i49 t m)) <| .cons (S4n49.s25 t.t49 m.m49 (i49 t m)) <| .cons (S4n49.s26 t.t49 m.m49 (i49 t m)) <| .cons (S4n49.s27 t.t49 m.m49 (i49 t m)) <| .nil
theorem rim1 (t : Tabs No) (m : Maps Ok) : RimE F No Ok R1 := .cons (S4n50.s23 t.t50 m.m50 (i50 t m)) <| .cons (S4n50.s24 t.t50 m.m50 (i50 t m)) <| .cons (S4n50.s25 t.t50 m.m50 (i50 t m)) <| .cons (S4n50.s26 t.t50 m.m50 (i50 t m)) <| .cons (S4n50.s27 t.t50 m.m50 (i50 t m)) <| .cons (S4n50.s28 t.t50 m.m50 (i50 t m)) <| .cons (S4n50.s29 t.t50 m.m50 (i50 t m)) <| .cons (S4n51.s2 t.t51 m.m51 (i51 t m)) <| .nil
/-- **All rims at the root are finished** -/
theorem all (t : Tabs No) (m : Maps Ok) : RimE F No Ok Rs := RimE.app (rim0 t m) <| rim1 t m
end L20.D4n
#print axioms L20.D4n.all
