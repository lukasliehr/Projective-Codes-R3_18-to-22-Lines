import Lines.TriStK
import Lean.Elab.Tactic
import Lines.TriWalkK

/-! # The evaluator of `Lines/TriStK.lean` with its functions written out

`flat% f [g, ..]` makes the constant `fF` from `f`: the bodies of the functions `g` and all `let` are put in; equal parts are one node of the term, so the kernel replaces the arguments once for the whole body and
computes every part once. The term is built by a small evaluator with environments, which never walks through a finished part again (as a tree the term would be very large).
Not trusted: `fF = f` is checked by the kernel (`flat_rfl`). -/

set_option linter.unusedVariables false
noncomputable section
namespace Lines.TriS
open Tammes.Loc.K Tammes.Loc.K.Ps
open Lean Elab Meta

inductive Val where
  | e (x : Expr)
  | clo (b : Expr) (env : List Val)
deriving Inhabited

mutual
partial def flEv (S : NameSet) (env : List Val) (t : Expr) : CoreM Val := do
  match t with
  | .bvar i => return env[i]!
  | .mdata _ b => flEv S env b
  | .letE _ _ v b _ => flEv S ((← flEv S env v) :: env) b
  | .lam _ _ b _ => return .clo b env
  | .app .. => flApp S (← flHead S env t.getAppFn) (← t.getAppArgs.toList.mapM fun a => flEv S env a)
  | .const .. => flHead S env t
  | _ => return .e t
partial def flHead (S : NameSet) (env : List Val) (f : Expr) : CoreM Val := do
  match f with
  | .const n us => if S.contains n then flEv S [] ((← getConstInfo n).instantiateValueLevelParams! us) else return .e f
  | _ => flEv S env f
partial def flApp (S : NameSet) (f : Val) (as : List Val) : CoreM Val := do
  match f, as with
  | f, [] => return f
  | .clo b env, a :: as => flApp S (← flEv S (a :: env) b) as
  | .e f, as =>
    if f.isConstOf ``OfNat.ofNat then if let [_, .e n, _] := as then return .e n
    if let .const c _ := f then if let some i ← getProjectionFnInfo? c then if let .e x :: r := as then if x.isAppOf i.ctorName then return ← flApp S (.e (x.getArg! i.i)) r
    let xs ← as.mapM fun | .e x => pure x | .clo b _ => if b.looseBVarRange ≤ 1 && (b.isConst || b.isSort) then pure (.lam `x (.const ``Bool []) b .default) else throwError "a function remains"
    return .e (mkAppN f xs.toArray)
end

/-- `flat% f n [g, ..]`: `fF`, `n` arguments -/
elab "flat% " f:ident n:num "[" gs:ident,* "]" : command => Command.liftCoreM do
  let f ← realizeGlobalConstNoOverloadWithInfo f
  let S ← gs.getElems.foldlM (fun (S : NameSet) g => return S.insert (← realizeGlobalConstNoOverloadWithInfo g)) (({} : NameSet).insert f)
  let c ← getConstInfo f
  let n := n.getNat
  let v ← flEv S [] (.const f [])
  let .e b ← flApp S v ((List.range n).map fun i => Val.e (.bvar (n - 1 - i))) | throwError "not a value"
  let b := ShareCommon.shareCommon' b
  let mut ds := #[]
  let mut t := c.type
  for _ in [0:n] do
    let .forallE x d r _ := t | throwError "type"
    ds := ds.push (x, d); t := r
  let v := ds.foldr (fun (x, d) b => Expr.lam x d b .default) b
  addDecl <| .defnDecl { name := f.appendAfter "F", levelParams := [], type := c.type, value := v, hints := .regular 1000, safety := .safe }

open Tactic in
/-- the two sides are compared by the kernel only -/
elab "flat_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, _, b) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  g.assign (← mkEqRefl b)


/-- the first number for `false` -/
def sel (o : Bool) (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) a b o
/-- `ang` with the case distinction in the numbers -/
def angV (r : Rf) (s T : Nat) (k : Nat → Bool) : Bool :=
  let den := sel r.o (Nat.sub (Nat.add (Nat.mul T r.C) (Nat.mul s r.S)) r.d0) (Nat.sub (Nat.add (Nat.mul s r.S) r.d0) (Nat.mul T r.C))
  ang2 r.al (Nat.div (Nat.mul 4294967296 (sel r.o (Nat.sub (Nat.add (Nat.add (Nat.mul s r.C) r.n0) den) (Nat.mul T r.S)) (Nat.sub (Nat.add r.n0 den) (Nat.add (Nat.mul T r.S) (Nat.mul s r.C))))) den) k
theorem angV_eq : angV = ang := by funext ⟨C, S, al, n0, d0, o⟩ s T k; cases o <;> rfl

/-! the same functions with `angV` -/
def cor2V (e : Env) (X Y Z g s : Nat) (k : Nat → Nat → Nat → Nat → Bool) : Bool :=
  angV e.ra s X fun a => angV e.rb s Y fun b => angV e.rc s Z fun c => let v := Nat.add (lin3 e a b c) g; k X Y Z v
def cornerV (e : Env) (x y z xx yy zz g s sm Ma Mb Mc : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  let D := Nat.sub (Nat.add 1237940039285380274899124224 (Nat.mul (Nat.mul 2 x) (Nat.mul y z))) (Nat.mul 1073741824 (Nat.add (Nat.add xx yy) zz)); nd (Nat.blt 0 D) <|
  let d := Nat.mul 1073741824 D; rt d s fun s =>
  cor2V e (Nat.sub (Nat.add (Nat.mul 1073741824 x) 1152921504606846976) (Nat.mul y z)) (Nat.sub (Nat.add (Nat.mul 1073741824 y) 1152921504606846976) (Nat.mul x z))
    (Nat.sub (Nat.add (Nat.mul 1073741824 z) 1152921504606846976) (Nat.mul x y)) g s fun X Y Z v =>
  cor3 e X Y Z D x y z xx yy zz Ma Mb Mc fun Ma Mb Mc => k v s (mnS s sm) Ma Mb Mc

def last (P N s : Nat) (ex ey ez : Rec) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) : Bool := fc P fun P => fc N fun N => fc s fun s => k ex ey ez s P N
def tri2V (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz s P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz; cornerV ⟨H, one, h, Wa, Wb, Wc, ra, rb, rc⟩ x0 y0 z0 p0 q0 r0 (Nat.add H1 g0) s 1152921504606846976 0 0 0 fun v0 s sm Ma Mb Mc =>
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra, rb, rc'⟩ x0 y0 z1 p0 q0 r1 (Nat.add H1 g1) s sm Ma Mb Mc fun v1 s sm Ma Mb Mc =>
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra, rb', rc'⟩ x0 y1 z1 p0 q1 r1 (Nat.add H1 g3) s sm Ma Mb Mc fun v3 s sm Ma Mb Mc =>
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra, rb', rc⟩ x0 y1 z0 p0 q1 r0 (Nat.add H1 g2) s sm Ma Mb Mc fun v2 s sm Ma Mb Mc =>
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra', rb', rc⟩ x1 y1 z0 p1 q1 r0 (Nat.add Lx g2) s sm Ma Mb Mc fun v6 s sm Ma Mb Mc =>
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra', rb', rc'⟩ x1 y1 z1 p1 q1 r1 (Nat.add Lx g3) s sm Ma Mb Mc fun v7 s sm Ma Mb Mc =>
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra', rb, rc'⟩ x1 y0 z1 p1 q0 r1 (Nat.add Lx g1) s sm Ma Mb Mc fun v5 s sm Ma Mb Mc =>
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra', rb, rc⟩ x1 y0 z0 p1 q0 r0 (Nat.add Lx g0) s sm Ma Mb Mc fun v4 s sm Ma Mb Mc =>
  nd (Nat.ble 4503599627370496 sm) <|
  let i := Nat.add (Nat.div 4951760157141521099596496896 sm) 2; let s3 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul i i) i) 64) 1; tmx x0 x1 (Nat.mul y0 z0) (Nat.mul y1 z1) fun tx => tmx y0 y1 (Nat.mul x0 z0) (Nat.mul x1 z1) fun ty => tmx z0 z1 (Nat.mul x0 y0) (Nat.mul x1 y1) fun tz =>
  corr H Aa Ab Ac Ma Zr s3 x0 x1 p1 y0 y1 z0 z1 ty tz fun c1 => corr H Ab Ac Aa Mb Zr s3 y0 y1 q1 z0 z1 x0 x1 tz tx fun c2 => corr H Ac Aa Ab Mc Zr s3 z0 z1 r1 x0 x1 y0 y1 tx ty fun c3 =>
  ends H v0 v1 v2 v3 v4 v5 v6 v7 fun ex ey ez m =>
  last (Nat.add P m) (Nat.add N (Nat.add (Nat.add (Nat.add c1 c2) c3) (Nat.mul 85899345920 (Nat.add (Nat.add Aa Ab) Ac)))) s ex ey ez k

theorem cor2V_eq : cor2V = cor2 := by unfold cor2V cor2; rw [angV_eq]
theorem cornerV_eq : cornerV = corner := by unfold cornerV corner; rw [cor2V_eq]
theorem tri2V_eq : tri2V = tri2 := by unfold tri2V tri2 last; rw [cornerV_eq]

flat% cornerV 14 [cor2V, cor3, cor4, qa, qc, lx, mnN, mxN, lin3, rt, rt1, rt2, angV, ang2, ang3, ang4]
theorem cornerVF_eq : cornerVF = cornerV := by flat_rfl
flat% corr 17 [lx, mxN]
theorem corrF_eq : corrF = corr := by flat_rfl
flat% ends 10 [lx, mnN]
theorem endsF_eq : endsF = ends := by flat_rfl
set_option maxRecDepth 100000 in
flat% tri2V 30 [cornerV, cor2V, cor3, cor4, qa, qc, lx, mnN, mxN, lin3, rt, rt1, rt2, angV, ang2, ang3, ang4, corr, ends, tmx]
/-! `tri2VF = tri2V` corner by corner, from the last one -/
def cornerU (H one h Wa Wb Wc : Nat) (ra rb rc : Rf) (x y z xx yy zz g s sm Ma Mb Mc : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool := cornerV ⟨H, one, h, Wa, Wb, Wc, ra, rb, rc⟩ x y z xx yy zz g s sm Ma Mb Mc k
flat% cornerU 22 [cornerV, cor2V, cor3, cor4, qa, qc, lx, mnN, mxN, lin3, rt, rt1, rt2, angV, ang2, ang3, ang4, corr, ends, tmx]
theorem cornerUF_eq : cornerUF = cornerU := by flat_rfl
def ly8 (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 v3 v2 v6 v7 v5 v4 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  nd (Nat.ble 4503599627370496 sm) <|
  let i := Nat.add (Nat.div 4951760157141521099596496896 sm) 2; let s3 := Nat.add (Nat.shiftRight (Nat.mul (Nat.mul i i) i) 64) 1; tmx x0 x1 (Nat.mul y0 z0) (Nat.mul y1 z1) fun tx => tmx y0 y1 (Nat.mul x0 z0) (Nat.mul x1 z1) fun ty => tmx z0 z1 (Nat.mul x0 y0) (Nat.mul x1 y1) fun tz =>
  corr H Aa Ab Ac Ma Zr s3 x0 x1 p1 y0 y1 z0 z1 ty tz fun c1 => corr H Ab Ac Aa Mb Zr s3 y0 y1 q1 z0 z1 x0 x1 tz tx fun c2 => corr H Ac Aa Ab Mc Zr s3 z0 z1 r1 x0 x1 y0 y1 tx ty fun c3 =>
  ends H v0 v1 v2 v3 v4 v5 v6 v7 fun ex ey ez m =>
  last (Nat.add P m) (Nat.add N (Nat.add (Nat.add (Nat.add c1 c2) c3) (Nat.mul 85899345920 (Nat.add (Nat.add Aa Ab) Ac)))) s ex ey ez k
set_option maxRecDepth 100000 in
flat% ly8 42 [cornerV, cor2V, cor3, cor4, qa, qc, lx, mnN, mxN, lin3, rt, rt1, rt2, angV, ang2, ang3, ang4, corr, ends, tmx]
theorem ly8F_eq : ly8F = ly8 := by flat_rfl
def ly7 (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 v3 v2 v6 v7 v5 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra', rb, rc⟩ x1 y0 z0 p1 q0 r0 (Nat.add Lx g0) s sm Ma Mb Mc fun v4 s sm Ma Mb Mc => ly8 one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 v3 v2 v6 v7 v5 v4 s sm Ma Mb Mc
def ly7W (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 v3 v2 v6 v7 v5 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerUF H one h Wa Wb Wc ra' rb rc x1 y0 z0 p1 q0 r0 (Nat.add Lx g0) s sm Ma Mb Mc fun v4 s sm Ma Mb Mc => ly8F one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 v3 v2 v6 v7 v5 v4 s sm Ma Mb Mc
theorem ly7W_eq : ly7W = ly7 := by unfold ly7W ly7; rw [ly8F_eq, cornerUF_eq]; rfl
set_option maxRecDepth 100000 in
flat% ly7 41 [ly8, cornerV, cor2V, cor3, cor4, qa, qc, lx, mnN, mxN, lin3, rt, rt1, rt2, angV, ang2, ang3, ang4, corr, ends, tmx]
theorem ly7F_eq : ly7F = ly7 := (by flat_rfl : ly7F = ly7W).trans ly7W_eq
def ly6 (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 v3 v2 v6 v7 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra', rb, rc'⟩ x1 y0 z1 p1 q0 r1 (Nat.add Lx g1) s sm Ma Mb Mc fun v5 s sm Ma Mb Mc => ly7 one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 v3 v2 v6 v7 v5 s sm Ma Mb Mc
def ly6W (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 v3 v2 v6 v7 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerUF H one h Wa Wb Wc ra' rb rc' x1 y0 z1 p1 q0 r1 (Nat.add Lx g1) s sm Ma Mb Mc fun v5 s sm Ma Mb Mc => ly7F one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 v3 v2 v6 v7 v5 s sm Ma Mb Mc
theorem ly6W_eq : ly6W = ly6 := by unfold ly6W ly6; rw [ly7F_eq, cornerUF_eq]; rfl
set_option maxRecDepth 100000 in
flat% ly6 40 [ly7, ly8, cornerV, cor2V, cor3, cor4, qa, qc, lx, mnN, mxN, lin3, rt, rt1, rt2, angV, ang2, ang3, ang4, corr, ends, tmx]
theorem ly6F_eq : ly6F = ly6 := (by flat_rfl : ly6F = ly6W).trans ly6W_eq
def ly5 (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 v3 v2 v6 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra', rb', rc'⟩ x1 y1 z1 p1 q1 r1 (Nat.add Lx g3) s sm Ma Mb Mc fun v7 s sm Ma Mb Mc => ly6 one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 v3 v2 v6 v7 s sm Ma Mb Mc
def ly5W (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 v3 v2 v6 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerUF H one h Wa Wb Wc ra' rb' rc' x1 y1 z1 p1 q1 r1 (Nat.add Lx g3) s sm Ma Mb Mc fun v7 s sm Ma Mb Mc => ly6F one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 v3 v2 v6 v7 s sm Ma Mb Mc
theorem ly5W_eq : ly5W = ly5 := by unfold ly5W ly5; rw [ly6F_eq, cornerUF_eq]; rfl
set_option maxRecDepth 100000 in
flat% ly5 39 [ly6, ly7, ly8, cornerV, cor2V, cor3, cor4, qa, qc, lx, mnN, mxN, lin3, rt, rt1, rt2, angV, ang2, ang3, ang4, corr, ends, tmx]
theorem ly5F_eq : ly5F = ly5 := (by flat_rfl : ly5F = ly5W).trans ly5W_eq
def ly4 (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 v3 v2 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra', rb', rc⟩ x1 y1 z0 p1 q1 r0 (Nat.add Lx g2) s sm Ma Mb Mc fun v6 s sm Ma Mb Mc => ly5 one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 v3 v2 v6 s sm Ma Mb Mc
def ly4W (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 v3 v2 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerUF H one h Wa Wb Wc ra' rb' rc x1 y1 z0 p1 q1 r0 (Nat.add Lx g2) s sm Ma Mb Mc fun v6 s sm Ma Mb Mc => ly5F one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 v3 v2 v6 s sm Ma Mb Mc
theorem ly4W_eq : ly4W = ly4 := by unfold ly4W ly4; rw [ly5F_eq, cornerUF_eq]; rfl
set_option maxRecDepth 100000 in
flat% ly4 38 [ly5, ly6, ly7, ly8, cornerV, cor2V, cor3, cor4, qa, qc, lx, mnN, mxN, lin3, rt, rt1, rt2, angV, ang2, ang3, ang4, corr, ends, tmx]
theorem ly4F_eq : ly4F = ly4 := (by flat_rfl : ly4F = ly4W).trans ly4W_eq
def ly3 (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 v3 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra, rb', rc⟩ x0 y1 z0 p0 q1 r0 (Nat.add H1 g2) s sm Ma Mb Mc fun v2 s sm Ma Mb Mc => ly4 one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 v3 v2 s sm Ma Mb Mc
def ly3W (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 v3 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerUF H one h Wa Wb Wc ra rb' rc x0 y1 z0 p0 q1 r0 (Nat.add H1 g2) s sm Ma Mb Mc fun v2 s sm Ma Mb Mc => ly4F one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 v3 v2 s sm Ma Mb Mc
theorem ly3W_eq : ly3W = ly3 := by unfold ly3W ly3; rw [ly4F_eq, cornerUF_eq]; rfl
set_option maxRecDepth 100000 in
flat% ly3 37 [ly4, ly5, ly6, ly7, ly8, cornerV, cor2V, cor3, cor4, qa, qc, lx, mnN, mxN, lin3, rt, rt1, rt2, angV, ang2, ang3, ang4, corr, ends, tmx]
theorem ly3F_eq : ly3F = ly3 := (by flat_rfl : ly3F = ly3W).trans ly3W_eq
def ly2 (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra, rb', rc'⟩ x0 y1 z1 p0 q1 r1 (Nat.add H1 g3) s sm Ma Mb Mc fun v3 s sm Ma Mb Mc => ly3 one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 v3 s sm Ma Mb Mc
def ly2W (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 v1 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerUF H one h Wa Wb Wc ra rb' rc' x0 y1 z1 p0 q1 r1 (Nat.add H1 g3) s sm Ma Mb Mc fun v3 s sm Ma Mb Mc => ly3F one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 v3 s sm Ma Mb Mc
theorem ly2W_eq : ly2W = ly2 := by unfold ly2W ly2; rw [ly3F_eq, cornerUF_eq]; rfl
set_option maxRecDepth 100000 in
flat% ly2 36 [ly3, ly4, ly5, ly6, ly7, ly8, cornerV, cor2V, cor3, cor4, qa, qc, lx, mnN, mxN, lin3, rt, rt1, rt2, angV, ang2, ang3, ang4, corr, ends, tmx]
theorem ly2F_eq : ly2F = ly2 := (by flat_rfl : ly2F = ly2W).trans ly2W_eq
def ly1 (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra, rb, rc'⟩ x0 y0 z1 p0 q0 r1 (Nat.add H1 g1) s sm Ma Mb Mc fun v1 s sm Ma Mb Mc => ly2 one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 s sm Ma Mb Mc
def ly1W (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) (v0 s sm Ma Mb Mc : Nat) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerUF H one h Wa Wb Wc ra rb rc' x0 y0 z1 p0 q0 r1 (Nat.add H1 g1) s sm Ma Mb Mc fun v1 s sm Ma Mb Mc => ly2F one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 v1 s sm Ma Mb Mc
theorem ly1W_eq : ly1W = ly1 := by unfold ly1W ly1; rw [ly2F_eq, cornerUF_eq]; rfl
set_option maxRecDepth 100000 in
flat% ly1 35 [ly2, ly3, ly4, ly5, ly6, ly7, ly8, cornerV, cor2V, cor3, cor4, qa, qc, lx, mnN, mxN, lin3, rt, rt1, rt2, angV, ang2, ang3, ang4, corr, ends, tmx]
theorem ly1F_eq : ly1F = ly1 := (by flat_rfl : ly1F = ly1W).trans ly1W_eq
def tri2W (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz s P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerUF H one h Wa Wb Wc ra rb rc x0 y0 z0 p0 q0 r0 (Nat.add H1 g0) s 1152921504606846976 0 0 0 fun v0 s sm Ma Mb Mc => ly1F one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 s sm Ma Mb Mc
def tri2X (one h Wa Wb Wc : Nat) (ra rb rc ra' rb' rc' : Rf) (H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz s P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) : Bool :=
  let p0 := Nat.mul x0 x0; let p1 := Nat.mul x1 x1; let q0 := Nat.mul y0 y0; let q1 := Nat.mul y1 y1; let r0 := Nat.mul z0 z0; let r1 := Nat.mul z1 z1; let Zr := Nat.add (Nat.mul 4294967296 (Nat.add (Nat.add Wa Wb) Wc)) Q0; let g0 := Nat.add H1 H1; let g1 := Nat.add H1 Lz; let g2 := Nat.add Ly H1; let g3 := Nat.add Ly Lz;
  cornerV ⟨H, one, h, Wa, Wb, Wc, ra, rb, rc⟩ x0 y0 z0 p0 q0 r0 (Nat.add H1 g0) s 1152921504606846976 0 0 0 fun v0 s sm Ma Mb Mc => ly1 one h Wa Wb Wc ra rb rc ra' rb' rc' H H1 Q0 x0 x1 y0 y1 z0 z1 Aa Ab Ac Lx Ly Lz P N k v0 s sm Ma Mb Mc
theorem tri2W_eq : tri2W = tri2X := by unfold tri2W tri2X; rw [ly1F_eq, cornerUF_eq]; rfl
theorem tri2X_eq : tri2X = tri2V := rfl
theorem tri2VF_eq : tri2VF = tri2V := ((by flat_rfl : tri2VF = tri2W).trans tri2W_eq).trans tri2X_eq
/-! ## lists: the same functions by the recursors, without the compiled recursion (which costs about 40 microseconds a step in the kernel) -/

/-- `List.getD` -/
def nth {α : Type} (l : List α) (i : Nat) (d : α) : α := List.rec (motive := fun _ => Nat → α) (fun _ => d) (fun a _ ih i => Nat.rec (motive := fun _ => α) a (fun m _ => ih m) i) l i
theorem nth_eq {α : Type} (l : List α) (i : Nat) (d : α) : l.getD i d = nth l i d := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i
theorem fc_e {α : Type} (e : Nat) (f : Nat → α) : fc e f = f e := rfl

def getIV (st : List Iv) (i : Nat) (k : Nat → Nat → Bool) : Bool := Iv.rec (motive := fun _ => Bool) (fun a b => k a b) (nth st i ⟨0, 0⟩)
def getRV (tab : List Rf) (i : Nat) (k : Rf → Bool) : Bool := Rf.rec (motive := fun _ => Bool) (fun C S al n0 d0 o => k ⟨C, S, al, n0, d0, o⟩) (nth tab i ⟨0, 0, 0, 0, 0, false⟩)
theorem getIV_eq : getI = getIV := by funext st i k; unfold getI getIV; rw [nth_eq]; rfl
theorem getRV_eq : getR = getRV := by funext st i k; unfold getR getRV; rw [nth_eq]
def triV (F : TriF) (o : Cst) (tab : List Rf) (cw ca cl : List Nat) (st : List Iv) (t : Tr) (j s P N : Nat) (k : Rec → Rec → Rec → Nat → Nat → Nat → Bool) : Bool :=
  getIV st t.x fun x0 x1 => getIV st t.y fun y0 y1 => getIV st t.z fun z0 z1 =>
  nd (okI ⟨x0, x1⟩) <| nd (okI ⟨y0, y1⟩) <| nd (okI ⟨z0, z1⟩) <|
  side o t.f (nth cl t.x 0) fun Lx => side o t.g (nth cl t.y 0) fun Ly => side o t.h (nth cl t.z 0) fun Lz =>
  getRV tab (Nat.mod j 16) fun ra => getRV tab (Nat.mod (Nat.div j 16) 16) fun rb => getRV tab (Nat.mod (Nat.div j 256) 16) fun rc =>
  getRV tab (Nat.mod (Nat.div j 4096) 16) fun ra' => getRV tab (Nat.mod (Nat.div j 65536) 16) fun rb' => getRV tab (Nat.mod (Nat.div j 1048576) 16) fun rc' =>
  F o.one o.h (nth cw t.a 0) (nth cw t.b 0) (nth cw t.c 0) ra rb rc ra' rb' rc' o.H o.H1 o.Q0 x0 x1 y0 y1 z0 z1 (nth ca t.a 0) (nth ca t.b 0) (nth ca t.c 0) Lx Ly Lz s P N k
theorem triV_eq : tri = triV := by funext F o tab cw ca cl st t j s P N k; unfold tri triV; simp only [getIV_eq, getRV_eq, nth_eq, fc_e]
def trisV (F : TriF) (o : Cst) (tab : List Rf) (cw ca cl : List Nat) (st : List Iv) (T : List Tr) (j s P N : Nat) (k : List Rec → Nat → Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → (List Rec → Nat → Nat → Bool) → Bool) (fun _ _ P N k => k [] P N)
    (fun t _ ih j s P N k => triV F o tab cw ca cl st t (Nat.mod j 16777216) s P N fun ex ey ez s P N => fc (Nat.shiftRight j 24) fun j => ih j s P N fun R P N => k (ex :: ey :: ez :: R) P N) T j s P N k
theorem trisV_eq : tris = trisV := by unfold tris trisV; rw [triV_eq]

def newEndV (R : List Rec) (P N : Nat) (st : List Iv) (r : Nat) (p : Up) (k : Nat → Bool) : Bool :=
  let e := nth R p.p ⟨0, 0⟩; let d := nth st p.i ⟨0, 0⟩
  fc (gt r e.l) fun a => fc (gt r e.u) fun b => fc (gt r P) fun P => fc (gt r N) fun N => fc d.lo fun lo => fc d.hi fun hi =>
  Bool.rec (motive := fun _ => Bool)
    (nd (Nat.blt a b |>.not) <| fc (Nat.mul 1073741824 (Nat.sub a b)) fun g => fc (Nat.add P g) fun U => nd (Nat.blt N U) <| fc (Nat.sub U N) fun U => nd (Nat.ble U g) <|
      fc (Nat.add lo (Nat.div (Nat.mul (Nat.sub hi lo) U) g)) k)
    (nd (Nat.blt b a |>.not) <| fc (Nat.mul 1073741824 (Nat.sub b a)) fun g => fc (Nat.add P g) fun U => nd (Nat.blt N U) <| fc (Nat.sub U N) fun U => nd (Nat.ble U g) <|
      fc (Nat.sub hi (Nat.div (Nat.mul (Nat.sub hi lo) U) g)) k) p.s
theorem newEndV_eq : newEnd = newEndV := by funext R P N st r ⟨p, i, s⟩ k; unfold newEnd newEndV; simp only [nth_eq]; cases s <;> rfl
def setLoV (st : List Iv) (i v : Nat) : List Iv := List.rec (motive := fun _ => Nat → List Iv) (fun _ => []) (fun d l ih i => Nat.rec (motive := fun _ => List Iv) (⟨v, d.hi⟩ :: l) (fun m _ => d :: ih m) i) st i
def setHiV (st : List Iv) (i v : Nat) : List Iv := List.rec (motive := fun _ => Nat → List Iv) (fun _ => []) (fun d l ih i => Nat.rec (motive := fun _ => List Iv) (⟨d.lo, v⟩ :: l) (fun m _ => d :: ih m) i) st i
theorem setLoV_eq : setLo = setLoV := by
  funext st i v
  induction st generalizing i with
  | nil => rfl
  | cons d l ih => cases i with
    | zero => rfl
    | succ i => exact congrArg (d :: ·) (ih i)
theorem setHiV_eq : setHi = setHiV := by
  funext st i v
  induction st generalizing i with
  | nil => rfl
  | cons d l ih => cases i with
    | zero => rfl
    | succ i => exact congrArg (d :: ·) (ih i)
def updV (st : List Iv) (p : Up) (v : Nat) : List Iv := Bool.rec (motive := fun _ => List Iv) (setLoV st p.i v) (setHiV st p.i v) p.s
theorem updV_eq : upd = updV := by funext st ⟨p, i, s⟩ v; unfold upd updV; rw [setLoV_eq, setHiV_eq]; cases s <;> rfl
def newEndsV (R : List Rec) (P N : Nat) (st0 : List Iv) (L : List Up) (r : Nat) (st : List Iv) (k : List Iv → Bool) : Bool :=
  List.rec (motive := fun _ => Nat → List Iv → Bool) (fun _ st => k st) (fun p _ ih r st => newEndV R P N st0 r p fun v => ih (Nat.add r 1) (updV st p v)) L r st
theorem newEndsV_eq (R : List Rec) (P N : Nat) (st0 : List Iv) (L : List Up) (r : Nat) (st : List Iv) (k : List Iv → Bool) : newEnds R P N st0 L r st k = newEndsV R P N st0 L r st k := by
  induction L generalizing r st with
  | nil => rfl
  | cons p l ih => exact (by rw [newEnds, newEndV_eq, updV_eq]; exact congrArg _ (funext fun v => ih _ _) : newEnds R P N st0 (p :: l) r st k = newEndV R P N st0 r p fun v => newEndsV R P N st0 l (Nat.add r 1) (updV st p v) k)
def stCV (l : List Iv) (k : List Iv → Bool) : Bool :=
  List.rec (motive := fun _ => (List Iv → Bool) → Bool) (fun k => k []) (fun d _ ih k => fc d.lo fun a => fc d.hi fun b => ih fun l => k (⟨a, b⟩ :: l)) l k
theorem stCV_eq (l : List Iv) (k : List Iv → Bool) : stC l k = stCV l k := by
  induction l generalizing k with
  | nil => rfl
  | cons d l ih => exact ih _

/-- the lane numbers of the line or edge whose bits begin at `s`, 14 bits -/
def colV (s : Nat) (rows : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun W _ ih => Nat.add (Nat.mod (Nat.shiftRight W s) 16384) (Nat.mul 1461501637330902918203684832716283019655932542976 ih)) rows
theorem colV_eq (v : Nat) (rows : List Nat) : col 14 v rows = colV (Nat.mul 14 v) rows := by
  induction rows with
  | nil => rfl
  | cons W l ih => rw [col, ih]; rfl
def colsV (H h1 : Nat) (rows L : List Nat) (k : List Nat → List Nat → Nat → Bool) : Bool :=
  List.rec (motive := fun _ => (List Nat → List Nat → Nat → Bool) → Bool) (fun k => k [] [] 0)
    (fun v _ ih k => fc (Nat.mul 14 v) fun s => fc (colV s rows) fun c => absW H h1 c fun a => ih fun cs as S => fc (Nat.add S c) fun S => k (c :: cs) (a :: as) S) L k
theorem colsV_eq (H h1 : Nat) (rows L : List Nat) (k : List Nat → List Nat → Nat → Bool) : cols H h1 14 rows L k = colsV H h1 rows L k := by
  induction L generalizing k with
  | nil => rfl
  | cons v l ih => rw [cols, colV_eq]; exact congrArg (absW H h1 (colV (Nat.mul 14 v) rows)) (funext fun a => ih _)
def colsLV (s : Nat) (rows L : List Nat) (k : List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun v _ ih k => fc (Nat.mul 14 v) fun b => fc (Nat.mul s (colV b rows)) fun c => ih fun cs => k (c :: cs)) L k
theorem colsLV_eq (s : Nat) (rows L : List Nat) (k : List Nat → Bool) : colsL 14 s rows L k = colsLV s rows L k := by
  induction L generalizing k with
  | nil => rfl
  | cons v l ih => rw [colsL, colV_eq]; exact ih _
def onesV (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add 1 (Nat.mul 1461501637330902918203684832716283019655932542976 ih)) l
theorem onesV_eq (l : List Nat) : ones l = onesV l := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [ones, ih]; rfl

/-- `Stp.run`, faster in the kernel -/
def Stp.runF (G : Geo) (tab : List Rf) (p : Stp) (st : List Iv) (k : List Iv → Bool) : Bool :=
  nd (Nat.ble p.s 40) <| nd (Nat.ble p.rows.length 256) <| nd (Nat.ble p.ups.length p.rows.length) <| nd (Nat.ble G.n 32) <| nd (Nat.ble G.T.length 64) <| nd (upsOk G.T p.ups) <|
  fc (onesV p.rows) fun one => fc (Nat.mul HB one) fun H => fc (Nat.mul 8192 one) fun h1 => fc (Nat.pow 2 p.s) fun s2 =>
  colsV H h1 p.rows (List.range G.n) fun cw ca SF => colsLV s2 p.rows (List.range' G.n G.E) fun cl =>
  fc (Nat.mul s2 h1) fun H1 => fc (Nat.mul 1152815951490580480 one) fun Q0 =>
  trisV tri2VF ⟨H, one, 8192, H1, Q0, 0⟩ tab cw ca cl st G.T p.j 288230376151711744 0 0 fun R P N =>
  fc (Nat.add (Nat.mul 1073741824 P) (Nat.mul (Nat.mul (Nat.mul G.n 8192) 28976077832308491369) one)) fun P =>
  fc (Nat.add (Nat.add N (Nat.mul 28976077832308491370 SF)) (Nat.mul (Nat.mul (Nat.mul G.T.length 1073741824) (Nat.add 1152921504606846976 (Nat.mul 24576 s2))) one)) fun N =>
  Bool.rec (motive := fun _ => Bool) (newEndsV R P N st p.ups 0 st fun st => stCV st k) (fc (gt (Nat.sub p.rows.length 1) P) fun a => fc (gt (Nat.sub p.rows.length 1) N) fun b => Nat.blt b a) p.dead
theorem Stp.runF_eq : Stp.runF = Stp.run := by
  funext G tab ⟨s, j, rows, ups, d⟩ st k
  unfold Stp.runF Stp.run Stp.runW
  rw [← tri2V_eq, ← tri2VF_eq]
  simp only [colsV_eq, colsLV_eq, onesV_eq, trisV_eq, newEndsV_eq, stCV_eq]
  cases d <;> rfl
/-- `walk`, faster in the kernel -/
def walkF (G : Geo) (tab : List Rf) (qs : List Quad) (regs : List (List Iv)) (t : Nd) (st : List Iv) : Bool := walkW (Stp.runF G tab) qs regs t st
theorem walkF_eq : walkF = walk := by unfold walkF walk; rw [Stp.runF_eq]
end Lines.TriS
