module

public meta import Lean.Elab.Command
public meta import Lean.Compiler.NoncomputableAttr
public import Tammes.CertBlkK

/-! # Tables in blocks, computed with few imports

`blk_lite n s t rows` declares the table with the rows `rows` in blocks of `s` levels, `L : List Blk.Bk`; the extreme values of the neighbours are computed here. Modules with such a table need neither Mathlib nor all of Lean, so many files with certificates can be checked at the same time on one
machine. This program is not trusted: the kernel compares the table with the rows (`segs` in `Tammes/CertBlkTabK.lean`). -/

public meta section
open Lean Elab Command

namespace Tammes.CertK.Blk.Lite

partial def natVal (env : Environment) (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | .const c _ => (env.find? c).bind fun i => i.value?.bind (natVal env)
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then natVal env (e.getArg! 1) else none
partial def readL (env : Environment) (e : Expr) (a : Array Nat) : Option (Array Nat) :=
  match e.consumeMData with
  | .letE _ _ v b _ => readL env (b.instantiate1 v) a
  | .const c _ => if c == ``List.nil then some a else (env.find? c).bind fun i => i.value?.bind fun v => readL env v a
  | e => if e.isAppOfArity ``List.cons 3 then (natVal env (e.getArg! 1)).bind fun x => readL env (e.getArg! 2) (a.push x)
    else if e.isAppOfArity ``List.nil 1 then some a else none
def decl (nm : Name) (t v : Expr) : CommandElabM Unit := do
  let nm := (← getCurrNamespace) ++ nm
  liftCoreM <| addDecl (.defnDecl { name := nm, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })
  modifyEnv fun env => addNoncomputable env nm
partial def join (a : Array Nat) (i j : Nat) : Nat :=
  if j ≤ i then 0 else if j = i + 1 then a[i]! else let k := (i + j) / 2; join a i k + (join a k j) <<< (36 * (k - i))
/-- the entries of a row as integers -/
def ent (n r : Nat) : Array Int := ((List.range (1 + 21 * n)).map fun j => (((r >>> (40 * j)) % 1099511627776 : Nat) : Int) - 274877906944).toArray

elab "blk_lite " n:num s:num t:num rows:ident : command => do
  let n := n.getNat; let s := s.getNat; let t := t.getNat
  let nat := mkConst ``Nat
  let env ← getEnv
  let nm ← liftCoreM <| realizeGlobalConstNoOverload rows
  let some R := readL env (mkConst nm) #[] | throwError "rows"
  let ns ← getCurrNamespace
  let off : Int := 262144
  let R := R.map (ent n)
  let K := R.size
  -- largest and smallest values of the neighbours
  let ext (c : Nat) (big : Bool) : Array (Array Int) := ((List.range K).map fun a => ((List.range n).map fun i => Id.run do
    let mut u := R[a]![1 + 21 * i + c]!
    for a' in [a - 1:min K (a + 2)] do
      for i' in [i - 1:min n (i + 2)] do
        u := (if big then max else min) u (R[a']![1 + 21 * i' + c]!)
    return u).toArray).toArray
  let U := (ext 7 true).map fun r => r.map fun x => min 4095 (max 0 (x / 64))
  let Lo := (ext 8 false).map fun r => r.map fun x => min 3072 (max 0 (-((-x) / 64)))
  -- the functions of (level, place): AU AL XU XL NU QU QL R
  let f (c k i : Nat) : Nat := (match c with
    | 0 => off + R[k]![1 + 21 * i + 5]! | 1 => off - R[k]![1 + 21 * i + 6]! | 2 => off + R[k]![1 + 21 * i + 7]! | 3 => off - R[k]![1 + 21 * i + 8]!
    | 4 => off + R[k]![1 + 21 * i + 9]! | 5 => off + R[k]![1 + 21 * i + 11]! | 6 => off - R[k]![1 + 21 * i + 12]!
    | _ => U[k]![i]! + 262144 * (4095 - Lo[k]![i]!)).toNat
  let F : Array (Array (Array Nat)) := ((List.range 8).map fun c => ((List.range K).map fun k => ((List.range n).map fun i => f c k i).toArray).toArray).toArray
  let mut cs : Array Name := #[]
  let mut tot := 0
  for k0 in [0:(K + s - 1) / s] do
    for i0 in [0:(n + t - 1) / t] do
      let mut node : Array (Nat × Nat × Nat) := #[]
      for k in [s * k0:min K (s * k0 + s)] do
        for i in [t * i0:min n (t * i0 + t)] do
          for j in [0:n - i] do node := node.push (k, i, j)
      let id := cs.size
      let mut sd : Array Expr := #[]
      for v in [0, 1, 2] do
        let mut es : Array Expr := #[]
        for c in [0:8] do
          let nm := .mkSimple s!"t{id}_{v}_{c}"
          decl nm nat (mkRawNatLit (join (node.map fun (k, i, j) => F[c]![k]![if v = 0 then i else if v = 1 then j else n - 1 - i - j]!) 0 node.size))
          es := es.push (mkConst (ns ++ nm))
        let nm := .mkSimple s!"s{id}_{v}"; decl nm (mkConst ``Sd) (mkAppN (mkConst ``Sd.mk) es); sd := sd.push (mkConst (ns ++ nm))
      let o := join (node.map fun _ => 1) 0 node.size
      decl (.mkSimple s!"o{id}") nat (mkRawNatLit o); decl (.mkSimple s!"h{id}") nat (mkRawNatLit (34359738368 * o)); decl (.mkSimple s!"u{id}") nat (mkRawNatLit (34359869440 * o))
      decl (.mkSimple s!"k{id}") (mkConst ``Bk) (mkAppN (mkConst ``Bk.mk) (sd ++ #[mkConst (ns ++ .mkSimple s!"o{id}"), mkConst (ns ++ .mkSimple s!"h{id}"), mkConst (ns ++ .mkSimple s!"u{id}")]))
      cs := cs.push (ns ++ .mkSimple s!"k{id}"); tot := tot + node.size
  let ty := mkConst ``Bk
  decl `L (mkApp (mkConst ``List [.zero]) ty) (cs.toList.foldr (fun a l => mkApp3 (mkConst ``List.cons [.zero]) ty (mkConst a) l) (mkApp (mkConst ``List.nil [.zero]) ty))
  logInfo m!"{cs.size} blocks, {tot} lanes"
end Tammes.CertK.Blk.Lite
