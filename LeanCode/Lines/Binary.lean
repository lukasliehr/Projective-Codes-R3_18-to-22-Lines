module

public meta import Lean.Elab.Term

/-!
# A list of large numbers from a binary file

`nats% "file"` is the list of the natural numbers that the file holds. The path is relative to the directory of the Lean
file. The file begins with the number of the numbers (4 bytes) and their lengths in bytes (8 bytes each); then the
numbers follow, without gaps, with the least significant byte first. A number of `n` bits needs `n / 8` bytes, half of what
hexadecimal digits need, and Lean does not parse a string.

The elaborator only produces `Nat` literals. It is not part of the trusted base: the kernel checks every theorem about
the resulting literals, which are stored in the compiled module.

This module is taken from the library Lean4CAP (module `CAPNumeral.Bin`).
-/

public meta section

open Lean Elab Term

namespace CAP.Transport

/-- The number in the bytes `b[lo], …, b[hi - 1]` for `hi - lo ≤ 8`, least significant byte first. -/
def leWord (b : ByteArray) (lo hi : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [lo:hi] do
    v := (v <<< 8) ||| (b.get! (lo + hi - 1 - i)).toUInt64
  return v

partial def leValue (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi - lo ≤ 8 then (leWord b lo hi).toNat
  else
    let mid := lo + (hi - lo + 1) / 2
    ((leValue b mid hi) <<< (8 * (mid - lo))) ||| leValue b lo mid

/-- The numbers `first, …, first + count - 1` of the file, or all numbers. -/
def readNats (s : String) (first : Nat) (count : Option Nat) : TermElabM (Array Expr) := do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let b ← IO.FS.readBinFile (dir / s)
  if b.size < 4 then throwError "nats%: the file is too short"
  let n := (leWord b 0 4).toNat
  let mut off := 4 + 8 * n
  if b.size < off then throwError "nats%: the file is too short"
  let last := match count with
    | some c => first + c
    | none => n
  if last > n then throwError "nats%: the file has only {n} numbers"
  let mut lits : Array Expr := #[]
  for i in [0:n] do
    let len := (leWord b (4 + 8 * i) (12 + 8 * i)).toNat
    if b.size < off + len then throwError "nats%: the file is too short"
    if first ≤ i && i < last then lits := lits.push (mkRawNatLit (leValue b off (off + len)))
    off := off + len
  if b.size != off then throwError "nats%: the file is too long"
  return lits

/-- `nats% "file"` is the list of the natural numbers in the file, and `nats% "file" i n` the list of the `n` numbers from the number `i`
on; the numbers are counted from 0. -/
syntax (name := natsBin) "nats% " str (num num)? : term

/-- `nat% "file" i` is the number `i` of the file. -/
syntax (name := natBin) "nat% " str num : term

@[term_elab natBin] def elabNatBin : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let some i := stx[2].isNatLit? | throwUnsupportedSyntax
  return (← readNats s i (some 1))[0]!

@[term_elab natsBin] def elabNatsBin : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let lits ← if stx[2].getNumArgs == 2 then do
      let some i := stx[2][0].isNatLit? | throwUnsupportedSyntax
      let some n := stx[2][1].isNatLit? | throwUnsupportedSyntax
      readNats s i (some n)
    else readNats s 0 none
  let nat := Lean.mkConst ``Nat
  return lits.foldr (fun a l => mkApp3 (Lean.mkConst ``List.cons [.zero]) nat a l) (mkApp (Lean.mkConst ``List.nil [.zero]) nat)

/-- `natss% "file" i [n, m, …]` is a list of lists: the `n` numbers from the number `i` on, the next `m` numbers, and so on. -/
syntax (name := natssBin) "natss% " str num "[" num,* "]" : term

@[term_elab natssBin] def elabNatssBin : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let some i := stx[2].isNatLit? | throwUnsupportedSyntax
  let ns := stx[4].getSepArgs.map fun t => (t.isNatLit?).getD 0
  let lits ← readNats s i (some (ns.foldl (· + ·) 0))
  let nat := Lean.mkConst ``Nat
  let nats := mkApp (Lean.mkConst ``List [.zero]) nat
  let mut off := 0
  let mut ls : Array Expr := #[]
  for n in ns do
    ls := ls.push ((lits.extract off (off + n)).foldr (fun a l => mkApp3 (Lean.mkConst ``List.cons [.zero]) nat a l) (mkApp (Lean.mkConst ``List.nil [.zero]) nat))
    off := off + n
  return ls.foldr (fun a l => mkApp3 (Lean.mkConst ``List.cons [.zero]) nats a l) (mkApp (Lean.mkConst ``List.nil [.zero]) nats)

/-- `natsss% "file" [[n, m, …], …]` is a list of tables: the numbers of the file in their order, cut into lists of the given lengths. The file is read once. -/
syntax (name := natsssBin) "natsss% " str "[" ("[" num,* "]"),* "]" : term

@[term_elab natsssBin] def elabNatsssBin : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let rows := stx[3].getSepArgs.map fun r => r[1].getSepArgs.map fun t => (t.isNatLit?).getD 0
  let lits ← readNats s 0 (some (rows.foldl (fun k r => r.foldl (· + ·) k) 0))
  let nat := Lean.mkConst ``Nat
  let nats := mkApp (Lean.mkConst ``List [.zero]) nat
  let natss := mkApp (Lean.mkConst ``List [.zero]) nats
  let list (t : Expr) (l : Array Expr) : Expr := l.foldr (fun a l => mkApp3 (Lean.mkConst ``List.cons [.zero]) t a l) (mkApp (Lean.mkConst ``List.nil [.zero]) t)
  let mut off := 0
  let mut ts : Array Expr := #[]
  for r in rows do
    let mut ls : Array Expr := #[]
    for n in r do
      ls := ls.push (list nat (lits.extract off (off + n)))
      off := off + n
    ts := ts.push (list nats ls)
  return list natss ts

/-- `recs% c "file" i n k` is the list of the `n` terms `c x₁ … xₖ`, for a constructor `c` with `k` numbers as arguments; the numbers are those of the file from the number `i` on. -/
syntax (name := recsBin) "recs% " ident str num num num : term

@[term_elab recsBin] def elabRecsBin : TermElab := fun stx _ => do
  let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let some s := stx[2].isStrLit? | throwUnsupportedSyntax
  let some i := stx[3].isNatLit? | throwUnsupportedSyntax
  let some n := stx[4].isNatLit? | throwUnsupportedSyntax
  let some k := stx[5].isNatLit? | throwUnsupportedSyntax
  let lits ← readNats s i (some (n * k))
  let t ← Meta.inferType (mkAppN (Lean.mkConst c) (Array.replicate k (mkRawNatLit 0)))
  let rs := (Array.range n).map fun j => mkAppN (Lean.mkConst c) (lits.extract (j * k) ((j + 1) * k))
  return rs.foldr (fun a l => mkApp3 (Lean.mkConst ``List.cons [.zero]) t a l) (mkApp (Lean.mkConst ``List.nil [.zero]) t)

end CAP.Transport
