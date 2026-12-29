module

public meta import Tammes.GenText
public import Lines.GenEndK

/-! # Compressed data of the searches for lines

`gen_data "…"` declares the data of a file. The string is a deflate stream in base 64 as in `Tammes/GenText.lean` (`Tammes.Text.inflate`), the unpacked bytes are records. `v` is a number with 7 bits
a byte, lowest first, the last byte below 128; `b` is `v` = number of bytes and the bytes, lowest first.
* `N`, name, `b`: the number `name`;
* `C`, name, `b b b b b`: the state `name : Cut`;
* `T`, name, `v` = number of tokens, `v` for every token: the list `name` of numbers with 50 tokens of 64 bits each.


Names are 1 byte `l` and `l` characters. This program only writes numerals; the kernel checks every theorem about them. -/

public meta section
open Lean Elab Command
namespace Lines.Gen.Text
open Tammes.Text (inflate num natE natsE declare)

partial def vnum (b : ByteArray) (p : Nat) (s : Nat := 0) (a : Nat := 0) : Nat × Nat :=
  let x := (b.get! p).toNat
  if x < 128 then (a + x <<< s, p + 1) else vnum b (p + 1) (s + 7) (a + (x - 128) <<< s)

/-- the tokens from the byte `p` on, 50 in a number -/
partial def toks (b : ByteArray) (k p i acc : Nat) (out : Array Nat) : Nat × Array Nat :=
  if k == 0 then (p, if i == 0 then out else out.push acc) else
    let (t, p) := vnum b p
    let acc := acc + t <<< (64 * i)
    if i == 49 then toks b (k - 1) p 0 0 (out.push acc) else toks b (k - 1) p (i + 1) acc out

partial def records (b : ByteArray) (p : Nat) : CommandElabM Unit := do
  if p ≥ b.size then return
  let l := (b.get! (p + 1)).toNat
  let nm := String.fromUTF8! (b.extract (p + 2) (p + 2 + l))
  let q := p + 2 + l
  let big (q : Nat) : Nat × Nat := let (n, q) := vnum b q; (num b q (q + n), q + n)
  match (b.get! p).toNat with
  | 78 =>
    let (x, q) := big q
    declare natE nm (mkRawNatLit x)
    records b q
  | 67 =>
    let (k, q) := big q
    let (h, q) := big q
    let (z, q) := big q
    let (g, q) := big q
    let (s, q) := big q
    declare (mkConst ``Lines.Gen.Cut) nm (mkAppN (mkConst ``Lines.Gen.Cut.mk) (#[k, h, z, g, s].map mkRawNatLit))
    records b q
  | 84 =>
    let (n, q) := vnum b q
    let (q, S) := toks b n q 0 0 #[]
    declare (mkApp (mkConst ``List [0]) natE) nm (natsE S)
    records b q
  | _ => throwError "gen_data: unknown record at byte {p}"

syntax (name := genData) "gen_data " str : command

@[command_elab genData] def elabGenData : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  records (inflate s.toUTF8 {} ByteArray.empty) 0

end Lines.Gen.Text
