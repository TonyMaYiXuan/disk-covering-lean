module

public import DiskCovering.N29.Lower.Residual.Bridge.TerminalPrice
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian
open Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped Classical
noncomputable section

abbrev Entry := ℤ×ℤ
abbrev Table := Array (Array Entry)
def work : ℤ := 2^224
def grid : ℤ := 10^12
def order (j : N) : N := if h : j.val<55 then ⟨17+j.val,by omega⟩ else ⟨j.val-55,by omega⟩
def read (a : Table) (i j : ℕ) : Entry := (a.getD i #[]).getD j (0,0)
def quantize (v : ℚ) := (v.num*work)/(v.den:ℤ)

/-- A proposed boundary matrix only. The independent joint-form checker
subsequently validates all 144 real coordinates against the actual row. -/
@[no_expose] def initialFrom (wL : Terms 72) (m : ℚ) : Table := Id.run do
  let mut rows := Array.replicate 144 (Array.replicate 144 (0 : ℚ))
  for (q, a) in wL do
    match a with
    | .sq u v =>
      let u1 := u.val; let u2 := 72 + u1; let v1 := v.val; let v2 := 72 + v1
      let add (m : Array (Array ℚ)) (r c : Nat) (val : ℚ) :=
        let row := m.getD r #[]
        m.set! r (row.set! c (row.getD c 0 + val))
      rows := add rows u1 u1 q; rows := add rows u2 u2 q
      rows := add rows v1 v1 q; rows := add rows v2 v2 q
      rows := add rows u1 v1 (-q); rows := add rows v1 u1 (-q)
      rows := add rows u2 v2 (-q); rows := add rows v2 u2 (-q)
    | .scalar u v =>
      let u1 := u.val; let u2 := 72 + u1; let v1 := v.val; let v2 := 72 + v1
      let add (m : Array (Array ℚ)) (r c : Nat) (val : ℚ) :=
        let row := m.getD r #[]
        m.set! r (row.set! c (row.getD c 0 + val))
      rows := add rows u1 v1 (q / 2); rows := add rows v1 u1 (q / 2)
      rows := add rows u2 v2 (q / 2); rows := add rows v2 u2 (q / 2)
    | .determinant u v =>
      let u1 := u.val; let u2 := 72 + u1; let v1 := v.val; let v2 := 72 + v1
      let add (m : Array (Array ℚ)) (r c : Nat) (val : ℚ) :=
        let row := m.getD r #[]
        m.set! r (row.set! c (row.getD c 0 + val))
      rows := add rows u1 v2 (q / 2); rows := add rows v2 u1 (q / 2)
      rows := add rows u2 v1 (-q / 2); rows := add rows v1 u2 (-q / 2)
  return Array.ofFn fun a : N => Array.ofFn fun b : N =>
    let ai := (order a).val; let bi := (order b).val
    (quantize ((rows.getD ai #[]).getD bi 0 / m),
      quantize (-((rows.getD ai #[]).getD (72 + bi) 0) / m))

@[no_expose] def initial (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) : Table :=
  initialFrom (weighted i k) (mass k)

def stepAt (size : ℕ) (a : Table) (k : ℕ) : Option Table := Id.run do
  let d := (read a k k).1
  if d≤0 then return none
  let mut out := a
  for i in [k+1:size] do
    let (u,v) := read a k i
    let mut row := out.getD i #[]
    for j in [i:size] do
      let (x,y) := read a k j
      let (r,s) := read a i j
      let re := r-(u*x+v*y)/d
      let im := if i=j then 0 else s-(u*y-v*x)/d
      row := row.set! j (re,im)
    out := out.set! i row
  return some out

def step := stepAt 72

@[no_expose] def runFrom (wL : Terms 72) (m : ℚ) : Option Table := (List.range 55).foldlM step (initialFrom wL m)

def run (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) : Option Table := runFrom (weighted i k) (mass k)
def price (a : Table) (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair) : ℚ×ℚ :=
  if p.1<p.2 then
    let (x,y) := read a (55+p.1.val) (55+p.2.val)
    ((((-2*x*grid)/work:ℤ):ℚ)/(grid:ℚ),(((-2*y*grid)/work:ℤ):ℚ)/(grid:ℚ))
  else (0,0)

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal.Gaussian
