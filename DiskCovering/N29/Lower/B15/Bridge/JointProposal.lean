module

public import DiskCovering.N29.Lower.B15.Bridge.JointPrice
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.Gaussian
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped Classical
noncomputable section

abbrev Entry := ℤ×ℤ
abbrev Table := Array (Array Entry)
def work : ℤ := 2^224
def grid : ℤ := 10^12
def order (j : N) : N := if h : j.val<53 then ⟨15+j.val,by omega⟩ else ⟨j.val-53,by omega⟩
def read (a : Table) (i j : ℕ) : Entry := (a.getD i #[]).getD j (0,0)
def quantize (v : ℚ) := (v.num*work)/(v.den:ℤ)

/-- A proposed boundary matrix only. The independent joint-form checker
subsequently validates all 136 real coordinates against the actual row. -/
def initial (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) (k : Key) : Table := Id.run do
  let (qden, B) := buildIntMatrix 68 (weighted i k)
  let m := mass k
  let numScale := (m.den : ℤ) * work
  let denScale := qden * m.num
  return Array.ofFn fun a : N =>
    let ra := B.getD (order a).val #[]
    Array.ofFn fun b : N =>
      let xb := (order b).val
      let yb := 68 + xb
      ((ra.getD xb 0 * numScale) / denScale, (-(ra.getD yb 0) * numScale) / denScale)

def step (a : Table) (k : ℕ) : Option Table := Id.run do
  let d := (read a k k).1
  if d≤0 then return none
  let mut out := a
  for i in [k+1:68] do
    let (u,v) := read a k i
    let mut row := out.getD i #[]
    for j in [i:68] do
      let (x,y) := read a k j
      let (r,s) := read a i j
      let re := r-(u*x+v*y)/d
      let im := if i=j then 0 else s-(u*y-v*x)/d
      row := row.set! j (re,im)
    out := out.set! i row
  return some out

def run (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) (k : Key) : Option Table := (List.range 53).foldlM step (initial i k)
def price (a : Table) (p : Plain.Net.Pair) : ℚ×ℚ :=
  if p.1<p.2 then
    let (x,y) := read a (53+p.1.val) (53+p.2.val)
    ((((-2*x*grid)/work:ℤ):ℚ)/(grid:ℚ),(((-2*y*grid)/work:ℤ):ℚ)/(grid:ℚ))
  else (0,0)

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.Gaussian
