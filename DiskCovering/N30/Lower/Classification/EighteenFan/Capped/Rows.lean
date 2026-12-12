module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Angles
public import DiskCovering.N30.Lower.Classification.EighteenFan.Bands.Net
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Capped
open DiskCovering.N30.Lower.Classification.EighteenFan.Five TwoFan.Prices.Radial TwoFan.Radial.Prices
open scoped BigOperators

abbrev Shape := Fin 5
def runs : Shape→ℕ×ℕ×ℕ := ![(3,0,3),(3,3,3),(3,1,4),(2,0,4),(2,3,4)]
def paint (s : Shape) (i : I) : Fin 3 :=
  let (a,b,c):=runs s
  if i.val<a then 0 else if a+b ≤ i.val ∧ i.val<a+b+c then 2 else 1
def ports (s : Shape) (j : Fin 4) : I :=
  let (a,b,c):=runs s
  Fin.ofNat 9 (if j=0 then 0 else if j=1 then a else if j=2 then a+b else a+b+c)
abbrev wires (s : Shape) := DiskCovering.N30.Lower.Classification.EighteenFan.Bands.wires (paint s) (ports s)

def readAt (data : Array Int) (offset : ℕ) : DiskCovering.N30.Lower.Classification.EighteenFan.Five.Stress 57 :=
  let atI := fun k => data.getD (offset+k) 0
  { fx:=fun j=>atI j.val, fy:=fun j=>atI (57+j.val), capRod:=fun j=>atI (114+j.val),
    multiplicity:=fun j=>atI (171+j.val), touch:=fun j=>atI (180+j.val),
    axisX:=fun j=>atI (189+j.val),axisY:=fun j=>atI (198+j.val),rate:=atI 207 }

def readStress (data : Array Int) (r : Role) := readAt data (208*r.val)

structure Checked (s : Shape) (r : Role) (c : Stress 57) : Prop where
  co : Components (n:=25) (wires s) c
  directions : Directions r c
  geometry : Geometry (n:=25) (wires s) c
  rate0 : 0≤c.rate
  paid : ∀j k : I,j≠k →
    (∑e,(c.capRod e:ℚ))+3500≤L*(∑i,(c.multiplicity i:ℚ)*quote r i (j,k))+
      (c.rate:ℚ)*supply r+∑i,bonus r c i

end DiskCovering.N30.Lower.Classification.EighteenFan.Capped
