module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Prices
public import DiskCovering.N30.Lower.Classification.ThreeFan.Rods

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Bands
abbrev Shape := Fin 9
def a (s : Shape) := if s.val<7 then 2 else 3
def b (s : Shape) := if s.val<5 then s.val else (s.val-5)%2+1
def c (s : Shape) := if 5≤s.val ∧ s.val<7 then 4 else 3
def colour (s : Shape) (i : I) : Fin 3 :=
  if i.val<a s then 0 else if a s+b s ≤ i.val ∧ i.val<a s+b s+c s then 2 else 1
def leaf (j : Fin 4) : Fin 3 := if j.val<2 then 0 else 2
def port (s : Shape) (j : Fin 4) : I := Fin.ofNat 9
  (if j=0 then 0 else if j=1 then a s else if j=2 then a s+b s else a s+b s+c s)
def rawFace (paint : I→Fin 3) (ports : Fin 4→I) (j : Fin 13) (k : Fin 3) : Fin 12 :=
  if h : j.val<9 then
    let i : I:=⟨j.val,h⟩
    if k=0 then DiskCovering.N30.Lower.Classification.ThreeFan.shell i else if k=1 then DiskCovering.N30.Lower.Classification.ThreeFan.shell (finRotate 9 i) else DiskCovering.N30.Lower.Classification.ThreeFan.deep (paint i)
  else
    let h : Fin 4:=⟨j.val-9,by omega⟩
    if k=2 then DiskCovering.N30.Lower.Classification.ThreeFan.shell (ports h) else if h.val<2 then DiskCovering.N30.Lower.Classification.ThreeFan.deep k else DiskCovering.N30.Lower.Classification.ThreeFan.deep (k+1)
abbrev face (s : Shape) := rawFace (colour s) (port s)
def faceWires (labels : Fin 13→Fin 3→Fin 12) (e : Fin 57) : Fin 34×Fin 34 :=
  if h : e.val<18 then
    let i : I:=⟨e.val/2,by omega⟩
    (DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode i,DiskCovering.N30.Lower.Classification.ThreeFan.siteNode (DiskCovering.N30.Lower.Classification.ThreeFan.shell (if e.val%2=0 then i else finRotate 9 i)))
  else
    let j : Fin 13:=⟨(e.val-18)/3,by omega⟩
    let k : Fin 3:=⟨(e.val-18)%3,by omega⟩
    (DiskCovering.N30.Lower.Classification.ThreeFan.faceNode j,DiskCovering.N30.Lower.Classification.ThreeFan.siteNode (labels j k))
abbrev wires (paint : I→Fin 3) (ports : Fin 4→I) := faceWires (rawFace paint ports)
abbrev edge (s : Shape) := wires (colour s) (port s)
end DiskCovering.N30.Lower.Classification.EighteenFan.Bands
