module

public import DiskCovering.N30.Lower.Classification.TwoFan.RadialCost
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeFan

def anchorNode (i : Fin 9) : Fin 34 := ⟨i.val,by omega⟩
def shellNode (i : Fin 9) : Fin 34 := ⟨9+i.val,by omega⟩
def siteNode (v : Fin 12) : Fin 34 := ⟨9+v.val,by omega⟩
def faceNode (j : Fin 13) : Fin 34 := ⟨21+j.val,by omega⟩
def shell (i : Fin 9) : Fin 12 := ⟨i.val,by omega⟩
def deep (i : Fin 3) : Fin 12 := ⟨9+i.val,by omega⟩

/-- The nine DSS faces, the three outer faces on the deep edges, and the central DDD. -/
def face (j : Fin 13) (k : Fin 3) : Fin 12 :=
  if h : j.val<9 then
    let i : Fin 9:=⟨j.val,h⟩
    if k=0 then deep ⟨j.val/3,by omega⟩ else if k=1 then shell i else shell (finRotate 9 i)
  else if h' : j.val<12 then
    let i : Fin 3:=⟨j.val-9,by omega⟩
    if k=0 then deep i else if k=1 then deep (finRotate 3 i)
      else shell ⟨(3*(i.val+1))%9,Nat.mod_lt _ (by decide)⟩
  else deep k

/-- Each outside witness has two shell rods. Each original core witness has
three rods to its original centers. Both blocks retain the order of the faces. -/
def rod (e : Fin 57) : Fin 34 × Fin 34 :=
  if h : e.val<18 then
    let i : Fin 9:=⟨e.val/2,by omega⟩
    (anchorNode i,shellNode (if e.val%2=0 then i else finRotate 9 i))
  else
    let j : Fin 13:=⟨(e.val-18)/3,by omega⟩
    let k : Fin 3:=⟨(e.val-18)%3,Nat.mod_lt _ (by decide)⟩
    (faceNode j,siteNode (face j k))

end DiskCovering.N30.Lower.Classification.ThreeFan
