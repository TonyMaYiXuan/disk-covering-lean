module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Force

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Seven
abbrev Kind := Fin 4
abbrev V := Fin 28
abbrev Rod := Fin 45
def node (i : ℕ) : V := ⟨i%28,Nat.mod_lt _ (by decide)⟩
def live (d : Kind) (i : I) : Prop := i.val≠0 ∧ i.val≠d.val+1
instance (d : Kind) (i : I) : Decidable (live d i) := by unfold live;infer_instance
def shell (i : I) := node (9+i.val)
def radialSite (d : Kind) (i : I) := if live d i then shell i else node 18
def joint (i : I) := node (19+i.val)
def edge (d : Kind) (e : Rod) : V×V :=
  if e.val<18 then
    let i : I:=⟨e.val/2%9,Nat.mod_lt _ (by decide)⟩
    (node i.val,shell (if e.val%2=0 then i else finRotate 9 i))
  else
    let i : I:=⟨(e.val-18)/3%9,Nat.mod_lt _ (by decide)⟩
    let k:=(e.val-18)%3
    (joint i,if k=0 then radialSite d i else if k=1 then radialSite d (finRotate 9 i) else node 18)
end DiskCovering.N30.Lower.Classification.EighteenFan.Seven
