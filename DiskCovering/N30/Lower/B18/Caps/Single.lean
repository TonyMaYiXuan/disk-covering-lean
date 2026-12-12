module

public import DiskCovering.N30.Lower.B18.Caps.Balanced
meta import DiskCovering.N30.Lower.B18.Caps.Models

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap

open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels K10.B18Actual.TenOuter

/-- The bare shell order is 0,2,3,...,9. Four successive bare edges see
the degree-six deep site and the other five see the degree-seven site. -/
def bare (i : Nat) := if i%9=0 then 0 else i%9+1
def start (m : Fin 5) := (#[6,8,5,2,3] : Array Nat).getD m.val 0
def ports (m : Fin 5) := (bare (start m),bare (start m+4))
def deep (m : Fin 5) (i : Nat) := if (i+9-start m)%9<4 then 46 else 47
def shell (shift i : Nat) := 36+(i+10-shift)%10
def owner (shift j : Nat) := 18+(j+18-shift)%18

def steps (a b i : Fin 10) := 2-(if i=a then 1 else 0)-(if i=b then 1 else 0)
def «prefix» (a b : Fin 10) (i : Nat) := ((List.range i).map (fun j=>steps a b (Fin.ofNat 10 j))).sum
def receiver (a b : Fin 10) (j : Nat) :=
  ((List.range 10).find? (fun i=>decide (j<«prefix» a b (i+1)))).getD 0

def capRows (m : Fin 5) (s : Nat) : List (List Nat) :=
  let dss:=(List.range 9).map (fun i=>[shell s (bare i),shell s (bare (i+1)),deep m i])
  let p:=ports m
  let dds:=[[shell s (min p.1 p.2),46,47],[shell s (max p.1 p.2),46,47]]
  (if s=0 then dss++dds else dss.mergeSort++dds.mergeSort) ++ [[shell s 0,shell s 1,shell s 2]]

def faces (m : Fin 5) (a b : Fin 10) (s : Fin 10) : List (List Nat) :=
  let base:=«prefix» a b s.val
  let outside:=(List.range 18).map fun j=>
    [shell s.val (receiver a b ((j+base)%18)),18+j,18+(j+1)%18]
  let belt:=(List.range 10).map fun i=>
    let k:=(s.val+i)%10
    [36+i,owner base («prefix» a b (k+1)),36+(i+1)%10]
  outside++belt++capRows m s.val

def word (a b : Fin 10) : Word where
  width:=steps a b
  skip _ _:=false

def core (m : Fin 5) : Finset (Finset Site) :=
  ((capRows m 0).map (fun f=>(f.map (K10.B18Actual.TenFaceMap.decode ⟨0,0,false⟩)).toFinset)).toFinset

def raw (m : Fin 5) (a b : Fin 10) : Finset (Finset Site) :=
  let w:=word a b
  (core m ∪ Finset.univ.image (rimRow w)) ∪ Finset.univ.biUnion (fun i=>Finset.univ.biUnion (entryRows w i))

def frame (a b s : Fin 10) : K10.B18Actual.TenFaceMap.Frame :=
  ⟨Fin.ofNat 18 («prefix» a b s.val),s,false⟩

end DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap
