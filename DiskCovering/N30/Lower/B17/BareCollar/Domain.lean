module

public import DiskCovering.N30.Lower.B15.Annulus.Rows
meta import DiskCovering.N30.Lower.B15.Annulus.Rows

@[expose] public section

namespace DiskCovering.N30.Lower.B17.BareCollar
open Geometry.Basic (length)

open B15.Annulus (Site site)
structure Shape where
  kind : Nat
  fans : List Nat
  deriving DecidableEq, Repr, Inhabited

def Shape.walk (s : Shape) : List Nat :=
  if s.kind=0 then [0,1,2] else if s.kind=1 then [0,1,2,1] else [0,1]

structure Face where
  a : Site
  b : Site
  c : Site
  deriving DecidableEq, Repr, Inhabited

def Shape.vertexCount (s : Shape) (collar : Bool) : Nat :=
  s.fans.sum+(if s.kind=2 then 2 else 3)+(if collar then s.fans.sum else 0)

def Shape.faces (s : Shape) (collar : Bool) : List Face :=
  let m := s.fans.sum
  let bare : List Face := s.fans.zipIdx.flatMap fun t =>
    let cur := (s.fans.take t.2).sum
    let d := s.walk.getD t.2 0
    let next := s.walk.getD ((t.2+1)%s.walk.length) 0
    (List.range t.1).map (fun j => ⟨site ((cur+j)%m),site ((cur+j+1)%m),site (m+d)⟩) ++
      [⟨site (m+d),site ((cur+t.1)%m),site (m+next)⟩]
  bare ++ (if s.kind=0 then [⟨site m,site (m+1),site (m+2)⟩] else []) ++
    (if collar then (List.range m).map fun j => ⟨site ((j+1)%m),site j,site (s.vertexCount false+j)⟩ else [])

def shapes10 : List Shape := (List.range 6).flatMap fun u =>
  let m:=5+u
  let triangles : List Shape := (List.range 6).flatMap fun ai => (List.range 7).flatMap fun b =>
    let a:=ai+1
    let c:=m-a-b
    if 2≤b ∧ a≤b ∧ b≤c ∧ c≤6 ∧ a+b+c=m then [⟨0,[a,b,c]⟩] else []
  let paths : List Shape := (List.range 6).flatMap fun ai => (List.range 6).flatMap fun ci =>
    let a:=ai+2
    let c:=ci+2
    let b:=m-a-c
    if a≤c ∧ a+b+c=m ∧ b≤5 ∧ (b≠0 ∨ a≠2) then
      (List.range (b/2+1)).map fun s => ⟨1,[a,s,c,b-s]⟩ else []
  triangles ++ paths

def shapes11 : List Shape := (List.range 7).flatMap fun u =>
  let m:=5+u
  (List.range 6).flatMap fun i =>
    let a:=i+2
    let b:=m-a
    if a≤b ∧ b≤7 ∧ 2<b then [⟨2,[a,b]⟩] else []

def shapes : List Shape := shapes10++shapes11
def shape (id : Nat) := shapes.getD (id/2) default
def collar (id : Nat) : Bool := decide (id%2=1)

theorem face_domains : shapes10.length=91 ∧ shapes11.length=16 ∧ shapes.Nodup := by native_decide

end DiskCovering.N30.Lower.B17.BareCollar
