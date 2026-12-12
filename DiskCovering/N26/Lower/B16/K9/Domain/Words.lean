module

public import DiskCovering.N26.Lower.B16.Bare.Domain
public import DiskCovering.N26.Lower.B16.K9.Linked.Recut

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Ring.Residual.B16Ring Bare.Residual.B16Bare Exact.Certificate.CompactStream
open Minimality.FullRim

/-- A chart uses a forward cut of the original rim. The two entries of each
geometric orbit carry separately certified forward and reflected prices. -/
def based (a b : Nat) : List (List Nat) :=
  if a+b≤16 then ((weakWords 7 (16-a-b)).map (fun t => a::b::t)).filter profileOK else []

theorem based_of_source {w : List Nat} (mem : w∈sourceWords 9) :
    ∃a b : Fin 17,w∈based a.val b.val := by
  obtain ⟨lengths,cat⟩ := List.mem_filter.mp mem
  change w∈(List.range 17).flatMap (fun a => (weakWords 8 (16-a)).map (a::·)) at lengths
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp lengths
  obtain ⟨t,rest,rfl⟩ := List.mem_map.mp h
  change t∈(List.range (16-a+1)).flatMap (fun b => (weakWords 7 (16-a-b)).map (b::·)) at rest
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp rest
  obtain ⟨v,sm,rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at ha hb
  have both : a+b≤16 := by omega
  refine ⟨⟨a,by omega⟩,⟨b,by omega⟩,?_⟩
  rw [based,ite_eq_left both]
  apply List.mem_filter.mpr
  refine ⟨?_,cat⟩
  simpa only [List.mem_map] using
    (show ∃x∈weakWords 7 (16-a-b),a::b::x=a::b::v from ⟨v,sm,rfl⟩)

def readName9 : Reader Name := fun s => do
  let (kind,s) ← readNat s
  let (digits,s) ← readNat s
  return ((kind,unpack 9 digits),s)

def names (p : Payload) := (parse p (readList readName9)).getD []
def readCut : Reader Route := fun s => do
  let (r,s) ← readNat s
  return ((r%9,r/9),s)

def routes (p : Payload) := (parse p (readList readCut)).getD []

structure Prefix (book : List Name) where
  a : Fin 17
  b : Fin 17
  paid : ∀w∈based a.val b.val,∃j e,e∈book ∧ w.rotate j=e.2

def EntryCover (book : List Name) (a b : Fin 17) : Prop :=
  ∀w∈based a.val b.val,∃j e,e∈book ∧ w.rotate j=e.2

theorem ofRoutes {book : List Name} {a b : Fin 17} (p : Payload)
    (paid : routeList book.toArray (based a.val b.val) (routes p)=true) : EntryCover book a b :=
  fun _ h => lookup paid h

theorem select_word {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (s9 : A.rim.size=9) (cap : R≤workingUpper)
    {book : List Name} (covers : ∀a b,EntryCover book a b) :
    ∃cut e,e∈book ∧ word D A hb cut=e.2 := by
  let cut : Fin A.rim.size := ⟨0,by omega⟩
  have w := source_complete D A hb cap hm cut
  rw [s9] at w
  obtain ⟨a,b,src⟩ := based_of_source w
  obtain ⟨j,e,member,eq⟩ := covers a b _ src
  exact ⟨sector A cut j,e,member,(word_rotate D A hb cut j).symm.trans eq⟩

end DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain
