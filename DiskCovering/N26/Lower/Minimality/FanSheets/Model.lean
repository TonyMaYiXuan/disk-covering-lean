module

public import DiskCovering.N26.Lower.Minimality.FanRefinements
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.FanSheets
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Exact.Certificate.CompactStream DiskCovering.N26.Lower.Minimality.PhysicalChart DiskCovering.N26.Lower.Minimality.FanAddress DiskCovering.N26.Lower.Minimality.FanRefinements B15.Physical.Residual.B15Physical Residual.FanTopology
open scoped Classical

structure Hit where
  index : Nat
  owner : Nat
  shell : Nat
  reverse : Bool

def Hit.placement (h : Hit) : Placement := ⟨residue h.owner,h.shell,h.reverse⟩
def deck : Array Faces := physicalFaces.toArray

def paid (k : Nat) (fan : List (List Nat)) (h : Hit) : Bool :=
  match deck[h.index]? with
  | some q => fits k h.placement (outside fan) q
  | none => false

def each (k : Nat) : List (List (List Nat)) → List Hit → Bool
  | [],[] => true
  | f::fs,h::hs => paid k f h && each k fs hs
  | _,_ => false

structure Sheet where
  word : List Nat
  locators : List Hit

def readHit : Reader Hit := fun c => do
  let (i,c) ← readNat c
  let (o,c) ← readNat c
  let (s,c) ← readNat c
  let (b,c) ← readNat c
  if o<15 ∧ b≤1 then return (⟨i,o,s,b==1⟩,c) else none

def readSheet : Reader Sheet := fun c => do
  let (w,c) ← readList readNat c
  let (h,c) ← readList readHit c
  return (⟨w,h⟩,c)

def Sheet.verified (s : Sheet) := each s.word.length (refinements s.word) s.locators
def packets (data : Payload) := (parse data (readList readSheet)).getD []
def accepted (data : Payload) : Bool :=
  match parse data (readList readSheet) with
  | some rows => rows.all Sheet.verified
  | none => false

private theorem lookup {data : Payload} (ok : accepted data=true) {s : Sheet} (h : s∈packets data) : s.verified=true := by
  cases eq : parse data (readList readSheet) <;> simp [accepted,packets,eq] at ok h
  exact ok s h

private theorem serve {k : Nat} {fans : List (List (List Nat))} {hits : List Hit} (ok : each k fans hits=true)
    {fan : List (List Nat)} (mem : fan∈fans) : ∃ h,paid k fan h=true := by
  induction fans generalizing hits with
  | nil => exact (List.not_mem_nil mem).elim
  | cons f fs ih =>
    cases hits with
    | nil => simp [each] at ok
    | cons h hs =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with rfl|inside
      · exact ⟨h,head⟩
      · exact ih tail inside

noncomputable section
theorem excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=15) (full : originalBlock A.root=interiorSites D.center) (b : Fin A.rim.size)
    (hR : R≤workingUpper) (hm : D.m=26) (hk : A.rim.size≤10)
    {data : Payload} (ok : accepted data=true) {s : Sheet} (stored : s∈packets data)
    (same : s.word=DiskCovering.N26.Lower.Minimality.NineRings.word D A hb b) : False := by
  have actual := DiskCovering.N26.Lower.Minimality.FanRefinements.contains D A hb full hR hm b
  rw [←same] at actual
  obtain ⟨h,matchQ⟩ := serve (lookup ok stored) actual
  cases eq : deck[h.index]? with
  | none => simp [paid,eq] at matchQ
  | some q =>
    have mem : q∈physicalFaces := by
      have item := Array.mem_of_getElem? eq
      simpa only [deck,List.mem_toArray] using item
    have size : s.word.length=A.rim.size := by rw [same,DiskCovering.N26.Lower.Minimality.NineRings.length]
    exact DiskCovering.N26.Lower.Minimality.FanTransport.excludes D A hb b full hR hm hk h.placement q mem
      (by simpa only [paid,eq,size] using matchQ)

end
end DiskCovering.N26.Lower.Minimality.FanSheets
