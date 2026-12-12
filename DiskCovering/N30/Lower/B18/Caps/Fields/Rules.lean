module

public import DiskCovering.N30.Lower.B18.Lenses.Search
public import DiskCovering.N30.Lower.B18.Caps.SharedExit
public import DiskCovering.N30.Lower.B18.Caps.CutWords
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapField
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open Lenses.B18Actual.LensCells DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile

/-- The original angular lifts use actual ordered switches, and can lie on
either side of the distinguished zero shell. -/
def endAt (i : Int) : End := ⟨Fin.ofNat 18 ((i%18).toNat),i/18⟩
def motif (a b c d : Int) (z v left right cost : Nat) : Motif :=
  ⟨⟨endAt a,endAt b,z,left⟩,⟨endAt c,endAt d,v,right⟩,cost⟩

structure Case where
  center : Center
  wide : Bool
  choice : Array Nat

def inputs (p : Case) := if p.wide then DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.broad else DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.narrow
def input (p : Case) (j : Nat) := ((inputs p)[j]?).getD ⟨[],0,0⟩
def choice (p : Case) (j : Nat) := p.choice.getD j (10^9)

def route (pool : Array Motif) (fs : List (List Nat)) (k : Nat) :=
  if k<4327 then decide (k<DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.indexed.val.size) && DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.supports (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.entry k) fs
  else if k=4327 then Lenses.B18Actual.LensSearch.cycle fs
  else match pool[k-4328]? with
  | none=>false
  | some w=>Lenses.B18Actual.LensSearch.check fs w

def atIndex (pool : Array Motif) (p : Case) (j : Nat) :=
  let w:=input p j
  let fs:=faces p.center w
  route pool fs (choice p j) &&
    K10.B18Actual.TenFaceMap.fits (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.frame w) fs (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.assembled p.center (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.word w))

def check (pool : Array Motif) (p : Case) :=
  let n:=(inputs p).length
  decide (0<n ∧ n=p.choice.size) && (List.range n).all (atIndex pool p)

abbrev Block (pool : Array Motif) := {rows : List Case // rows.all (check pool)=true}

structure Certified where
  pool : Array Motif
  pattern : Case
  complete : check pool pattern=true

def install (pool : Array Motif) (part : Block pool) : List Certified :=
  part.val.attach.map (fun r=>⟨pool,r.val,List.all_eq_true.mp part.property r.val r.property⟩)

theorem all_cuts (pool : Array Motif) (p : Case) (valid : check pool p=true) (w : Cut) (word : w∈inputs p) :
    (∃k,route pool (faces p.center w) k=true) ∧
    K10.B18Actual.TenFaceMap.fits (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.frame w) (faces p.center w) (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.assembled p.center (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.word w))=true := by
  obtain ⟨i,original⟩:=List.mem_iff_get.mp word
  have atRow:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 i.val (List.mem_range.mpr i.isLt)
  have identical : input p i.val=w:=by simpa [input,List.getElem?_eq_getElem i.isLt] using original
  obtain ⟨paid,mount⟩:=Bool.and_eq_true_iff.mp atRow
  exact ⟨⟨choice p i.val,identical ▸ paid⟩,identical ▸ mount⟩

noncomputable section
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {fs : List (List Nat)}

theorem price_or_lens (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (pool : Array Motif) (k : Nat)
    (accepted : route pool fs k=true) : False := by
  by_cases sparse : k<4327
  · have h : decide (k<DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.indexed.val.size) && DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.supports (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.entry k) fs=true:=by
      simpa [route,sparse] using accepted
    obtain ⟨idx,legs⟩:=Bool.and_eq_true_iff.mp h
    exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice.excludes_measurements F.measure V.radius_nonneg (V.rho_lt.trans radius_lt_upperRadius).le _
      (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAll.valid k (of_decide_eq_true idx)) legs
  · by_cases circle : k=4327
    · exact Lenses.B18Actual.LensSearch.cycle_sound (V:=V) F (by simpa [route,sparse,circle] using accepted)
    · cases found : pool[k-4328]? with
      | none=>simp [route,sparse,circle,found] at accepted
      | some w=>exact Lenses.B18Actual.LensSearch.sound (V:=V) F w (by simpa [route,sparse,circle,found] using accepted)

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include hb in
theorem at_frame (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (pool : Array Motif) (p : Case) (valid : check pool p=true) (w : Cut) (on : w∈inputs p)
    (q : K10.B18Actual.TenFaceMap.Frame) (back : Bool)
    (actual : K10.B18Actual.TenFaceMap.fits q (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapSharedExit.rows p.center w back) (K10.B18Actual.TenFaceMap.source M P hk whole x y)=true) : False := by
  obtain ⟨⟨k,paid⟩,_⟩:=all_cuts pool p valid w on
  obtain ⟨T⟩:=K10.B18Actual.TenFaceMap.physical M P hk whole hb x y hm pair edge q _ actual
  cases back
  · obtain ⟨F⟩:=Lenses.B18Actual.LensWindows.from_table T
    exact price_or_lens (V:=D) F pool k paid
  · obtain ⟨F⟩:=Lenses.B18Actual.LensWindows.reflected_table T
    exact price_or_lens (V:=D) F pool k paid

include hb in
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (pool : Array Motif) (p : Case) (valid : check pool p=true) (w : Cut) (on : w∈inputs p)
    (center : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.core p.center)
    (outer : K10.B18Actual.TenOuter.originalWord M P hk whole=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.word w) : False := by
  apply at_frame M P hk whole hb x y hm pair edge pool p valid w on (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.frame w) false
  unfold K10.B18Actual.TenFaceMap.source K10.B18Actual.TenOuter.raw
  change K10.B18Actual.TenFaceMap.fits _ _ ((DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y ∪ _) ∪ _)=true
  rw [center,outer]
  exact (all_cuts pool p valid w on).2

end

abbrev ReaderCS (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α

def readMotifCS : ReaderCS Motif := do
  let a ← Exact.Certificate.CompactStream.readInt
  let b ← Exact.Certificate.CompactStream.readInt
  let c ← Exact.Certificate.CompactStream.readInt
  let d ← Exact.Certificate.CompactStream.readInt
  let z ← Exact.Certificate.CompactStream.readNat
  let v ← Exact.Certificate.CompactStream.readNat
  let left ← Exact.Certificate.CompactStream.readNat
  let right ← Exact.Certificate.CompactStream.readNat
  let cost ← Exact.Certificate.CompactStream.readNat
  return motif a b c d z v left right cost

def readCaseCS : ReaderCS Case := do
  let word ← Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readInt
  let z0 ← Exact.Certificate.CompactStream.readNat
  let flags ← Exact.Certificate.CompactStream.readNat
  let choice ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readNat
  return ⟨⟨word, z0, flags % 2 == 1⟩, flags / 2 == 1, choice⟩

def decodeGroupCS (p : Exact.Certificate.CompactStream.Payload) : Option (Array Motif × List Case) :=
  Exact.Certificate.CompactStream.parse p (show ReaderCS (Array Motif × List Case) from do
    let pool ← Exact.Certificate.CompactStream.readArray readMotifCS
    let rows ← Exact.Certificate.CompactStream.readList readCaseCS
    return (pool, rows))

def acceptsCS (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  match decodeGroupCS p with
  | none => false
  | some (pool, rows) => rows.all (check pool)

def installCS (p : Exact.Certificate.CompactStream.Payload) (ok : acceptsCS p = true) : List Certified :=
  match h : decodeGroupCS p with
  | none => []
  | some (pool, rows) =>
    have hrows : rows.all (check pool) = true := by simpa [acceptsCS, h] using ok
    install pool ⟨rows, hrows⟩

end DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapField
