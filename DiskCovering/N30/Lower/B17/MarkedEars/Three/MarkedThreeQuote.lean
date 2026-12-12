module

public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeWindow
public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeAnnuli

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote
open DiskCovering.Geometry.Basic (length)
open Unmarked.Model.ZeroBoxRows Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur
open Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks Unmarked.Three.ZeroThreeAnnuli

structure Rate where
  box : Box
  polygon : Nat
  interior : Nat
  chargedEar : Nat
  deriving Inhabited

def readAt (rm psh fm : Nat) : Reader Rate:=fun c=>do
  let (l,c)←readList readNat c
  let (h,c)←readList readNat c
  let (w,c)←readList readNat c
  let (d,c)←readMany readInt 17 c
  let (a,c)←readNat c
  let (b,c)←readNat c
  let (e,c)←readNat c
  let ps := Int.ofNat (1 <<< psh)
  return (⟨⟨0,l,h,w.map (rm * ·),d.map (fun x => x * ps)⟩,fm * a,fm * b,fm * e⟩,c)

def read : Reader Rate := readAt 1 0 1
def decode (p : Payload):=parse p (Unmarked.ZeroCapRows.readScaledList readAt)
def streamBlock {α : Type} (read : Payload → Option (List α)) (p : Payload)
    (h : (read p).isSome=true) : DecodedBlock read :=
  ⟨p,(read p).getD [],rfl,h⟩
def exteriorPaths (k : Nat) (b : Box) : List Segment :=
  let a:=47+k
  anchors++(List.range k).flatMap (rimLegs k b)++
    [(a,17,1),(a,18,1),(a,19,1),(a+1,17,1),(a+1,19,1),(a+1,34,1)]++
    ((List.range 17).drop 2).flatMap (fanLegs k b)
def pathsFor (k : Nat) (p : Rate) := (exteriorPaths k p.box).map (fun s=>(move k s.1,move k s.2.1,s.2.2))
def areasFor (k : Nat) : List DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Condition := (Bare.MarkedBareBox.blank []).areaRows k
def rowsFor (k : Nat) (p : Rate) : List (Row 88) :=
  ((pathsFor k p).zip p.box.weights).map (fun (s,a)=>rodRow (node s.1) (node s.2.1) ((a:ℚ)/1024) ((s.2.2:ℚ)^2)) ++
  p.box.pins.zipIdx.map (fun (a,i)=>pinRow (node i) ((a:ℚ)/2^44)) ++
  ((areasFor k).zip [p.polygon,p.interior,p.chargedEar]).map (fun (a,c)=>⟨a.atoms,(c:ℚ)/1024,0,a.budget,a.tight⟩)

def checkFor (k : Nat) (p : Rate) : Bool:=
  decide ((pathsFor k p).length=p.box.weights.length ∧ p.box.pins.length=17) &&
    Classification.UnifiedKernels.HermitianBudget.check U Ears.EarPartition.target (rowsFor k p) Unmarked.ZeroCapRows.objective

def acceptsFor (k : Nat) [NeZero k] (v : List Nat) (p : Rate) : Bool:=
  let r:=Bare.MarkedBareBox.blank v
  Unmarked.ZeroBoxLookup.inBox p.box (r.word (k:=k)) &&
    decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.genuine (k:=k) r ∧ DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarSwitch.labeled r k) &&
    (pathsFor k p).all (Unmarked.ZeroPaths.fits (r.mesh k).edges)

abbrev check := checkFor 10
abbrev accepts := acceptsFor 10

noncomputable section
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Rings.RingMesh Leaves.K9.LeafNineMount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart Unmarked.ZeroTaxPhysical B16.TwoFiveStars B16.StarFaceGeometry
open scoped BigOperators Classical
variable {k : Nat} [NeZero k] {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=k) (hk10:P.size=10) (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb whole in
theorem physicalFor (sz:k=10 ∨ k=11) (S : Classification.OriginalShape.Shape M P) (one : ears D=1)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5) (q : Motion k) (v : List Nat)
    (mesh : Mesh M P hk hb q (Bare.MarkedBareBox.blank v).word) (p : Rate)
    (yes : checkFor k p=true) (binding : acceptsFor k v p=true) : False:=by
  let r:=Bare.MarkedBareBox.blank v
  obtain ⟨g,path⟩:=Bool.and_eq_true_iff.mp binding
  obtain ⟨geom,label⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp g).2
  have no:trueTip M P hk hb q r:=by simp [r,Bare.MarkedBareBox.blank,trueTip,MarkedEarRows.Price.tipFaces]
  let C:=chart M P hk hb q r mesh geom no
  let z:=point D hb C
  have base:((r.baseTax:ℝ)/r.taxUnit)≤∑t∈paidBase M,tax M.diagram.rho t:=by
    simp only [r,Bare.MarkedBareBox.blank,Nat.cast_zero,zero_div]
    exact Finset.sum_nonneg (fun f _=>tax_nonneg M.diagram.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f)
  have collar:((r.collarTax:ℝ)/r.taxUnit)≤∑t∈paidCollar M P,tax M.diagram.rho t:=by
    simp only [r,Bare.MarkedBareBox.blank,Nat.cast_zero,zero_div]
    exact Finset.sum_nonneg (fun f _=>tax_nonneg M.diagram.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f)
  have bounds:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarExit.charges M P hk hb q r mesh geom no sz hm whole S one low
    label (by simp [r,Bare.MarkedBareBox.blank]) base collar
  have same: r.conditions k=areasFor k:=by
    simp [r,Bare.MarkedBareBox.blank,areasFor,MarkedEarRows.Price.conditions,MarkedEarRows.Price.areaRows,MarkedEarRows.Price.softRows]
  obtain ⟨size,positive⟩:=Bool.and_eq_true_iff.mp yes
  apply Classification.UnifiedKernels.HermitianBudget.sound U _ _ _ positive z _ (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarArea.price_floor M P hk hb q r mesh geom no hm one)
  intro row mem
  simp only [rowsFor,List.mem_append,List.mem_map] at mem
  rcases mem with (⟨⟨e,a⟩,em,rfl⟩|⟨⟨a,i⟩,im,rfl⟩)|⟨⟨a,c⟩,cm,rfl⟩
  · have h:=Unmarked.ZeroPaths.square (r.mesh k).edges z (fun _ m=>rods D hb C (Leaves.K9.LeafNineArea.original_radius M) m) e
      (List.all_eq_true.mp path e (List.of_mem_zip em).1)
    simpa [Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,rodRow,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using h
  · have hi:i<17:=by rw [←(of_decide_eq_true size).2];exact (List.mem_zipIdx' im).1
    exact pin_at_unit _ _ _ _ (pin_unit D hb C _ hi)
  · simpa [Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling] using bounds a (same.symm ▸ (List.of_mem_zip cm).1)

include hm hb whole in
theorem physical (S : Classification.OriginalShape.Shape M P) (one : ears D=1)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5) (q : Motion 10) (v : List Nat)
    (mesh : Mesh M P hk10 hb q (Bare.MarkedBareBox.blank v).word) (p : Rate)
    (yes : check p=true) (binding : accepts v p=true) : False:=
  physicalFor M P hk10 hm hb whole (Or.inl rfl) S one low q v mesh p yes binding

end
end DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote
