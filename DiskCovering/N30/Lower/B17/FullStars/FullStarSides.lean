module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarModel
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxLocal
public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid
meta import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxLocal
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarModel
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarSides
open Root (upperRadius)
open DeepGeometry.Flux.DeepFlux DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def kind (t:Tile) : Nat :=
  if ∃j∈t,13≤j.val then 4 else (t.filter (fun i=>11 ≤ i.val)).card

def slot (s t:Nat) :=
  if s=0 ∧ t=1 then some 0 else if s=0 ∧ t=4 then some 1
  else if s=1 ∧ t=4 then some 2 else if s=1 ∧ t=2 then some 3
  else if s=2 ∧ t=3 then some 4 else none

def half (r:Rate) (s t:Tile):ℤ:=
  if (s∩t).card=2 then ((slot (kind s) (kind t)).map (r.transfer.getD · 0)).getD 0 else 0

def coefficient (r:Rate) (s t:Tile):ℤ:=half r s t-half r t s

def unitCoefficient (r:Rate) (m:Fin 1038) (t:Tile) (i:Site):ℤ:=
  ∑s∈tiles m,if t.erase i=t∩s then coefficient r t s else 0

theorem opposite (r:Rate) (s t:Tile):coefficient r s t= -coefficient r t s:=by
  dsimp only [coefficient];ring

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Whole.Eleven.ElevenCatalog.Placement)
local notation "D" => M.diagram
local notation "v" => coord M P hk two p

def value (e:Finset Site):ℝ:=
  if e.card=2 then
    let xs:=e.sort (·≤·)
    sqDist (M.diagram.center (v (xs.getD 0 0))) (M.diagram.center (v (xs.getD 1 0)))/upperRadius^2
  else 0

def sideTransfer (r:Rate) (s t:Tile):ℝ:=
  (coefficient r s t:ℝ)/100000*value M P hk two p (s∩t)

theorem balanced (r:Rate) :
    (∑s∈tiles p.model,∑t∈tiles p.model,sideTransfer M P hk two p r s t)=0:=by
  apply DeepGeometry.Flux.DeepFluxScalar.exchange
  intro s _ t _
  rw [sideTransfer,sideTransfer,opposite,Finset.inter_comm s t,Int.cast_neg]
  ring

theorem two_sites (i j:Site) (ne:i≠j):
    value M P hk two p {i,j}=dist M P hk two p i j:=by
  have count:({i,j}:Tile).card=2:=by simp [ne]
  have sorted : ∀a b:Site,a≠b→({a,b}:Tile).sort (·≤·)=if a≤b then [a,b] else [b,a]:=by native_decide
  simp only [value,ite_eq_left count,sorted i j ne]
  by_cases h:i≤j
  · rw [ite_eq_left h];rfl
  · rw [ite_eq_right h]
    change sqDist (M.diagram.center (v j)) (M.diagram.center (v i))/upperRadius^2=
      sqDist (M.diagram.center (v i)) (M.diagram.center (v j))/upperRadius^2
    dsimp only [sqDist];ring

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarSides
