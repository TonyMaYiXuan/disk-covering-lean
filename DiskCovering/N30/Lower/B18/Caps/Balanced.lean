module

public import DiskCovering.N30.Lower.B18.Caps.Priced
meta import DiskCovering.N30.Lower.B18.Caps.Bank
meta import DiskCovering.N30.Lower.B18.K10.Outer
meta import DiskCovering.N30.Lower.B18.Caps.Priced

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced

open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels K10.B18Actual.TenOuter DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi

/-- The zero receiver is shell 0. At the cut receiver one jump of length two
uses both owner steps, so precisely one real SOO port is present there. -/
def word (e : Fin 9) : Word where
  width i:=if i.val=0 then 0 else if i.val=e.val+1 then 1 else 2
  skip i _:=decide (i.val=e.val+1)

def frame (e : Fin 9) : K10.B18Actual.TenFaceMap.Frame :=
  ⟨Fin.ofNat 18 (2*e.val),0,false⟩

def core (c : Center) : Finset (Finset Site) :=
  ((centerRows c).map (fun f=>(f.map (K10.B18Actual.TenFaceMap.decode ⟨0,0,false⟩)).toFinset)).toFinset

def assembled (c : Center) (w : Word) : Finset (Finset Site) :=
  (core c ∪ Finset.univ.image (rimRow w)) ∪ Finset.univ.biUnion (fun i=>Finset.univ.biUnion (entryRows w i))

private theorem mount : ∀m : Fin 28,∀j : Fin 9,
    K10.B18Actual.TenFaceMap.fits (frame j) (faces (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank.family m).center (balanced j))
      (assembled (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank.family m).center (word j))=true := by native_decide

noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

def originalCenter : Finset (Finset Site) :=
  (K10.Bare.B18Actual.BareGrammar.rows (Planar.B18Actual.ActiveCycle.labels M P hk x y) (Planar.Deep.B18Actual.DeepArcs.near M P hk x)
    (Planar.Deep.B18Actual.DeepArcs.near M P hk y) (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapPhysical.diagonal M P hk x y)).image (Finset.image Sum.inr)

include hb in
/-- The only class conditions now concern the original twelve central faces
and the actual ten shell port counts with their actual single skipped jump.
The 28 outer triangles and all 156 rod incidences are consequences. -/
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (m : Fin 28) (j : Fin 9) (center : originalCenter M P hk x y=core (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBank.family m).center)
    (outside : originalWord M P hk whole=word j) : False := by
  apply DiskCovering.N30.Lower.B18.Caps.B18Actual.CapPriced.excluded M P hk whole hb x y hm pair edge (frame j) m j
  change K10.B18Actual.TenFaceMap.fits _ _ (K10.B18Actual.TenFaceMap.source M P hk whole x y)=true
  unfold K10.B18Actual.TenFaceMap.source K10.B18Actual.TenOuter.raw
  change K10.B18Actual.TenFaceMap.fits _ _ ((originalCenter M P hk x y ∪ _) ∪ _)=true
  rw [center,outside]
  exact mount m j

end
end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced
