module

public import DiskCovering.N30.Lower.B18.Caps.Original
public import DiskCovering.N30.Lower.B18.Planar.ZeroShell
public import DiskCovering.N30.Lower.B18.Caps.Fields.Two
meta import DiskCovering.N30.Lower.B18.Caps.Fields.Two
meta import DiskCovering.N30.Lower.B18.Caps.Mother
meta import DiskCovering.N30.Lower.B18.Caps.Original
meta import DiskCovering.N30.Lower.B18.Planar.ZeroShell

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Hats.Two.B18Actual.TwoHatOriginal

def bank : Caps.B18Actual.CapOriginal.Catalog false where
  atMother i:=Caps.Fields.B18Actual.CapFieldTwo.original (i.cast (by decide))
  center:=by native_decide
  wide:=by native_decide

noncomputable section
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include hb in
theorem balanced (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (one : ears D=1) (dx : (neighbors M.diagram.center x).card=5) (dy : (neighbors M.diagram.center y).card=7)
    (s : Fin 10) (four : Caps.B18Actual.CapMother.marked (Caps.B18Actual.CapBalanced.originalCenter M P hk x y) s)
    (placement : Caps.B18Actual.CapMother.shortHat (Planar.B18Actual.ActiveCycle.labels M P hk x y) (Planar.Deep.B18Actual.DeepArcs.near M P hk x))
    (measure : ∀i : Fin 10,K10.B18Actual.TenOuter.steps (K10.B18Actual.TenOuter.originalWord M P hk whole) i=(if i=s then 0 else 2)) : False :=
  Caps.B18Actual.CapOriginal.balanced M P hk whole hb x y hm pair edge one false bank dx dy s four (Or.inr placement) measure

local notation "W" => K10.B18Actual.TenOuter.originalWord M P hk whole

include hb in
theorem receivers (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (one : ears D=1) (dx : (neighbors M.diagram.center x).card=5) (dy : (neighbors M.diagram.center y).card=7)
    (s : Fin 10) (six : (neighbors M.diagram.center (K10.B18Actual.TenCuts.site M P hk s)).card=6)
    (placement : Caps.B18Actual.CapMother.shortHat (Planar.B18Actual.ActiveCycle.labels M P hk x y) (Planar.Deep.B18Actual.DeepArcs.near M P hk x))
    (zero : K10.B18Actual.TenOuter.steps W s=0)
    (digits : ∀i : Fin 10,i≠s → K10.B18Actual.TenOuter.steps W i=1 ∨ K10.B18Actual.TenOuter.steps W i=2 ∨ K10.B18Actual.TenOuter.steps W i=3)
    (positions : ∀(rev : Bool) (t : Fin 10) (h : Fin (((K10.B18Actual.TenOuter.originalWord M P hk whole).width) t)),Caps.B18Actual.CapRead.marked W t h.val →
      let w:=Caps.B18Actual.CapRead.reading W s rev t h.val
      let wide:=Caps.B18Actual.CapMother.wideFan false (Planar.B18Actual.ActiveCycle.labels M P hk x y) (Planar.Deep.B18Actual.DeepArcs.near M P hk x)
      w.steps.count 3≤(if wide then 3 else 2) ∧ Caps.B18Actual.CapCutWords.near wide w=true) : False :=
  Caps.B18Actual.CapOriginal.receivers M P hk whole hb x y hm pair edge one false bank dx dy s
    (Planar.B18Actual.ZeroShell.marked M P hk whole hb x y hm pair edge one s zero six) (Or.inr placement) zero digits positions

include hb in
theorem balanced_degree (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (one : ears D=1) (dx : (neighbors M.diagram.center x).card=5) (dy : (neighbors M.diagram.center y).card=7)
    (s : Fin 10) (six : (neighbors M.diagram.center (K10.B18Actual.TenCuts.site M P hk s)).card=6)
    (placement : Caps.B18Actual.CapMother.shortHat (Planar.B18Actual.ActiveCycle.labels M P hk x y) (Planar.Deep.B18Actual.DeepArcs.near M P hk x))
    (measure : ∀i : Fin 10,K10.B18Actual.TenOuter.steps W i=(if i=s then 0 else 2)) : False :=
  balanced M P hk whole hb x y hm pair edge one dx dy s
    (Planar.B18Actual.ZeroShell.marked M P hk whole hb x y hm pair edge one s (by simpa using measure s) six) placement measure

end
end DiskCovering.N30.Lower.B18.Hats.Two.B18Actual.TwoHatOriginal
