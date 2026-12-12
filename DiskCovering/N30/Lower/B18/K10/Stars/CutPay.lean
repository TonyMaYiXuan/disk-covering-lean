module

public import DiskCovering.N30.Lower.B18.K10.Stars.Ports

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCutPay
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open B15.PositiveCells.ShellFan Classification.EighteenFan.OuterPairs
open Classification.ShortCaps DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Caps.Quad.B18Actual.QuadLedger DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier B17.DeepGeometry.Flux B17.FullStars B17.FullStars.FullStarRates B17.DeepGeometry.Flux.DeepFlux
open scoped BigOperators Classical

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "I" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.interpret M T.P T.ten hb T.x T.y
local notation "J" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb

theorem pure_bill (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) {f:M.diagram.Face} (empty:f∈layer D (Q D) 0):
    DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.faceCost M T hb q (r.flux/100000) f=area f upperRadius:=by
  have zero:(f.val∩Q D).card=0:=(Finset.mem_filter.mp empty).2
  have no (j:Interior):I (.inr j)∉f.val:=by
    intro h
    have mem:=Finset.mem_inter.mpr ⟨h,DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.center_inside M T hb j⟩
    exact Finset.notMem_empty _ (Finset.card_eq_zero.mp zero ▸ mem)
  have rank {n:ℕ} (h:f∈layer D (Q D) n):n=0:=(Finset.mem_filter.mp h).2.symm.trans zero
  have n1:f∉layer D (Q D) 1:=fun h=>(by decide : (1:ℕ)≠0) (rank h)
  have n2:f∉layer D (Q D) 2:=fun h=>(by decide : (2:ℕ)≠0) (rank h)
  simp [DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.faceCost,B17.FullStars.FullStarAccount.turn,n1,n2,B17.FullStars.FullStarLedger.line,no]

theorem adjacent (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (k : B17.FullStars.FullStarPolygon.Key) (s : Interior)
    (installed : q s=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOwners.tariff r k) (i j:Fin M.diagram.B) (endpt:j=i ∨ j=N D i)
    (one:face D i∈layer D (Q D) 1) (hit:I (.inr s)∈(face D i).val)
    (fare:ℚ) (ok:B17.FullStars.FullStarNeighbor.checkAll r k fare=true):
    DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.faceCost M T hb q (r.flux/100000) (face D i)+B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) i-
      (B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*B17.DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D j≤(fare:ℝ):=by
  have wp:0<(B17.FullStars.FullStarSwitch.parameters r k).w:=(of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  have b:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOwners.mixed M T hb q r k s installed _ one hit wp
  obtain ⟨a,b',ne⟩:=boundary_labels D i
  rw [chord_of_pair D (Finset.mem_filter.mp one).2 ne a b' (out D _) (out D _) upperRadius] at b
  change DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.faceCost M T hb q (r.flux/100000) (face D i)≤B17.FullStars.FullStarSwitch.bound (B17.FullStars.FullStarSwitch.parameters r k) (Classification.B17Profile.Switch.SeventeenProfile.chord D i) at b
  have phys:=B17.FullStars.FullStarNeighbor.physical M r k fare ok i j endpt
  change ((B17.FullStars.FullStarSwitch.parameters r k).turn:ℝ)*edgeTurn D i-Caps.Quad.B18Actual.QuadLedger.wedge D i+
    B17.FullStars.FullStarSwitch.bound (B17.FullStars.FullStarSwitch.parameters r k) (Classification.B17Profile.Switch.SeventeenProfile.chord D i)-
      (B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*B17.DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D j≤_ at phys
  have ht : ((B17.FullStars.FullStarSwitch.parameters r k).turn : ℝ) = (r.turn : ℝ) / 100000 := by
    dsimp only [B17.FullStars.FullStarSwitch.parameters]; push_cast; rfl
  rw [ht] at phys
  unfold B17.FullStars.FullStarAccount.edgeCost
  linarith only [b,phys]

theorem double (r : Rate) (q : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (k : B17.FullStars.FullStarPolygon.Key) (s : Interior)
    (installed : q s=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOwners.tariff r k) (i:Fin M.diagram.B) (f:↑(layer D (Q D) 1))
    (ear:Ear D f.val i) (hit:I (.inr s)∈f.val.val)
    (fare:ℚ) (ok:B17.FullStars.FullStarCut.checkAll r k fare=true):
    let j:=N D (N D i)
    DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.faceCost M T hb q (r.flux/100000) f.val+area (face D i) upperRadius+
      (B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) i+B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) (N D i))+
      (B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*(B17.DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D i+B17.DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D j)≤(fare:ℝ):=by
  have wp:0<(B17.FullStars.FullStarSwitch.parameters r k).w:=(of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  have b:=DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarOwners.mixed M T hb q r k s installed f.val f.property hit wp
  have phys:=B17.FullStars.FullStarCut.physical M i f ear r k fare ok
  have raw:=ear_identity D ear
  have eq:area (face D i) upperRadius=Caps.Quad.B18Actual.QuadLedger.wedge D i+Caps.Quad.B18Actual.QuadLedger.wedge D (N D i)-
      K9.Shell.Ears.NinePath.Retained.wedge D i (N D (N D i)):=by
    unfold Caps.Quad.B18Actual.QuadLedger.wedge Caps.Quad.B18Actual.QuadLedger.norm K9.Shell.Ears.NinePath.Retained.wedge
    rw [←add_div,←sub_div]
    apply (eq_div_iff (by norm_num [upperRadius,upperRadiusQ]:2*upperRadius^2≠0)).mpr
    linarith only [raw]
  have ht : ((B17.FullStars.FullStarSwitch.parameters r k).turn : ℝ) = (r.turn : ℝ) / 100000 := by
    dsimp only [B17.FullStars.FullStarSwitch.parameters]; push_cast; rfl
  dsimp only at phys ⊢
  rw [ht] at phys
  unfold B17.FullStars.FullStarAccount.edgeCost
  linarith only [phys,eq,b]

end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarCutPay
