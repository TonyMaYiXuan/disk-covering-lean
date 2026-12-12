module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarPortGeometry

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarSingleLedger
open Root (upperRadius upperRadiusQ)
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord Whole.Eleven.ElevenNumbering DiskCovering.N30.Lower.B17.FullStars.FullStarPort DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger DiskCovering.N30.Lower.B17.FullStars.FullStarModel DiskCovering.N30.Lower.B17.FullStars.FullStarRates DeepGeometry.Flux.DeepFlux
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
local notation "D" => M.diagram
local notation "bill₀" => bill M P hk two p

theorem pure_bill (r:Rate) (w:Code) {f:M.diagram.Face} (empty:f∈layer D (Q D) 0):
    bill₀ r w f=area f upperRadius:=by
  have zero:(f.val∩Q D).card=0:=(Finset.mem_filter.mp empty).2
  have no (j:Fin 13):coord M P hk two p (lift j)∉f.val:=by
    rw [DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger.name]
    intro h
    have mem:=Finset.mem_inter.mpr ⟨h,Whole.Eleven.ElevenGraph.owned M P hk two (p.vertices (Unmarked.ZeroTaxOriginal.decode j))⟩
    exact Finset.notMem_empty _ (Finset.card_eq_zero.mp zero ▸ mem)
  have rank {n:ℕ} (h:f∈layer D (Q D) n):n=0:=(Finset.mem_filter.mp h).2.symm.trans zero
  have n1:f∉layer D (Q D) 1:=fun h=>(by decide : (1:ℕ)≠0) (rank h)
  have n2:f∉layer D (Q D) 2:=fun h=>(by decide : (2:ℕ)≠0) (rank h)
  simp [FullStarCoreLedger.bill,DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.faceCost,DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.turn,n1,n2,DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.line,no]

theorem adjacent (r:Rate) (w:Code) (s:Fin 13) (i j:Fin M.diagram.B) (endpt:j=i ∨ j=N D i)
    (one:face D i∈layer D (Q D) 1) (hit:coord M P hk two p (lift s)∈(face D i).val)
    (fare:ℚ) (ok:DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.checkAll r (key p.model w s) fare=true):
    bill₀ r w (face D i)+DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) i-
      (DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D j≤(fare:ℝ):=by
  let k:=key p.model w s
  have wp:0<(DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters r k).w:=(of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  have b:=DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.face_bound M P hk two p r w s _ one hit wp
  obtain ⟨a,b',ne⟩:=boundary_labels D i
  rw [chord_of_pair D (Finset.mem_filter.mp one).2 ne a b' (out D _) (out D _) upperRadius] at b
  change bill₀ r w (face D i)≤DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound (DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters r k) (Classification.B17Profile.Switch.SeventeenProfile.chord D i) at b
  have phys:=DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.physical M r k fare ok i j endpt
  change ((DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters r k).turn:ℝ)*edgeTurn D i-B18.Caps.Quad.B18Actual.QuadLedger.wedge D i+
    DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound (DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters r k) (Classification.B17Profile.Switch.SeventeenProfile.chord D i)-
      (DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D j≤_ at phys
  have hturn : ((DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters r k).turn : ℝ) = (r.turn/100000:ℝ) := by
    dsimp [DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters]; push_cast; rfl
  rw [hturn] at phys
  unfold DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost
  linarith only [b,phys]

theorem double (r:Rate) (w:Code) (s:Fin 13) (i:Fin M.diagram.B) (f:↑(layer D (Q D) 1))
    (ear:Ear D f.val i) (hit:coord M P hk two p (lift s)∈f.val.val)
    (fare:ℚ) (ok:DiskCovering.N30.Lower.B17.FullStars.FullStarCut.checkAll r (key p.model w s) fare=true):
    let j:=N D (N D i)
    bill₀ r w f.val+area (face D i) upperRadius+
      (DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) i+DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) (N D i))+
      (DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*(DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D i+DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D j)≤(fare:ℝ):=by
  let k:=key p.model w s
  have wp:0<(DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters r k).w:=(of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  have b:=DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.face_bound M P hk two p r w s f.val f.property hit wp
  have phys:=DiskCovering.N30.Lower.B17.FullStars.FullStarCut.physical M i f ear r k fare ok
  have raw:=ear_identity D ear
  have eq:area (face D i) upperRadius=B18.Caps.Quad.B18Actual.QuadLedger.wedge D i+B18.Caps.Quad.B18Actual.QuadLedger.wedge D (N D i)-
      B18.K9.Shell.Ears.NinePath.Retained.wedge D i (N D (N D i)):=by
    unfold B18.Caps.Quad.B18Actual.QuadLedger.wedge B18.Caps.Quad.B18Actual.QuadLedger.norm B18.K9.Shell.Ears.NinePath.Retained.wedge
    rw [←add_div,←sub_div]
    apply (eq_div_iff (by norm_num [upperRadius,upperRadiusQ]:2*upperRadius^2≠0)).mpr
    linarith only [raw]
  dsimp only at phys ⊢
  have hturn : ((DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters r k).turn : ℝ) = (r.turn/100000:ℝ) := by
    dsimp [DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters]; push_cast; rfl
  change ((DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters r k).turn : ℝ)*(edgeTurn D i+edgeTurn D (N D i))-
    B18.K9.Shell.Ears.NinePath.Retained.wedge D i (N D (N D i))+
    DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound (DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters r k) (normalizedChord D upperRadius (Q D) f.val)+
    (DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*(DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D i+DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D (N D (N D i)))≤(fare:ℝ) at phys
  rw [hturn,mul_add] at phys
  unfold DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost
  linarith only [phys,eq,b]

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarSingleLedger
