module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Ring

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRows
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B17.Mothers.OneEar B15.PositiveCells.ShellFan K9.Shell.Ears.NinePath K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.TwoEars
open K9.Shell.Ears.TwoEars.Fan TwoEars.Fan Fans.Four.B18Actual.FourFanWalk Fans.Three.B18Actual.ThreeFanOriginal B16.StarFaceGeometry DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRealEdges
open DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedFaces DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRing
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => width M P whole s
def row (k : Nat) := cross (loc M P whole s k) (loc M P whole s (k+1))/(2*upperRadius^2)-
  cost M P whole s k-7.85*gap M P whole s k

theorem sum_rows (two : w=2) :
    row M P whole s 0+row M P whole s 1=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites.total M P whole s-0.45*totalAngle M P whole s w-
      7.85*(gap M P whole s 0+gap M P whole s 1):=by
  have h:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedMount.account M P whole s two
  dsimp only [DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites.center] at h
  rw [scale_cross,scale_cross] at h
  dsimp only [row]
  simp only [Nat.reduceAdd]
  have ht : DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites.total M P whole s =
      0.45 * totalAngle M P whole s w +
        cross (loc M P whole s 0) (loc M P whole s 1) / upperRadius ^ 2 / 2 +
        cross (loc M P whole s 1) (loc M P whole s 2) / upperRadius ^ 2 / 2 -
        cost M P whole s 0 - cost M P whole s 1 := by linarith only [h]
  rw [ht]
  ring

theorem account (hb : M.diagram.B=18) (one : ears D=1) (k : Nat) (hw : k<w) :
    let j:Fin w:=⟨k,hw⟩
    let i:=left M P whole s j
    let f:=atom M P whole s j
    let span:=mixed_span M P whole (by omega : ears D≤1)
    (jump M P whole s j=1 → row M P whole s k=earned D i ∧ idx M P whole s (k+1)=N D i) ∧
    (jump M P whole s j=2 → ∃A : Cut D span,A.i=i ∧ A.x.val=f ∧ row M P whole s k=cutBill D A ∧
       idx M P whole s (k+1)=N D (N D i)):=by
  let j:Fin w:=⟨k,hw⟩;let i:=left M P whole s j;let r:=right M P whole s j;let f:=atom M P whole s j
  let span:=mixed_span M P whole (by omega : ears D≤1)
  have li:idx M P whole s k=i:=idx_at M P whole s hw.le
  have ri:idx M P whole s (k+1)=r:=idx_at M P whole s hw
  have inc:=atom_incidence M P whole s j
  have fmem : P.vertex s∈f.val:=by rw [show f.val=_ from inc.1];simp
  have ins : P.vertex s∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem s)).1
  have inter : f.val∩Q D={P.vertex s}:=by
    symm;apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨fmem,ins⟩))
    rw [show (f.val∩Q D).card=1 from (Finset.mem_filter.mp inc.2.1).2,Finset.card_singleton]
  have sectorEq : sector D (Q D) f=angleAt (P.vertex s) f:=by rw [sector_on,inter,Finset.sum_singleton]
  have fee : cost M P whole s k=bill D f:=by
    dsimp only [cost,areaAt,theta,B18Actual.TenEarRealEdges.bill];rw [sectorEq]
    simp only [dite_eq_left hw];ring
  have rewriteRow : row M P whole s k=K9.Shell.Ears.NinePath.Retained.wedge D i r-bill D f-7.85*turn D i r:=by
    unfold row;rw [fee];dsimp only [loc,gap];rw [li,ri];rfl
  rcases jump_shape_of_span M P whole span s j with ⟨o,adv,ord⟩|⟨t,adv,ear⟩
  · change r=N D i at adv;change face D i=f at ord
    have g : edgeTurn D i=turn D i (N D i):=ite_eq_left (Classification.OwnerEdgeGeometry.owner_gap_positive D i).le
    have aux:amount D i=bill D f:=by rw [amount,ord,ite_eq_left (show f∈layer D (Q D) 1 from inc.2.1)]
    refine ⟨fun _=>⟨?_,ri.trans adv⟩,fun bad=>False.elim (by dsimp only [j] at o; omega)⟩
    rw [rewriteRow,adv,earned,aux,g];rfl
  · change r=N D (N D i) at adv
    obtain ⟨A,name,faceName⟩:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain.named_face D hb span one ⟨f,inc.2.1⟩ i ear
    have fName : A.x.val=f:=congrArg Subtype.val faceName
    have g : edgeTurn D i+edgeTurn D (N D i)=
        DiskCovering.Geometry.Basic.VectorAngle.angle (M.diagram.center (O D i)) (M.diagram.center (O D (N D (N D i)))):=
      Classification.OwnerTriangle.double_angle D i (M.diagram.rho_lt.trans radius_lt_upperRadius)
    refine ⟨fun bad=>False.elim (by dsimp only [j] at t; omega),fun _=>⟨A,name,fName,?_,ri.trans adv⟩⟩
    rw [rewriteRow,adv,cutBill,name,fName]
    dsimp only [turn]
    rw [g]

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRows
