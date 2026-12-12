module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Catalog
public import DiskCovering.N30.Lower.Classification.EighteenFan.Bands.Exit
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Capped.Catalog
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Bands.Exit

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Capped
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree TwoFan.Prices.Radial TwoFan.Radial.Prices
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}

theorem excluded {s : Shape} (T : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.MarkedRuns M P hk (paint s) (ports s)) (hb : M.diagram.B≤18)
    (whole : originalBlock M.root=interiorSites M.diagram.center) : False:=by
  obtain ⟨F⟩:=frame M P hk T.base hb whole
  obtain ⟨S⟩:=DiskCovering.N30.Lower.Classification.EighteenFan.Five.actual_roles M P hk T.base hb whole F
  obtain ⟨z,pin,rods⟩:=DiskCovering.N30.Lower.Classification.EighteenFan.Bands.realize T F
  have bounds : 2/3≤(fraction S.role:ℝ) ∧ (fraction S.role:ℝ)<1:=by
    by_cases h:S.role=0 <;> norm_num [fraction,h]
  obtain ⟨D⟩:=DiskCovering.N30.Lower.Combinatorics.CappedSimplex.exists_distribution (DiskCovering.N30.Lower.Classification.EighteenFan.Five.residualWeight S.role F.g) bounds.1 bounds.2
    (DiskCovering.N30.Lower.Classification.EighteenFan.Five.weight_nonneg S.role S.gaps F.cap) (upper S F.cap F.turn) (DiskCovering.N30.Lower.Classification.EighteenFan.Five.weight_sum S.role F.turn)
  let c:=source s S.role
  have ok:=checked s S.role
  refine DiskCovering.N30.Lower.Classification.EighteenFan.Five.paid_moments (n:=25) (wires s) S.role c F.g S.amount F.t ok.co ok.directions ok.geometry ok.rate0
    D.weight (quote S.role) D.positive D.mass (bottom_le S.role) (projection D) ?_
    S.range S.inactive S.budget S.radial F.limit z pin rods
  rintro ⟨j,k⟩ pay
  apply ok.paid j k
  rintro rfl;exact pay (D.diagonal j)

private theorem locate : ∀ w : I→Fin 3,
    ((DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0=2 ∧ DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 2=4) ∨ (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0=3 ∧ DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 2=3) ∨
      (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0=3 ∧ DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 2=4 ∧ DiskCovering.N30.Lower.Classification.EighteenFan.Bands.no_shared_end w)) →
    DiskCovering.N30.Lower.Classification.EighteenFan.Bands.cuts w 0≤2 → DiskCovering.N30.Lower.Classification.EighteenFan.Bands.cuts w 2≤2 →
      (∃ k : I,∃ s : DiskCovering.N30.Lower.Classification.EighteenFan.Bands.Shape,∀i,w (k+i)=DiskCovering.N30.Lower.Classification.EighteenFan.Bands.colour s i) ∨
      (∃ k : I,∃ s : Shape,∀i,w (k+i)=paint s i):=by native_decide

private theorem crosses : ∀s : Shape,∀j : Fin 4,
    (paint s ((finRotate 9).symm (ports s j))=DiskCovering.N30.Lower.Classification.EighteenFan.Bands.leaf j ∧ paint s (ports s j)≠DiskCovering.N30.Lower.Classification.EighteenFan.Bands.leaf j) ∨
    (paint s ((finRotate 9).symm (ports s j))≠DiskCovering.N30.Lower.Classification.EighteenFan.Bands.leaf j ∧ paint s (ports s j)=DiskCovering.N30.Lower.Classification.EighteenFan.Bands.leaf j):=by decide +kernel

variable (M P)
theorem path_excluded (hk : P.size=9) (hb : M.diagram.B=18) (hn : M.diagram.m=30)
    (whole : originalBlock M.root=interiorSites M.diagram.center)
    {x y z : Fin M.diagram.m} (deep : deepSites M.diagram.center={x,y,z})
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z)
    (charge : ((neighbors M.diagram.center x).card=4 ∧ (neighbors M.diagram.center z).card=6) ∨
      ((neighbors M.diagram.center x).card=5 ∧ (neighbors M.diagram.center z).card=5) ∨
      ((neighbors M.diagram.center x).card=5 ∧ (neighbors M.diagram.center z).card=6 ∧ DiskCovering.N30.Lower.Classification.EighteenFan.Bands.SeparateLeaves P x z)) : False:=by
  obtain ⟨w,fx,fz,cx,cz,sep,physical⟩:=DiskCovering.N30.Lower.Classification.EighteenFan.Bands.original_runs M P hk hb hn whole deep xy yz xz no
  have counts : (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0=2 ∧ DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 2=4) ∨ (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0=3 ∧ DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 2=3) ∨
      (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 0=3 ∧ DiskCovering.N30.Lower.Classification.EighteenFan.Bands.freq w 2=4 ∧ DiskCovering.N30.Lower.Classification.EighteenFan.Bands.no_shared_end w):=by
    rcases charge with h|h|⟨a,b,distinct⟩
    · left;omega
    · right;left;omega
    · exact Or.inr (Or.inr ⟨by omega,by omega,sep distinct⟩)
  rcases locate w counts cx cz with ⟨k,s,word⟩|⟨k,s,word⟩
  · obtain ⟨T,_,_,_⟩:=physical k (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.colour s) (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.port s) word (DiskCovering.N30.Lower.Classification.EighteenFan.Bands.crossing s)
    exact DiskCovering.N30.Lower.Classification.EighteenFan.Bands.excluded T hb.le whole
  · obtain ⟨T,_,_,_⟩:=physical k (paint s) (ports s) word (crosses s)
    exact excluded T hb.le whole

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Capped
