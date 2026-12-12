module

public import DiskCovering.N30.Lower.B18.K9.Shell.CutPrice
public import DiskCovering.N30.Lower.B18.K9.Shell.Ordinary
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineAnnulus
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length_nonneg)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile
open Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} (D : RadialStrictVoronoiCover n radius)

def balance (i : Fin D.B):=edgeCross D i/(2*upperRadius^2)-7.59*edgeTurn D i+1.5968
def ordinaryBill (f : D.Face):=area f upperRadius+(1/2)*sector D (Q D) f
def earBill (f : D.Face):=area f upperRadius+(2*1.5968-2.63)

theorem balance_nonnegative (i : Fin D.B) : 0≤balance D i:=by
  let d:=Classification.B17Profile.Switch.SeventeenProfile.chord D i
  have d0 : 0≤d:=div_nonneg (length_nonneg _) (by norm_num [upperRadius,upperRadiusQ])
  have c : 0≤chordCapacity (1/2) d:= (show 0≤d*(1+Real.sqrt (1-d^2))+(1/2)*Real.arcsin d from
    add_nonneg (mul_nonneg d0 (by positivity)) (mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr d0))).trans (le_max_left _ _)
  dsimp only [balance,d] at *
  linarith only [c,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineOrdinary.ordinary D i]

theorem cut_bill {f : DiskCovering.N30.Lower.B18.TwoEars.Subscribers D} {i : Fin D.B} (ear : Ear D f.val i) :
    ordinaryBill D f.val + earBill D (face D i)≤balance D i+balance D (N D i):=by
  obtain ⟨s,center⟩:=Finset.card_eq_one.mp (Finset.mem_filter.mp f.property).2
  have h : s∈f.val.val∩Q D:=by rw [center];simp
  obtain ⟨sf,sQ⟩:=Finset.mem_inter.mp h
  have angle : sector D (Q D) f.val=angleAt s f.val:=by rw [sector_on,center,Finset.sum_singleton]
  have cut:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCutPrice.original D ear sf sQ
  let U:=2*upperRadius^2
  have scale : U≠0:=by norm_num [U,upperRadius,upperRadiusQ]
  have actual:=Classification.B17Profile.Outer.SeventeenProfile.ear_identity D ear
  have area : area (face D i) upperRadius=edgeCross D i/U+edgeCross D (N D i)/U-
      Ears.NinePath.Retained.wedge D i (N D (N D i)):=by
    unfold Ears.NinePath.Retained.wedge
    change _=_/U+_/U-_/U
    field_simp [scale]
    dsimp [U,edgeCross,O,N] at *
    linarith only [actual]
  dsimp only [ordinaryBill,earBill,balance]
  rw [angle,area]
  dsimp only [U] at *
  linarith only [cut]

theorem ring (span : MixedSpan D) (x : InteriorVertex D.center) :
    (∑f∈layer D (Q D) 1,ordinaryBill D f)+(∑e∈layer D (Q D) 0,earBill D e)≤∑i,balance D i := by
  let L:=fun f : ↑(layer D (Q D) 1)=>lists D span f
  have localFee (f : ↑(layer D (Q D) 1)) : ordinaryBill D f.val+(∑e∈(L f).ears,earBill D e)≤
      ∑i∈(L f).edges,balance D i:=by
    rcases (L f).shape with ⟨i,eq,s,e⟩|⟨i,ear,s,e⟩
    · rw [s,e]
      have genuine : face D i∈layer D (Q D) 1:=eq.symm ▸ f.property
      have bill:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineOrdinary.face_price D i genuine
      rw [eq] at bill
      simp only [Finset.sum_empty,Finset.sum_singleton,add_zero,ordinaryBill,balance]
      linarith only [bill]
    · rw [s,e]
      have apart : i≠N D i:=fun h=>(boundary_labels D i).2.2 (congrArg (O D) h)
      simpa [apart] using cut_bill D ear
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun f _=>localFee f)
  rw [Finset.sum_add_distrib] at paid
  have hF : (∑ f : ↑(layer D (Q D) 1),ordinaryBill D f.val) = ∑ f∈layer D (Q D) 1,ordinaryBill D f :=
    (Finset.sum_subtype (layer D (Q D) 1) (fun _=>Iff.rfl) (ordinaryBill D)).symm
  rw [hF,←Finset.sum_biUnion (fun f _ g _ neq=>disjoint_ears D span neq),
    ←Finset.sum_biUnion (fun f _ g _ neq=>disjoint_edges D span neq),all_ears D span x] at paid
  exact paid.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _=>balance_nonnegative D i))

theorem total_balance : (∑i,balance D i)=Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)-
    7.59*(2*Real.pi)+(D.B:ℝ)*1.5968 := by
  have w:=DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑i,edgeTurn D i/(2*Real.pi))=1 at w
  rw [←Finset.sum_div] at w
  have g : (∑ i,edgeTurn D i)=2*Real.pi:=by
    simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi≠0)).mp w
  simp only [balance,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,g,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Classification.OwnerAreaBudget.flux,edgeCross]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "V" => M.diagram

include P whole in
/-- Necessary original inner budget for any shell count at eighteen boundary owners.
The selected shell angle on every SOO and the selected owner angle on every SSO
use the original annulus flux, also in the presence of an outer ear. -/
theorem inner_lower (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    7.59*(2*Real.pi)-18*1.5968+(ears V:ℝ)*(2*1.5968-2.63)+(1/2)*(2*Real.pi) ≤
    (∑f∈layer V (Q V) 3,area f upperRadius)+
      ∑f∈layer V (Q V) 2,(area f upperRadius-(1/2)*sector V (Finset.univ\Q V) f) := by
  have few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  have bound:=ring V (mixed_span M P whole few) M.root
  rw [total_balance,hb] at bound
  have total:=Classification.B17Profile.Outer.SeventeenProfile.layers V (fun f=>area f upperRadius)
  rw [Classification.B17Profile.Outer.SeventeenProfile.total] at total
  have flux:=Classification.B17Profile.SeventeenProfile.flux M P whole
  dsimp only at flux
  rw [whole] at flux
  simp only [ordinaryBill,earBill,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at bound ⊢
  dsimp only [ears]
  push_cast at bound
  linarith only [bound,total,flux]

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineAnnulus
