module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal
public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroLowSpoke
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineArea

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock B16.StarFaceGeometry B16.TwoFiveStars
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical Leaves.K9.LeafNineTariff
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem credit (F : Finset D.Face) (c : ℝ) (fee : c≤∑f∈F,tax D.rho f)
    (hr : D.rho≤(U:ℝ)) :
    D.rho^2*(∑f∈F,area f D.rho)≤((F.card:ℝ)*(maximum:ℝ)-c)*(U:ℝ)^2:=by
  have bound:=Finset.sum_le_sum (s:=F) (f:=fun _=>maximumArea) (g:=fun _=>(maximum:ℝ))
    (fun _ _=>Leaves.K9.LeafNineArea.maximum_upper)
  simp only [Finset.sum_const,nsmul_eq_mul] at bound
  simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at fee
  have cap:(∑f∈F,area f D.rho)≤(F.card:ℝ)*(maximum:ℝ)-c:=by linarith only [bound,fee]
  have pos:=Finset.sum_nonneg (s:=F) (fun f _=>B16.Leaf.amount_nonnegative D f)
  calc
    _≤D.rho^2*((F.card:ℝ)*(maximum:ℝ)-c) := mul_le_mul_of_nonneg_left cap (sq_nonneg _)
    _≤_ := by
      rw [mul_comm (D.rho^2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.radius_nonneg hr 2) (pos.trans cap)

theorem increase (S T : Finset D.Face) (sub : S⊆T) :
    (∑f∈S,tax D.rho f)≤∑f∈T,tax D.rho f:=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun f _ _=>tax_nonneg D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f)

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "G" => M.diagram

theorem sizes (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q G) (S : Classification.OriginalShape.Shape M P) :
    (DiskCovering.N30.Lower.B17.Leaf.core M).card=24-P.size ∧ (paidCollar M P).card=24:=by
  have cardQ:(originalBlock M.root).card=13:=by
    rw [whole]
    have part:=owner_partition M.diagram
    change M.diagram.B+(Q M.diagram).card=M.diagram.m at part
    omega
  have faceCount:=S.faces
  have ncore:(DiskCovering.N30.Lower.B17.Leaf.core M).card+P.size=24:=by
    change (faces M.diagram.center (originalBlock M.root)).card+P.size=24
    rw [B16.Individual.RimFlux.count_eq];omega
  have dis:Disjoint (DiskCovering.N30.Lower.B17.Leaf.core M) (Finset.univ.image P.outsideFace):=by
    apply Finset.disjoint_left.mpr
    intro f core mem
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
    have inside:(P.outsideFace i).val⊆originalBlock M.root:=(Finset.mem_filter.mp core).2
    have owner:P.support i∈(P.outsideFace i).val:=by rw [P.outside_vertices];simp
    exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (originalBlock_subset M.root (inside owner)) (P.support_outer i)
  constructor
  · omega
  · rw [paidCollar,Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ (rim_faces_injective M P),Finset.card_univ,Fintype.card_fin]
    exact ncore

theorem subset_after_cut (t : Finset M.diagram.Face)
    (allShell : ∀f∈t,f.val⊆DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites M.diagram.center) :
    paidBase M⊆DiskCovering.N30.Lower.B17.Leaf.core M\t:=by
  intro f h
  obtain ⟨inside,deep⟩:=Finset.mem_filter.mp h
  exact Finset.mem_sdiff.mpr ⟨inside,fun hm=>deep (allShell f hm)⟩

theorem shell_flux : B16.Individual.RimFlux.flux G P/2=M.diagram.rho^2*(∑f∈DiskCovering.N30.Lower.B17.Leaf.core M,area f M.diagram.rho):=by
  have a:=B16.Individual.RimFlux.flux_eq G P
  change _=∑f∈DiskCovering.N30.Lower.B17.Leaf.core M,∑e∈DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f),
    cross (M.diagram.center e.1) (M.diagram.center e.2) at a
  simp_rw [Classification.OwnerAreaBudget.face_flux_eq G] at a
  rw [←Finset.mul_sum] at a
  linarith only [a]

structure Bounds (t : Finset M.diagram.Face) (b j : ℚ) : Prop where
  owner : Classification.OwnerAreaBudget.flux G/2≤(41*(maximum:ℝ)-max (1/3) (j:ℝ))*(U:ℝ)^2
  shell : B16.Individual.RimFlux.flux G P/2≤(((24-P.size:ℕ):ℝ)*(maximum:ℝ)-b)*(U:ℝ)^2
  cut : B16.Individual.RimFlux.flux G P/2-M.diagram.rho^2*(∑f∈t,area f M.diagram.rho)≤
    (((24-P.size-t.card:ℕ):ℝ)*(maximum:ℝ)-b)*(U:ℝ)^2
  collar : M.diagram.rho^2*(∑f∈paidCollar M P,area f M.diagram.rho)≤(24*(maximum:ℝ)-j)*(U:ℝ)^2

theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q G)
    (S : Classification.OriginalShape.Shape M P) (low : ∃v∈Q G,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (t : Finset M.diagram.Face) (kept : t⊆DiskCovering.N30.Lower.B17.Leaf.core M)
    (allShell : ∀f∈t,f.val⊆DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites M.diagram.center) (b j : ℚ)
    (small : (b:ℝ)≤∑f∈paidBase M,tax M.diagram.rho f) (joint : (j:ℝ)≤∑f∈paidCollar M P,tax M.diagram.rho f) :
    Bounds M P t b j:=by
  have hr:=Leaves.K9.LeafNineArea.original_radius M
  have ct:=sizes M P hm hb whole S
  have cutSet:=subset_after_cut M t allShell
  have all:max (1/3:ℝ) (j:ℝ)≤∑f : M.diagram.Face,tax M.diagram.rho f:=
    max_le (Model.ZeroLowSpoke.disk M whole low) (joint.trans (increase G _ _ (Finset.subset_univ _)))
  have total:=credit G Finset.univ _ all hr
  have card : Fintype.card M.diagram.Face=41:=by have h:=Classification.UnifiedKernels.OriginalNetwork.face_count G;omega
  rw [Finset.card_univ,card] at total
  have sc:=credit G (DiskCovering.N30.Lower.B17.Leaf.core M) _ (small.trans (increase G _ _ (fun f h=>(Finset.mem_filter.mp h).1))) hr
  have tr:=credit G _ _ (small.trans (increase G _ _ cutSet)) hr
  have co:=credit G _ _ joint hr
  rw [ct.1] at sc
  rw [Finset.card_sdiff_of_subset kept,ct.1] at tr
  rw [ct.2] at co
  constructor
  · rw [Classification.OwnerAreaBudget.flux_eq];linarith only [total]
  · rw [shell_flux];exact sc
  · rw [shell_flux,←Finset.sum_sdiff kept (f:=fun f=>area f M.diagram.rho),mul_add]
    linarith only [tr]
  · exact co

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas
