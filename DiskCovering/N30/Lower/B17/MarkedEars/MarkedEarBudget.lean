module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoft

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarBudget
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16.StarFaceGeometry B16.TwoFiveStars Unmarked.ZeroTaxPhysical Leaves.K9.LeafNineTariff
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram

/-- Removing an original all-owner face leaves every face incident with an interior site.
Consequently both the 4/5-degree loss and the augmented central loss remain available. -/
theorem retained (f : M.diagram.Face) (pure : f∈layer D (Q D) 0)
    (whole : originalBlock M.root=Q D) (low : ∃v∈Q D,(neighbors M.diagram.center v).card≤5) (j : ℝ)
    (fee : j≤∑t∈paidCollar M P,tax M.diagram.rho t) :
    max (1/3:ℝ) j≤∑t∈(Finset.univ.erase f),tax M.diagram.rho t:=by
  let remain:=(Finset.univ : Finset M.diagram.Face).erase f
  have untouched (t : M.diagram.Face) (i : Fin M.diagram.m) (z:i∈Q D) (inT:i∈t.val) : t∈remain:=by
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    have zero : (t.val∩Q D).card=0:=(Finset.mem_filter.mp pure).2
    have pos:=Finset.card_pos.mpr (show (t.val∩Q D).Nonempty from ⟨i,Finset.mem_inter.mpr ⟨inT,z⟩⟩)
    omega
  have included : paidCollar M P⊆remain:=by
    intro t ht
    rcases Finset.mem_union.mp ht with c|c
    · have inside : t.val⊆originalBlock M.root:=(Finset.mem_filter.mp c).2
      obtain ⟨i,im⟩:=Finset.card_pos.mp (show 0<t.val.card by rw [t.card];decide)
      exact untouched t i (whole ▸ inside im) im
    obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp c
    apply untouched _ (P.vertex s) (whole ▸ (Finset.mem_inter.mp (P.vertex_mem s)).1)
    rw [P.outside_vertices];simp
  obtain ⟨v,vi,deg⟩:=low
  obtain ⟨u,ui,near⟩:=DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_neighbor_exists M.root (by have h:=M.block_size;omega) (whole.symm ▸ vi)
  exact max_le (Unmarked.Model.ZeroLowSpoke.low_spoke_tax_on D vi (by change u ∈ Q D; rw [←whole]; exact ui) near deg remain untouched)
    (fee.trans (Unmarked.ZeroAreas.increase D (paidCollar M P) remain included))

theorem shaved (hm : M.diagram.m=30) (hb : M.diagram.B=17) (f : M.diagram.Face) (pure : f∈layer D (Q D) 0)
    (whole : originalBlock M.root=Q D) (low : ∃v∈Q D,(neighbors M.diagram.center v).card≤5) (j : ℝ)
    (fee : j≤∑t∈paidCollar M P,tax M.diagram.rho t) :
    Classification.OwnerAreaBudget.flux D/2-M.diagram.rho^2*area f M.diagram.rho≤
      (40*(maximum:ℝ)-max (1/3:ℝ) j)*(U:ℝ)^2:=by
  have cap:=Unmarked.ZeroAreas.credit D (Finset.univ.erase f) _ (retained M P f pure whole low j fee) (Leaves.K9.LeafNineArea.original_radius M)
  have card : Fintype.card M.diagram.Face=41:=by have h:=Classification.UnifiedKernels.OriginalNetwork.face_count D;omega
  have remaining:(Finset.univ.erase f).card=40:=by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,card]
  have all:=Finset.sum_erase_add (Finset.univ : Finset M.diagram.Face) (fun t=>area t M.diagram.rho) (Finset.mem_univ f)
  rw [remaining] at cap
  rw [Classification.OwnerAreaBudget.flux_eq]
  change _ ≤ (40*(maximum:ℝ)-max (1/3:ℝ) j)*(U:ℝ)^2
  nlinarith only [cap,congrArg (M.diagram.rho^2*·) all]

/-- Soft mode with coefficient five prices the true unsaturated responsibility leg. -/
theorem switch {n : ℕ} {R : ℝ} (G : RadialStrictVoronoiCover n R) (hU : G.rho≤(U:ℝ))
    (i : Fin G.B) (f : G.Face) {v : Fin G.m} (a : G.boundary.owner i∈f.val)
    (b : G.boundary.owner (G.boundary.next i)∈f.val) (c:v∈f.val)
    (na:v≠G.boundary.owner i) (nb:v≠G.boundary.owner (G.boundary.next i)) :
    let A:=G.center (G.boundary.owner i)
    let B:=G.center (G.boundary.owner (G.boundary.next i))
    let q:=G.boundary.switch i
    sqDist (G.center v) (B16.Individual.ReflectedSlack.other A B q)+5*sqDist q A≤6*(U:ℝ)^2:=by
  have rp:=Classification.OwnerAreaBudget.positive_radius G
  have small:(U:ℝ)≤1/3:=by norm_num [U]
  have geom:=B16.Individual.ReflectedSlack.physical G rp (by linarith only [hU,small]) i f a b c na nb
  dsimp only at geom ⊢
  have nonneg : 0≤sqDist (G.boundary.switch i) (G.center (G.boundary.owner i)):=by unfold sqDist;positivity
  simpa only [show (1 + 5 : ℝ) = 6 by norm_num] using
    Leaves.K9.LeafNineSoft.radius_transfer rp hU nonneg (G.anchor_rods i).2 geom (show 1≤5*(U:ℝ) by norm_num [U])

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarBudget
