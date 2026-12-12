module

public import DiskCovering.N30.Lower.B17.Leaf.FlankPrices
public import DiskCovering.Geometry.CentralPatch.CentralPatchLinkDegree

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroLowSpoke
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.StarFaceGeometry B16.TwoFiveStars
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem across_spoke {x y a : Fin D.m} (hy : y∈D.interiorSites)
    (f : D.Face) (xy : x≠y) (xa : x≠a) (ya : y≠a) (hf : f.val={x,y,a}) :
    ∃u : D.Face,x∉u.val ∧ y∈u.val ∧ a∈u.val ∧ Leaf.FlankPrices.Across D x f u:=by
  have incident : x∈f.val ∧ y∈f.val ∧ a∈f.val:=by rw [hf];simp
  obtain ⟨u,diff,uy,ua⟩:=interior_edge_second_face D.normalizedCover (mem_interiorSites.mp hy)
    f incident.2.1 incident.2.2 ya
  refine ⟨u,fun ux=>diff (Subtype.ext ((u.eq_three_members xy xa ya ux uy ua).trans hf.symm)),uy,ua,incident.1,?_⟩
  intro v vf vx
  rw [hf,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at vf
  rcases vf with rfl|rfl|rfl
  · exact (vx rfl).elim
  · exact uy
  · exact ua

/-- The two faces on an interior spoke have different opposite mates.
The full five-star and both mates incur the loss on the original disk. -/
theorem low_spoke_tax_on {x y : Fin D.m} (hx : x∈D.interiorSites) (hy : y∈D.interiorSites)
    (xy : VoronoiAdjacent D.center x y) (low : (neighbors D.center x).card≤5) (T : Finset D.Face)
    (live : ∀f : D.Face,∀i : Fin D.m,i∈D.interiorSites → i∈f.val → f∈T) :
    (1/3:ℝ)≤∑f∈T,tax D.rho f:=by
  let st:=B16.StarFaceGeometry.star D.center x
  have inn:=mem_interiorSites.mp hx
  have height:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points x inn
  have positive:=Classification.OwnerAreaBudget.positive_radius D
  have keep : st⊆T:=fun f hf=>live f x hx ((mem_star _ _).mp hf)
  have grow {S : Finset D.Face} (inT : S⊆T) : (∑f∈S,tax D.rho f)≤∑f∈T,tax D.rho f:=
    Finset.sum_le_sum_of_subset_of_nonneg inT (fun f _ _=>tax_nonneg D.normalizedCover positive f)
  rcases (show (neighbors D.center x).card=4 ∨ (neighbors D.center x).card=5 by omega) with four|five
  · apply le_trans _ (grow keep)
    have area:=B16.Leaf.four_bound D inn four
    have count : st.card=4:=(star_card D.normalizedCover inn).trans four
    simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,count,Nat.cast_ofNat]
    change (∑f∈st,B16.StarFaceGeometry.area f D.rho)≤4 at area
    linarith only [area,B16.TwoFiveStars.maximum_lower]
  obtain ⟨f,fx,fy⟩:=neighbor_has_face D.normalizedCover inn (mem_neighbors.mpr xy)
  obtain ⟨g,gf,gx,gy⟩:=interior_edge_second_face D.normalizedCover inn f fx fy xy.1
  obtain ⟨a,fa,ax,ay⟩:=face_exists_third_label f x y
  obtain ⟨b,gb,bx,by'⟩:=face_exists_third_label g x y
  have A:=f.eq_three_members xy.1 ax.symm ay.symm fx fy fa
  have B:=g.eq_three_members xy.1 bx.symm by'.symm gx gy gb
  have ab : a≠b:=by intro same;apply gf;apply Subtype.ext;rw [A,B,same]
  obtain ⟨u,ux,uy,ua,fu⟩:=across_spoke D hy f xy.1 ax.symm ay.symm A
  obtain ⟨v,vx,vy,vb,gv⟩:=across_spoke D hy g xy.1 bx.symm by'.symm B
  have uv : u≠v:=by
    intro eq
    have adj {t : D.Face} {i j : Fin D.m} (ij : i≠j) (it : i∈t.val) (jt : j∈t.val) :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover t ij it jt
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points xy
      (adj ax.symm fx fa) (adj bx.symm gx gb) (adj ay.symm fy fa) (adj by'.symm gy gb)
      (adj ab (eq ▸ ua) vb)
  have outsideU : u∉st:=fun h=>ux ((mem_star _ _).mp h)
  have outsideV : v∉st:=fun h=>vx ((mem_star _ _).mp h)
  have count : st.card=5:=(star_card D.normalizedCover inn).trans five
  have bill:=Leaf.FlankPrices.five D inn five gf.symm fu gv
  change (∑f∈st,area f D.rho)+area u D.rho+area v D.rho≤7*B16.TwoFiveStars.maximumArea-1/3 at bill
  apply le_trans _ (grow (Finset.insert_subset (live u y hy uy) (Finset.insert_subset (live v y hy vy) keep)))
  rw [Finset.sum_insert (by simp [uv,outsideU]),Finset.sum_insert outsideV]
  simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,count,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [bill]

theorem low_spoke_tax {x y : Fin D.m} (hx : x∈D.interiorSites) (hy : y∈D.interiorSites)
    (xy : VoronoiAdjacent D.center x y) (low : (neighbors D.center x).card≤5) :
    (1/3:ℝ)≤∑f : D.Face,tax D.rho f:=
  low_spoke_tax_on D hx hy xy low Finset.univ (fun f _ _ _=>Finset.mem_univ f)

theorem disk {ρ : ℝ} (M : StrictModel ρ) (whole : originalBlock M.root=M.diagram.interiorSites)
    (low : ∃v∈M.diagram.interiorSites,(neighbors M.diagram.center v).card≤5) :
    (1/3:ℝ)≤∑f : M.diagram.Face,tax M.diagram.rho f:=by
  obtain ⟨x,hx,deg⟩:=low
  obtain ⟨y,hy,xy⟩:=DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_neighbor_exists M.root (by have h:=M.block_size;omega) (whole.symm ▸ hx)
  exact low_spoke_tax M.diagram hx (whole ▸ hy) xy deg

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroLowSpoke
