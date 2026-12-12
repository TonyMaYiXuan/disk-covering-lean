module

public import DiskCovering.N30.Lower.B16.OneDeep.Transfer
public import DiskCovering.N30.Lower.B17.OneDeep.HarmonicWindow

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.EdgeGroups
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

inductive Kind where
  | neighbors
  | exterior
  | mixed
  deriving DecidableEq

section Ring
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {Q : Finset (Fin D.m)} (P : Data D.center Q) (z : Fin D.m)

def near (i : Fin P.size) : ℕ:=if P.vertex i∈neighbors D.center z then 1 else 0

def kind (i : Fin P.size) : Kind:=
  if P.vertex i∈neighbors D.center z then
    if P.vertex (finRotate P.size i)∈neighbors D.center z then .neighbors else .mixed
  else if P.vertex (finRotate P.size i)∈neighbors D.center z then .mixed else .exterior

def flag (c : Kind) (i : Fin P.size) : ℕ:=if kind D P z i=c then 1 else 0
def total (c : Kind) : ℕ:=∑ i, flag D P z c i
def group (o : Fin D.B) (c : Kind) : ℕ:=∑ i∈B16.OneDeep.edges D P o,flag D P z c i

theorem actual (i : Fin P.size) : (P.outsideFace i).val={P.vertex i,P.vertex (finRotate P.size i),
    D.boundary.owner (owner D P i)}:=by rw [owner_id,P.outside_vertices]

private theorem one (i : Fin P.size) :
    flag D P z .neighbors i+flag D P z .exterior i+flag D P z .mixed i=1:=by
  cases h:kind D P z i <;> simp [flag,h]

theorem ends (i : Fin P.size) :
    2*flag D P z .neighbors i+flag D P z .mixed i=near D P z i+near D P z (finRotate P.size i):=by
  by_cases l : P.vertex i∈neighbors D.center z <;>
    by_cases r : P.vertex (finRotate P.size i)∈neighbors D.center z <;>
    simp only [flag,kind,near,l,r,ite_true,ite_false,reduceCtorEq]

theorem group_count (o : Fin D.B) :
    group D P z o .neighbors+group D P z o .exterior+group D P z o .mixed=(B16.OneDeep.edges D P o).card:=by
  simp only [group,←Finset.sum_add_distrib,one D P z]
  simp

theorem pooled (c : Kind) : (∑ o,group D P z o c)=total D P z c:=by
  simp only [group,B16.OneDeep.edges,Finset.sum_filter,total]
  rw [Finset.sum_comm]
  simp

theorem all_edges : total D P z .neighbors+total D P z .exterior+total D P z .mixed=P.size:=by
  simp only [total,←Finset.sum_add_distrib,one D P z]
  simp

theorem neighbor_ends :
    2*total D P z .neighbors+total D P z .mixed=2*∑ i,near D P z i:=by
  simp only [total,Finset.mul_sum,←Finset.sum_add_distrib,ends D P z]
  rw [Finset.sum_add_distrib,Equiv.sum_comp (finRotate P.size) (near D P z),←two_mul,Finset.mul_sum]

end Ring

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable {z : Fin M.diagram.m}

theorem on_rim (full : originalBlock M.root=M.diagram.interiorSites)
    (hz : deepSites M.diagram.center={z}) {y : Fin M.diagram.m}
    (yN : y∈neighbors M.diagram.center z) : ∃ i,P.vertex i=y:=by
  let D:=M.diagram
  have zin : z∈deepSites D.center:=by rw [hz];simp
  have adj:=mem_neighbors.mp yN
  have inside : y∈D.interiorSites:=by
    apply mem_interiorSites.mpr
    intro bad
    exact (Finset.mem_sdiff.mp zin).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp zin).1,y,bad,adj⟩)
  have shell : y∈shellSites D.center:=by
    by_contra bad
    have deep : y∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨inside,bad⟩
    rw [hz,Finset.mem_singleton] at deep
    exact adj.1 deep.symm
  have present : y∈Finset.univ.image P.vertex:=P.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨full.symm ▸ inside,shell⟩
  obtain ⟨i,_,h⟩:=Finset.mem_image.mp present
  exact ⟨i,h⟩

theorem degree (full : originalBlock M.root=M.diagram.interiorSites)
    (hz : deepSites M.diagram.center={z}) :
    (∑ i,near M.diagram P z i)=(neighbors M.diagram.center z).card:=by
  let D:=M.diagram
  let N:=neighbors D.center z
  let ids:=Finset.univ.filter (fun i : Fin P.size=>P.vertex i∈N)
  have eq : ids.image P.vertex=N:=by
    ext y
    constructor
    · intro hit
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hit
      exact (Finset.mem_filter.mp hi).2
    · intro yN
      obtain ⟨i,h⟩:=on_rim M P full hz yN
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [h];exact yN⟩,h⟩
  have count:=congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ P.vertex.injective] at count
  simpa [near,ids,N,D] using count

/-- The actual NN, EE and mixed edge counts come from the original cyclic
shell names; in particular d₂ is the true number of EE edges. -/
theorem original_counts (full : originalBlock M.root=M.diagram.interiorSites)
    (hz : deepSites M.diagram.center={z}) :
    let D:=M.diagram
    let g:=(neighbors D.center z).card
    let nn:=total D P z .neighbors
    let ee:=total D P z .exterior
    let mixed:=total D P z .mixed
    nn+P.size=2*g+ee ∧ mixed+2*g+2*ee=2*P.size:=by
  dsimp only
  have sum:=all_edges M.diagram P z
  have d:=neighbor_ends M.diagram P z
  rw [degree M P full hz] at d
  omega

end
end DiskCovering.N30.Lower.B17.OneDeep.EdgeGroups
