module

public import DiskCovering.N27.Lower.Residual.OwnerArcGeometry
meta import DiskCovering.N27.Lower.Residual.OwnerArcGeometry
public import DiskCovering.N27.Lower.Residual.ActualFillingSlots
meta import DiskCovering.N27.Lower.Residual.ActualFillingSlots

@[expose] public section


/-! The complete selected four- and five-owner short-side fillings are
the actual Catalan fans.  The original F₂ filling, its physical labels,
its genuine pair incidences, and the actual no-four-clique theorem supply
every premise of the shared finite triangle gate. -/
namespace DiskCovering.N27.Lower.Residual.OwnerArcFilling
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteTriangleFan DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

theorem adjacent_of_owner_pair_eq {u v a b : Fin C.ownerCycle.count}
    (hpair : s(u,v)=s(a,b))
    (hadj : (actualLinkSkeleton C.centers).Adj (C.ownerCycle.owner a) (C.ownerCycle.owner b)) :
    (actualLinkSkeleton C.centers).Adj (C.ownerCycle.owner u) (C.ownerCycle.owner v) := by
  rcases Sym2.eq_iff.mp hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hadj
  · exact voronoiDualGraph_symmetric C.centers hadj

theorem arc_ring_adjacent (hB : C.ownerCycle.count≤18)
    (start : Fin C.ownerCycle.count) {length : ℕ} (hl : length≤4)
    (hlower : 2≤length) (hlt : length<C.ownerCycle.count)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (u v : Fin (length+1)) (hring : ringPair u v) :
    (actualLinkSkeleton C.centers).Adj (site C start u.val) (site C start v.val) := by
  rcases DiskCovering.N27.Lower.Residual.OwnerArcData.ring_edge_cases hB hl hlower hlt start u v hring with h|⟨j,h⟩
  · exact adjacent_of_owner_pair_eq C h chord
  · exact adjacent_of_owner_pair_eq C h (step_adjacent C start j.val)

theorem arc_chain_ring (hB : C.ownerCycle.count≤18)
    (start : Fin C.ownerCycle.count) {length : ℕ} (hl : length≤4)
    (hlower : 2≤length) (hlt : length<C.ownerCycle.count)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (u v : Fin (length+1))
    (hadj : (actualLinkSkeleton C.centers).Adj (site C start u.val) (site C start v.val)) :
    (filling C start length chord).chain
      (C.actualPairEdge (site C start u.val) (site C start v.val) hadj)=
        if ringPair u v then 1 else 0 := by
  change closedChain C start length chord _=_
  rw [closedChain_eval C start length chord (index C start u.val) (index C start v.val)
    (C.actualPairEdge (site C start u.val) (site C start v.val) hadj) rfl]
  exact DiskCovering.N27.Lower.Residual.OwnerArcData.coefficient_ring hB hl hlower hlt start u v
    (fun he => hadj.1 (congrArg (fun i : Fin (length+1) => site C start i.val) he))

theorem arc_filling_input {t : ℕ} (hB : C.ownerCycle.count≤18)
    (ha : C.outsideBlock.card=0) (start : Fin C.ownerCycle.count)
    {length : ℕ} (hl : length≤4) (hlower : 2≤length) (hlt : length<C.ownerCycle.count)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (hcount : length+1<(supporters C).card)
    (slots : Fin t → Triangle (length+1))
    (hslots : ∀ A : Finset (Fin (length+1)),A.card=3 →
      ∃! j,DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan.vertices (slots j)=A) :
    FillingInput slots (DiskCovering.N27.Lower.Residual.ActualFillingSlots.row (filling C start length chord).faces
      (fun i : Fin (length+1) => site C start i.val) slots) := by
  apply DiskCovering.N27.Lower.Residual.ActualFillingSlots.filling_input (filling C start length chord)
    (fun i : Fin (length+1) => site C start i.val)
    (arc_site_injective C hB start hl hlt) ?_ slots hslots
    (fun u v _hr hring => arc_ring_adjacent C hB start hl hlower hlt chord u v hring)
    (arc_chain_ring C hB start hl hlower hlt chord)
  intro f hf v hv
  have hm := supported_on_arc C ha start length chord hcount f hf hv
  obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp hm
  exact ⟨⟨j,Finset.mem_range.mp hj⟩,hv⟩

theorem arc_four_actual_fan (hB : C.ownerCycle.count≤18)
    (ha : C.outsideBlock.card=0) (start : Fin C.ownerCycle.count)
    (hlt : 3<C.ownerCycle.count)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start 3))
    (hcount : 4<(supporters C).card) :
    DiskCovering.N27.Lower.Residual.ActualFillingSlots.ActualFan (filling C start 3 chord).faces
      (fun i : Fin 4 => site C start i.val) := by
  have hinj := arc_site_injective C hB start (by decide : 3≤4) hlt
  have hcover : ∀ f∈(filling C start 3 chord).faces,∀ v∈f.val,
      ∃ i : Fin 4,site C start i.val=v := by
    intro f hf v hv
    obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp
      (supported_on_arc C ha start 3 chord hcount f hf hv)
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,hv⟩
  have htriple : ∀ (p : Fin 4) (k : Fin 2),
      ({p,(finRotate 4)^[k.val+1] p,
        (finRotate 4)^[k.val+2] p} : Finset (Fin 4)).card=3 := by native_decide
  apply DiskCovering.N27.Lower.Residual.ActualFillingSlots.actual_fan _ _ hinj hcover triangles4 triangles4_slots htriple
  exact filling4_isFan _ (arc_filling_input C hB ha start (by decide) (by decide)
    hlt chord hcount triangles4 triangles4_slots)

theorem arc_five_actual_fan (hB : C.ownerCycle.count≤18)
    (ha : C.outsideBlock.card=0) (start : Fin C.ownerCycle.count)
    (hlt : 4<C.ownerCycle.count)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start 4))
    (hcount : 5<(supporters C).card) :
    DiskCovering.N27.Lower.Residual.ActualFillingSlots.ActualFan (filling C start 4 chord).faces
      (fun i : Fin 5 => site C start i.val) := by
  have hinj := arc_site_injective C hB start (by decide : 4≤4) hlt
  have hcover : ∀ f∈(filling C start 4 chord).faces,∀ v∈f.val,
      ∃ i : Fin 5,site C start i.val=v := by
    intro f hf v hv
    obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp
      (supported_on_arc C ha start 4 chord hcount f hf hv)
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,hv⟩
  have htriple : ∀ (p : Fin 5) (k : Fin 3),
      ({p,(finRotate 5)^[k.val+1] p,
        (finRotate 5)^[k.val+2] p} : Finset (Fin 5)).card=3 := by native_decide
  apply DiskCovering.N27.Lower.Residual.ActualFillingSlots.actual_fan _ _ hinj hcover triangles5 triangles5_slots htriple
  exact filling5_isFan _ (arc_filling_input C hB ha start (by decide) (by decide)
    hlt chord hcount triangles5 triangles5_slots)


end
end DiskCovering.N27.Lower.Residual.OwnerArcFilling
