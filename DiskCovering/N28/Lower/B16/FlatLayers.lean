module

public import DiskCovering.N28.Lower.B16.DeepCount
public import DiskCovering.N28.Lower.Classification.AttachmentBudget

@[expose] public section

namespace DiskCovering.N28.Lower.B16.FlatLayers
open Geometry.Basic (unitDisk_iff)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

include A in
private theorem edges_card (h16 : C.count=16) : (voronoiEdges d).card=65 := by
  have he := voronoi_dual_euler d (fun i => (unitDisk_iff _).mpr (by
    nlinarith only [A.diagram.normalized.radial_wall i,sq_nonneg σ])) A.diagram.normalized.no_four_cocircular
  have hf := Geometry.Radial.BoundaryFaceOrientation.face_count C A.diagram.normalized A.diagram.radius_lt_half
  omega

/-- Exterior attachments cannot fit the interior degree budget. A flat
sixteen-owner counterexample has either nine shell sites and three deep sites
or ten shell sites and two deep sites, all in the selected original block. -/
theorem routes (h16 : C.count=16)
    (hd : ∀ z∉unitBoundaryCells d,6≤(neighbors d z).card) :
    originalBlock A.root=interiorSites d ∧
      ((A.rim.size=9 ∧ (deepSites d).card=3) ∨ (A.rim.size=10 ∧ (deepSites d).card=2)) := by
  have hi := boundary_card_add_interior_card d
  rw [← C.count_eq_boundary_card,h16] at hi
  have hs := degree_budget C (by omega)
  rw [edges_card A h16,h16] at hs
  have h6 := Finset.sum_le_sum (s:=interiorSites d) (fun x hx => hd x (mem_interiorSites.mp hx))
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h6
  have hQ := Geometry.CentralPatch.CentralPatchEuler.edge_count A.diagram.normalized A.root A.rootDeep A.deep (by have := A.ten; omega) A.rim
  have hx := Finset.card_sdiff_add_card_eq_card (originalBlock_subset A.root)
  change A.outside.card+(originalBlock A.root).card=(interiorSites d).card at hx
  have ht := A.ten
  have hk := A.eight
  have upper := A.interior_edge_bound
  have eight := (DiskCovering.N28.Lower.B16.DeepCount.actual_routes A h16 hd).1
  have nz : A.outside.card=0 := by
    by_contra hh
    have h12 : A.outside.card=1 ∨ A.outside.card=2 := by omega
    rcases h12 with h|h <;> rw [h] at upper <;> norm_num [Nat.choose] at upper
    · have h8 : A.rim.size=8 := by omega
      have h := (eight h8).2
      omega
    · omega
  have Q := Finset.eq_of_subset_of_card_le (originalBlock_subset A.root) (by omega)
  have hc := DiskCovering.N28.Lower.B16.DeepCount.count_patch A
  have eq := congrArg (fun I => (edges d I).card) Q
  refine ⟨Q,?_⟩
  have kne : A.rim.size≠8 := fun h => by have h' := (eight h).2; omega
  omega

theorem six (h16 : C.count=16) (Q : originalBlock A.root=interiorSites d)
    (hk : A.rim.size=10) (hd : ∀ z∉unitBoundaryCells d,6≤(neighbors d z).card)
    (x : Fin 28) (hx : x∈interiorSites d) : (neighbors d x).card=6 := by
  have hi := boundary_card_add_interior_card d
  rw [← C.count_eq_boundary_card,h16] at hi
  have hs := degree_budget C (by omega)
  have he := Geometry.CentralPatch.CentralPatchEuler.edge_count A.diagram.normalized A.root A.rootDeep A.deep (by have := A.ten; omega) A.rim
  rw [hk, congrArg (fun S => (edges d S).card) Q, congrArg Finset.card Q] at he
  rw [edges_card A h16,h16] at hs
  have le := hd x (mem_interiorSites.mp hx)
  have hr := Finset.sum_le_sum (s:=(interiorSites d).erase x)
    (fun j hj => hd j (mem_interiorSites.mp (Finset.mem_erase.mp hj).2))
  simp only [Finset.sum_const,Finset.card_erase_of_mem hx,nsmul_eq_mul,Nat.cast_id] at hr
  have hpart := Finset.sum_erase_add (interiorSites d) (fun j => (neighbors d j).card) hx
  omega

/-- The actual sixteen-owner cycle leaves at most one owner chord at nine
shell sites and none at ten shell sites. -/
theorem owner_chord_budget (h16 : C.count=16) (hQ : originalBlock A.root=interiorSites d)
    (hd : ∀ x∉unitBoundaryCells d,6≤(neighbors d x).card) :
    (edges d (unitBoundaryCells d) \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)).card + A.rim.size ≤ 10 := by
  let O := edges d (unitBoundaryCells d)
  have bo : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) ⊆ O := by
    intro e he
    apply Finset.mem_filter.mpr
    refine ⟨(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_subset C) (by omega) he,?_⟩
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.insert_subset_iff.mpr ⟨C.owner_boundary a,Finset.singleton_subset_iff.mpr (C.owner_boundary (C.next a))⟩
  have hcount := Finset.card_sdiff_add_card_eq_card bo
  rw [(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_card C) (by omega),h16] at hcount
  have hi := boundary_card_add_interior_card d
  rw [← C.count_eq_boundary_card,h16] at hi
  have h6 := Finset.sum_le_sum (s:=interiorSites d) (fun x hx => hd x (mem_interiorSites.mp hx))
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h6
  have hE := Geometry.CentralPatch.CentralPatchEuler.edge_count A.diagram.normalized A.root A.rootDeep A.deep
    (by have := A.ten; omega) A.rim
  rw [congrArg (fun S => (edges d S).card) hQ,congrArg Finset.card hQ] at hE
  have hb := degree_budget_for O (Finset.filter_subset _ _) (fun _ he => (Finset.mem_filter.mp he).2)
  rw [edges_card A h16] at hb
  change (O \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)).card+A.rim.size≤10
  omega

end
end DiskCovering.N28.Lower.B16.FlatLayers
