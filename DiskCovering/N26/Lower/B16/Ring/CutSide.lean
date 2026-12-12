module

public import DiskCovering.N26.Lower.B16.Ring.Cuts

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Cuts.Cut
open DiskCovering.N26.Lower.Residual (edge)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {hb : D.B=16}
  {a b : Fin 16} {z : Fin D.m} (P : Cut D hb a b z)

private theorem radial_zero (zI : z∈interiorSites D.center) {w : Fin D.m}
    (wz : w≠z) (wp : w≠owner D hb ((finRotate 16).symm b))
    (adj : VoronoiAdjacent D.center (owner D hb b) w) :
    edgeCoefficient P.coeff (edgeOfAdjacent adj)=0 := by
  let e := edgeOfAdjacent adj
  have bz : owner D hb b≠z := fun eq => mem_interiorSites.mp zI (eq ▸ D.boundary.owner_boundary _)
  have off : z∉e.val := by simp [e,edgeOfAdjacent,bz.symm,wz.symm]
  have ea : e≠edgeOfAdjacent P.az := by intro h; apply off; rw [h]; simp [edgeOfAdjacent]
  have eb : e≠edgeOfAdjacent P.zb := by intro h; apply off; rw [h]; simp [edgeOfAdjacent]
  change edgeCoefficient _ e=0
  rw [P.coefficient]
  simp only [chain,Pi.add_apply,atom,ite_eq_right ea,ite_eq_right eb,add_zero]
  by_cases h : e.val∈(DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary)
  · obtain ⟨j,hj⟩ := (on_rim D hb e).mp h
    have phys := congrArg Subtype.val hj
    change (rimEdge D hb j).val={owner D hb b,w} at phys
    rw [rim_val] at phys
    have Bmem : owner D hb b∈({owner D hb j,owner D hb (finRotate 16 j)}:Finset _) := by rw [phys]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton,(owner_injective D hb).eq_iff] at Bmem
    rcases Bmem with rfl|bn
    · have endBefore : ¬before a b b := lt_irrefl _
      rw [←hj,value_rim,ite_eq_right endBefore]
    · have Wmem : w∈({owner D hb j,owner D hb (finRotate 16 j)}:Finset _) := by rw [phys]; simp
      have wj : w=owner D hb j := by
        simpa only [Finset.mem_insert,Finset.mem_singleton,←bn,adj.1.symm,or_false] using Wmem
      exact (wp (by rw [wj,bn,(finRotate 16).symm_apply_apply])).elim
  · exact value_off D hb a b e h

private theorem adjacent_in {x y : Fin D.m} (f : D.Face) (xy : x≠y) (xF : x∈f.val) (yF : y∈f.val) :
    VoronoiAdjacent D.center x y :=
  ⟨xy,f.witness,f.witness_mem D.normalizedCover.no_three_collinear x xF,
    f.witness_mem D.normalizedCover.no_three_collinear y yF⟩

/-- Reading the actual oriented path of faces at the ending boundary
owner fixes the side of the cut. The face whose positive edge is z→b
lies before the cut spoke when starting at the outgoing outer edge. -/
theorem incoming_side_zero (zI : z∈interiorSites D.center) (f : D.Face)
    (dir : (z,owner D hb b)∈directedEdges (positiveTriangle f)) : P.coeff f=0 := by
  let t := finCongr hb.symm b
  let B := owner D hb b
  let S := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.outer D.boundary D.normalizedCover D.rho_half t
  let left := fun j : Fin (S.length-1) => (⟨j.val,by have := j.isLt; omega⟩ : Fin S.length)
  let right := fun j : Fin (S.length-1) => (⟨j.val+1,by have := j.isLt; omega⟩ : Fin S.length)
  have shape (j : Fin (S.length-1)) : (S.face j).val={B,S.vertex (left j),S.vertex (right j)} := S.face_vertices j
  have center (j : Fin (S.length-1)) : B∈(S.face j).val := by rw [shape]; simp
  have lo (j : Fin (S.length-1)) : S.vertex (left j)∈(S.face j).val := by rw [shape]; simp
  have hi (j : Fin (S.length-1)) : S.vertex (right j)∈(S.face j).val := by rw [shape]; simp
  obtain ⟨_,_,hzf,hBf,_⟩ := directed_edge_owners D.normalizedCover f dir
  obtain ⟨q,hq⟩ := S.face_complete f trivial hBf
  have bz : z≠B := fun h => mem_interiorSites.mp zI (h.symm ▸ D.boundary.owner_boundary _)
  have different : z≠S.vertex (left q) := by
    intro eq
    have e : (B,S.vertex (left q))∈directedEdges (positiveTriangle (S.face q)) := S.face_direction q
    rw [hq,←eq] at e
    exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f dir e
  have zr : z=S.vertex (right q) := by
    rw [←hq,shape] at hzf
    simpa only [Finset.mem_insert,Finset.mem_singleton,bz,different,false_or] using hzf
  have prev : D.boundary.owner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev D.boundary t)=
      owner D hb ((finRotate 16).symm b) := by
    apply congrArg D.boundary.owner
    apply (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.eq_prev_of_next D.boundary ?_).symm
    rw [←DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Cuts.next D hb ((finRotate 16).symm b),(finRotate _).apply_symm_apply]
  have step_zero (j : Fin (S.length-1)) (jq : j.val≤q.val)
      (adj : VoronoiAdjacent D.center B (S.vertex (left j))) :
      edgeCoefficient P.coeff (edgeOfAdjacent adj)=0 := by
    apply P.radial_zero zI
    · rw [zr]
      intro eq
      have hh := congrArg Fin.val (S.vertex.injective eq)
      change j.val=q.val+1 at hh
      omega
    · intro eq
      have endpoint := eq.trans (prev.symm.trans S.last_eq.symm)
      have hh := congrArg Fin.val (S.vertex.injective endpoint)
      change j.val=S.length-1 at hh
      omega
  have propagate (k : ℕ) (kq : k≤q.val) (kl : k<S.length-1) : P.coeff (S.face ⟨k,kl⟩)=0 := by
    induction k with
    | zero =>
      let j : Fin (S.length-1) := ⟨0,kl⟩
      have first : S.vertex (left j)=owner D hb (finRotate 16 b) := by
        rw [show left j=⟨0,by have := S.length_ge_two; omega⟩ from Fin.ext rfl,S.first_eq]
        change D.boundary.owner (D.boundary.next t)=D.boundary.owner (finCongr hb.symm (finRotate 16 b))
        rw [DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Cuts.next D hb b]
      let edge := adjacent_in (S.face j) (S.vertex_ne (left j)).symm (center j) (lo j)
      let e := edgeOfAdjacent edge
      have ne : e=rimEdge D hb b := by
        apply Subtype.ext
        change {owner D hb b,S.vertex (left j)}=(rimEdge D hb b).val
        rw [first,rim_val]
      have mark : e.val∈(DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary) := (on_rim D hb _).mpr ⟨b,ne.symm⟩
      obtain ⟨p,hp,h₁,h₂⟩ := ((DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.pair_mem_boundaryEdges_iff D.boundary) D.normalizedCover D.rho_half e.src_ne_dst).mp
        (e.val_eq ▸ mark)
      apply boundary_edge_face_zero D.normalizedCover P.coeff e (step_zero j kq edge) hp h₁ h₂
      exact Finset.insert_subset_iff.mpr ⟨center j,Finset.singleton_subset_iff.mpr (lo j)⟩
    | succ k ih =>
      let j : Fin (S.length-1) := ⟨k+1,kl⟩
      let h : Fin (S.length-1) := ⟨k,by omega⟩
      have same : right h=left j := Fin.ext rfl
      let edge := adjacent_in (S.face j) (S.vertex_ne (left j)).symm (center j) (lo j)
      have tj : touch (S.face j) (edgeOfAdjacent edge) :=
        Finset.insert_subset_iff.mpr ⟨center j,Finset.singleton_subset_iff.mpr (lo j)⟩
      have th : touch (S.face h) (edgeOfAdjacent edge) :=
        Finset.insert_subset_iff.mpr ⟨center h,Finset.singleton_subset_iff.mpr (same ▸ hi h)⟩
      by_contra bad
      exact (nonzero_across_edge D.normalizedCover P.coeff _ (step_zero j kq edge) tj th bad)
        (ih (by omega) (by omega))
  rw [←hq]
  exact propagate q.val le_rfl q.isLt

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Cuts.Cut
