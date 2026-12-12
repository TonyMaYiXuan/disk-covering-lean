module

public import DiskCovering.N26.Lower.Minimality.FoldChart

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.LocalStars
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.ActualCentral Combinatorics.RootBlock DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.N26.Lower.Minimality.FoldChart DiskCovering.N26.Lower.Minimality.AttachmentGraph DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hR : R≤workingUpper) (hb : D.B=14)

include hR hb

theorem owner_run {x : Fin D.m} (S : Star D x) (i : Fin S.size) (s t : ℕ)
    (owners : ∀ j≤t,S.node i (s+j)∈unitBoundaryCells D.center) :
    ∃ b : Fin D.B,∀ j≤t,S.node i (s+j)=org D hb b j := by
  obtain ⟨b,start⟩ := (D.owner_iff _).1 (owners 0 (Nat.zero_le _))
  refine ⟨b,?_⟩
  intro j
  induction j with
  | zero =>
    intro _
    simpa only [org_eq,Function.iterate_zero_apply] using start.symm
  | succ j ih =>
    intro hj
    obtain ⟨c,endpt⟩ := (D.owner_iff _).1 (owners _ hj)
    have hstart := ih (by omega)
    rw [org_eq] at hstart
    have edge := (S.row i (s+j)).rotate D
    rw [hstart,show s+j+1=s+(j+1) by omega,←endpt] at edge
    have H := next_owner D hR hb edge
    rw [org_eq,Function.iterate_succ_apply',←H,endpt]

theorem four_consecutive_false {x : Fin D.m} (S : Star D x) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (xi : x∈interiorSites D.center) (i : Fin S.size) (s : ℕ)
    (owners : ∀ j≤3,S.node i (s+j)∈unitBoundaryCells D.center) : False := by
  obtain ⟨b,lab⟩ := owner_run D hR hb S i s 3 owners
  have good (j : ℕ) (hj : j<3) : TrueFace D (org D hb b j) (org D hb b (j+1)) x := by
    have H := (S.row i (s+j)).rotate D
    simpa only [Nat.add_assoc,lab j (by omega),lab (j+1) (by omega)] using H
  exact chain_false D A hR hb hm b xi (good 0 (by decide)) (good 1 (by decide)) (good 2 (by decide))

/-- Every original interior vertex of a genuine fourteen-owner, 26-site
competitor has at least two original interior neighbors. This includes
components disjoint from the main block. -/
theorem two_internal_neighbors (A : Frame D.center D.rho D.boundary) (hm : D.m=26)
    {x : Fin D.m} (xi : x∈interiorSites D.center) : 2≤(innerNeighbors D.center x).card := by
  by_contra! h
  have one : (innerNeighbors D.center x).card≤1 := by omega
  obtain ⟨S⟩ := star_exists D xi
  by_cases existsI : ∃ i : Fin S.size,S.vertex i∈interiorSites D.center
  · obtain ⟨i,ip⟩ := existsI
    have low := S.four
    let p := S.node i 0
    have pI : p∈interiorSites D.center := ip
    have n0 : p∈innerNeighbors D.center x := Finset.mem_inter.mpr ⟨mem_neighbors.mpr (S.adjacent i),pI⟩
    have rest (j : ℕ) (pos : 0<j) (hi : j<S.size) : S.node i j∈unitBoundaryCells D.center := by
      by_contra notowner
      have this : S.node i j∈innerNeighbors D.center x := Finset.mem_inter.mpr
        ⟨mem_neighbors.mpr (S.adjacent _),mem_interiorSites.mpr notowner⟩
      exact S.distinct i hi (by omega : 0<S.size) (by omega : j≠0) (Finset.card_le_one.mp one _ this _ n0)
    by_cases five : 5≤S.size
    · exact four_consecutive_false D hR hb S A hm xi i 1 (fun j hj => rest _ (by omega) (by omega))
    · have hs : S.size=4 := by omega
      obtain ⟨b,w⟩ := owner_run D hR hb S i 1 2 (fun j hj => rest _ (by omega) (by omega))
      have r0 := ((S.row i 0).rotate D).rotate D
      have r1 := (S.row i 1).rotate D
      have r2 := (S.row i 2).rotate D
      have r3 := (S.row i 3).rotate D
      have v1 : S.node i 1=org D hb b 0 := w 0 (by decide)
      have v2 : S.node i 2=org D hb b 1 := w 1 (by decide)
      have v3 : S.node i 3=org D hb b 2 := w 2 (by decide)
      have v4 : S.node i 4=p := hs ▸ S.periodic i
      exact leaf_false D A hR hb hm b pI xi (S.adjacent i).1.symm
        (by simpa only [v1,p] using r0) (by simpa only [v1,v2] using r1)
        (by simpa only [v2,v3] using r2) (by simpa only [v3,v4] using r3)
  · have allO (i : Fin S.size) : S.vertex i∈unitBoundaryCells D.center := by
      by_contra no
      exact existsI ⟨i,mem_interiorSites.mpr no⟩
    exact four_consecutive_false D hR hb S A hm xi ⟨0,by have := S.four; omega⟩ 0 (fun _ _ => allO _)

/-- All single leaves, both-leaf attachments and two-edge chains are
excluded. Any remaining nonfull block has an original attached triangle. -/
theorem triangle_of_nonfull (A : Frame D.center D.rho D.boundary) (hm : D.m=26)
    (hn : originalBlock A.root≠interiorSites D.center) :
    ∃ x y p, extra A.root={x,y} ∧ x≠y ∧ p∈originalBlock A.root ∧
      innerNeighbors D.center x={p,y} ∧ innerNeighbors D.center y={p,x} ∧
      ∃ f : D.Face, f.val={p,x,y} := by
  apply (leaf_or_triangle D hR hm hb A hn).resolve_left
  rintro ⟨x,hx,leaf⟩
  have two := two_internal_neighbors D hR hb A hm (Finset.mem_sdiff.mp hx).1
  omega

end
end DiskCovering.N26.Lower.Minimality.LocalStars
