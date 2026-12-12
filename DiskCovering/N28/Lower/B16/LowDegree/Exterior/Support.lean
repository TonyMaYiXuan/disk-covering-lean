module

public import DiskCovering.N28.Lower.B16.LowDegree.Exterior.Filling

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.Exterior
open Root (upperRadius)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Minimality.TwoSideCapacity Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.UnitDiskVoronoi.VoronoiFaceOrientation OwnerCaps.RadialChain B15.CapSeparation
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem outside_clear (F : Finset (VoronoiFace d)) (small : F.card≤7)
    (ends : ∀ u v,(u,v)∈boundaryEdges F sides→u∈unitBoundaryCells d ∨ v∈unitBoundaryCells d)
    (i : Fin A.rim.size) : A.rim.outsideFace i∉F := by
  let Q:=originalBlock A.root
  have inner {u : Fin 28} (hu : u∈Q) : u∉unitBoundaryCells d:=mem_interiorSites.mp (originalBlock_subset A.root hu)
  have skip {u v : Fin 28} (hu : u∈Q) (hv : v∈Q) : (u,v)∉boundaryEdges F sides:=fun e=>(ends _ _ e).elim (inner hu) (inner hv)
  have pair : ∀ g : VoronoiFace d,g.val⊆Q → ∀ l : VoronoiFace d,l.val⊆Q →
      ∀ u v : Fin 28,u≠v → u∈g.val → v∈g.val → u∈l.val → v∈l.val → g∈F → l∈F:=by
    intro g hg l _ u v ne ug vg ul vl
    exact no_jump A.diagram.normalized F ne (skip (hg ug) (hg vg)) (skip (hg vg) (hg ug)) ug vg ul vl
  intro premise
  have rim (j) : A.rim.vertex j∈Q:=(Finset.mem_inter.mp (A.rim.vertex_mem j)).1
  obtain ⟨_,_,iu,iv,ne,_,_,_⟩:=directed_edge_owners A.diagram.normalized _ (A.rim.inside_edge i)
  obtain ⟨_,_,ov,ou,_,_,_,_⟩:=directed_edge_owners A.diagram.normalized _ (A.rim.outside_edge i)
  have inside : A.rim.insideFace i∈F:=no_jump A.diagram.normalized F ne
    (skip (rim i) (rim _)) (skip (rim _) (rim i)) ou ov iu iv premise
  have allin (g : VoronoiFace d) (hg : g.val⊆Q) : g∈F:=
    Geometry.CentralPatch.CentralPatchFacePropagation.all_faces A.diagram.normalized A.root A.rootDeep A.deep
      (by have := A.ten;omega) (·∈F) pair _ _ (A.rim.inside_subset i) hg inside
  have sub : Geometry.CentralPatch.CentralPatchEuler.faceSets d Q⊆F.image Subtype.val:=by
    intro t ht
    obtain ⟨ht,hQ⟩:=Finset.mem_filter.mp ht
    let g : VoronoiFace d:=⟨t,ht⟩
    exact Finset.mem_image.mpr ⟨g,allin g hQ,rfl⟩
  have fit:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at fit
  have E:=A.faces;have h:=A.root_off_rim;have lower:=A.ten
  change (Geometry.CentralPatch.CentralPatchEuler.faceSets d Q).card+A.rim.size+2=2*Q.card at E
  change A.rim.size<Q.card at h
  change 10≤Q.card at lower
  omega

/-- Original SSO faces at each shell vertex determine the directed positive
distance from its preceding support to its following support. -/
theorem at_site (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (i : Fin A.rim.size) :
    ∃ m : Nat,m≤3 ∧ A.supportOwner i=C.next^[m] (A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)):=by
  let j:=Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i
  let a:=A.supportOwner j
  let b:=A.supportOwner i
  let x:=A.rim.vertex i
  have inrim (k : Fin A.rim.size) : A.rim.vertex k∉unitBoundaryCells d:=
    mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem k)).1)

  have bx (k : Fin A.rim.size) : C.owner b≠A.rim.vertex k:=fun e=>inrim k (e ▸ C.owner_boundary b)
  have leg (k : Fin A.rim.size) (hit : x∈(A.rim.outsideFace k).val) : VoronoiAdjacent d (C.owner (A.supportOwner k)) x:=by
    let f:=A.rim.outsideFace k
    have ne : C.owner (A.supportOwner k) ≠ x := by
      intro eq
      change C.owner (A.supportOwner k) = A.rim.vertex i at eq
      exact inrim i (eq ▸ C.owner_boundary (A.supportOwner k))
    refine ⟨ne,f.witness,f.witness_mem hn.no_three_collinear _ ?_,f.witness_mem hn.no_three_collinear _ hit⟩
    rw [A.supportOwner_eq,A.rim.outside_vertices];simp
  have first:=leg j (by
    have next : finRotate A.rim.size j = i := Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous A.rim i
    rw [A.rim.outside_vertices,next]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have second:=leg i (by simp [x,A.rim.outside_vertices])
  by_cases equal : a=b
  · exact ⟨0,by decide,equal.symm⟩
  obtain ⟨m,lo,hi,orient⟩:=short_side hn h16 equal first second
  let t : Fin 4:=⟨m-1,by omega⟩
  have width : t.val+1=m:=by
    change m-1+1=m
    omega
  rcases orient with fwd|rev
  · obtain ⟨_,_,_,stop,_⟩:=filled hn h16 a t x (inrim i) first (by rwa [width,fwd])
    have ne : m ≠ 4 := fun h => stop (width.trans h)
    exact ⟨m,by omega,fwd.symm⟩
  obtain ⟨F,bd,_,_,small⟩:=filled hn h16 b t x (inrim i) second (by rwa [width,rev])
  have ends (u v : Fin 28) (h : (u,v)∈boundaryEdges F sides) : u∈unitBoundaryCells d ∨ v∈unitBoundaryCells d:=by
    rw [bd] at h
    rcases Finset.mem_union.mp h with H|H
    · obtain ⟨s,_,eq⟩:=Finset.mem_image.mp H
      have e : C.owner (visit b s) = u := congrArg Prod.fst eq
      exact Or.inl (e ▸ C.owner_boundary (visit b s))
    · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at H
      exact H.elim (fun eq=>Or.inl (eq.1.symm ▸ C.owner_boundary _)) (fun eq=>Or.inr (eq.2.symm ▸ C.owner_boundary _))
  have cap_edge : (x,C.owner b)∈boundaryEdges F sides:=by rw [bd];unfold boundary;simp
  obtain ⟨f,hf,edge⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp cap_edge).1
  have third : C.owner b∈(positiveTriangle (A.rim.outsideFace i)).vertices:=by
    rw [positiveTriangle_vertices,A.rim.outside_vertices];simp [b,A.supportOwner_eq]
  have side:= (Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid hn _) (A.rim.outside_edge i)
    third (bx _) (bx i)).1
  exact (outside_clear A F small ends i (directed_edge_unique hn f (A.rim.outsideFace i) _ edge side ▸ hf)).elim

end
end DiskCovering.N28.Lower.B16.LowDegree.Exterior
