module

public import DiskCovering.N23.Lower.Classification.B15ShortEars
public import DiskCovering.N23.Lower.Classification.OuterEarTip
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
public import DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex
meta import DiskCovering.Geometry.Radial.BoundaryPathSpan
meta import DiskCovering.N23.Lower.Classification.B15ShortEars
meta import DiskCovering.N23.Lower.Classification.OuterEarTip
meta import DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex

@[expose] public section

/-! A three-step original OO chord has an actual outer face. A closed
four-edge chain has its genuine F₂ filling. Its coefficients propagate
through the connected original central block. If both incident faces had
an inner third vertex, their coefficients would agree, contradicting the
coefficient one on the chord. This is a cut argument in the original
diagram; no covering disk is removed.
-/
namespace DiskCovering.N23.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators Classical
noncomputable section

namespace B15CapFaces

private theorem chord_ne_step_check : ∀ b : Fin 16, b.val=15 →
    ∀ a j : Fin b.val,
      ({a,DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3} : Finset (Fin b.val))≠{j,finRotate b.val j} := by
  native_decide

private theorem third_check : ∀ b : Fin 16, b.val=15 →
    ∀ a t : Fin b.val, t≠a → t≠DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3 →
      DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a t≤3 →
      DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3) t≤3 →
      t=DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 1 ∨ t=DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 2 := by native_decide

private theorem nontrivial_check : ∀ b : Fin 16, b.val=15 →
    ∀ a : Fin b.val, a≠DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3 := by native_decide

end B15CapFaces

namespace StrictVoronoiCover
variable (D : StrictVoronoiCover)

theorem owner_next_adjacent (i : Fin D.B) :
    VoronoiAdjacent D.center (D.boundary.owner i)
      (D.boundary.owner (finRotate D.B i)) := by
  obtain ⟨_,_,ha,hb,hab,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
    D.normalizedCover (D.boundaryFace i) (D.boundaryFace_direction i)
  rw [D.boundary.next_eq_finRotate] at hb hab
  exact ⟨hab,(D.boundaryFace i).witness,
    (D.boundaryFace i).witness_mem D.normalizedCover.no_three_collinear _ ha,
    (D.boundaryFace i).witness_mem D.normalizedCover.no_three_collinear _ hb⟩

def ownerStepEdge (i : Fin D.B) : Edge D.center := edgeOfAdjacent (D.owner_next_adjacent i)

def ownerArcChain (a : Fin D.B) : ℕ→Edge D.center→ZMod 2
  | 0=>0
  | k+1=>ownerArcChain a k+atom (D.ownerStepEdge (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a k))

theorem ownerArcChain_boundary (a : Fin D.B) (k : ℕ) :
    (incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (D.ownerArcChain a k)=
      endpoint (D.boundary.owner a)+endpoint (D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a k)) := by
  induction k with
  | zero=>funext v;simp [ownerArcChain,DiskCovering.N23.Lower.Classification.B15ShortEars.advance]
  | succ k ih=>
    rw [ownerArcChain,map_add,ih,ownerStepEdge,incidence_atom]
    have he : DiskCovering.N23.Lower.Classification.B15ShortEars.advance a (k+1)=finRotate D.B (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a k) :=
      by simp only [DiskCovering.N23.Lower.Classification.B15ShortEars.advance,Function.iterate_succ_apply']
    rw [he]
    funext v
    change (endpoint (D.boundary.owner a) v+
      endpoint (D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a k)) v)+
      (endpoint (D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a k)) v+
      endpoint (D.boundary.owner (finRotate D.B (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a k))) v)=_
    calc
      _=(endpoint (D.boundary.owner a) v+
          endpoint (D.boundary.owner (finRotate D.B (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a k))) v)+
          (endpoint (D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a k)) v+
            endpoint (D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a k)) v) := by ring
      _=_ := by simp

theorem ownerArcChain_support (a : Fin D.B) (k : ℕ) (e : Edge D.center)
    (he : ¬e.val⊆D.boundaryOwners) : D.ownerArcChain a k e=0 := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have hne : e≠D.ownerStepEdge (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a k) := by
      intro hh
      apply he
      rw [hh]
      simp only [ownerStepEdge,edgeOfAdjacent,Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩
    simp only [ownerArcChain,Pi.add_apply,ih,atom,ite_eq_right hne,add_zero]

def ownerChordCycle {a b : Fin D.B}
    (hab : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b))
    (k : ℕ) : Edge D.center→ZMod 2 := atom (edgeOfAdjacent hab)+D.ownerArcChain a k

theorem ownerChordCycle_closed {a b : Fin D.B}
    (hab : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b))
    (k : ℕ) (hk : DiskCovering.N23.Lower.Classification.B15ShortEars.advance a k=b) :
    (incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (D.ownerChordCycle hab k)=0 := by
  rw [ownerChordCycle,map_add,incidence_atom,D.ownerArcChain_boundary,hk]
  funext v
  change (endpoint (D.boundary.owner a) v+endpoint (D.boundary.owner b) v)+
    (endpoint (D.boundary.owner a) v+endpoint (D.boundary.owner b) v)=0
  exact zmodTwo_add_self _

theorem ownerChordCycle_support {a b : Fin D.B}
    (hab : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b))
    (k : ℕ) (e : Edge D.center) (he : ¬e.val⊆D.boundaryOwners) :
    D.ownerChordCycle hab k e=0 := by
  have hne : e≠edgeOfAdjacent hab := by
    intro hh
    apply he
    rw [hh]
    simp only [edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩
  simp only [ownerChordCycle,Pi.add_apply,atom,ite_eq_right hne,zero_add,
    D.ownerArcChain_support a k e he]

theorem owner_three_chord_ne_step (hB : D.B=15) (a j : Fin D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a)
      (D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3))) :
    edgeOfAdjacent hadj≠D.ownerStepEdge j := by
  intro hh
  have he := congrArg Subtype.val hh
  have hmap :
      ({a,DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3} : Finset (Fin D.B)).image D.boundary.owner=
        ({j,finRotate D.B j} : Finset (Fin D.B)).image D.boundary.owner := by
    simpa only [Finset.image_insert,Finset.image_singleton,edgeOfAdjacent,ownerStepEdge] using he
  have hinj : Function.Injective (Finset.image D.boundary.owner) :=
    Finset.image_injective D.owner_injective
  exact DiskCovering.N23.Lower.Classification.B15CapFaces.chord_ne_step_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a j (hinj hmap)

theorem owner_three_cycle_chord (hB : D.B=15) (a : Fin D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a)
      (D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3))) :
    D.ownerChordCycle hadj 3 (edgeOfAdjacent hadj)=1 := by
  have hz (k : ℕ) : D.ownerArcChain a k (edgeOfAdjacent hadj)=0 := by
    induction k with
    | zero=>rfl
    | succ k ih=>
      simp only [ownerArcChain,Pi.add_apply,ih,atom,
        ite_eq_right (D.owner_three_chord_ne_step hB a _ hadj),add_zero]
  simp only [ownerChordCycle,Pi.add_apply,atom,ite_true,hz,add_zero]

theorem actual_nonboundary_touch_count (e : Edge D.center)
    (he : ∀ j, e≠D.ownerStepEdge j) :
    (Finset.univ.filter (fun f : D.Face=>touch f e)).card=2 := by
  have hne : e.val∉DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs D.center Finset.univ := by
    intro hb
    rw [DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs,
      DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_rim_eq_outer D.boundary D.normalizedCover D.rho_half]
      at hb
    obtain ⟨⟨u,v⟩,huv,hpair⟩ := Finset.mem_image.mp hb
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp huv
    cases hj
    apply he j
    apply Subtype.ext
    simpa only [ownerStepEdge,edgeOfAdjacent,D.boundary.next_eq_finRotate] using hpair.symm
  have hed : e.val∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center Finset.univ := by
    exact Finset.mem_filter.mpr ⟨e.property,Finset.subset_univ _⟩
  have h := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_edge_incidence D.normalizedCover D.rho_half e.val hed
  rw [ite_eq_right hne] at h
  have himage : (Finset.univ.filter (fun f : D.Face=>touch f e)).image Subtype.val=
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Finset.univ).filter (fun f=>e.val⊆f) := by
    ext s
    constructor
    · rintro hs
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨f.property,Finset.subset_univ _⟩,(Finset.mem_filter.mp hf).2⟩
    · intro hs
      obtain ⟨hs,hes⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_image.mpr ⟨⟨s,(Finset.mem_filter.mp hs).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hes⟩,rfl⟩
  rw [←himage,Finset.card_image_of_injective _ Subtype.val_injective] at h
  exact h

theorem central_face_zero_propagates (cycle : Edge D.center→ZMod 2)
    (hsupport : ∀ e, ¬e.val⊆D.boundaryOwners→cycle e=0)
    (coeff : D.Face→ZMod 2) (hfill : (∑ f,coeff f•faceBoundary f)=cycle)
    {a b : Fin D.m} (ha : a∈D.centralBlock) (hb : b∈D.centralBlock)
    (f g : D.Face) (haf : a∈f.val) (hbg : b∈g.val) (hf0 : coeff f=0) :
    coeff g=0 := by
  have hz (v : Fin D.m) (hv : v∈D.centralBlock) (e : Edge D.center) (hve : v∈e.val) :
      edgeCoefficient coeff e=0 := by
    rw [edgeCoefficient_of_filling coeff cycle hfill]
    apply hsupport e
    intro he
    exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (D.centralBlock_interior hv)) (he hve)
  have hsite (v : {v // v∈D.centralBlock}) (p : D.Face) (hvp : v.val∈p.val)
      (hp0 : coeff p=0) : ∀ q : D.Face, v.val∈q.val→coeff q=0 :=
    incident_faces_zero_of_one_zero D.normalizedCover coeff v.val
      (hz v.val v.property) p hvp hp0
  let x : {v // v∈D.centralBlock} := ⟨a,ha⟩
  obtain ⟨p⟩ := (DiskCovering.Geometry.CentralPatch.CentralBlockGraph.connected D.centralRoot).preconnected x ⟨b,hb⟩
  have hp := Combinatorics.RootBlock.walk_rtc _ p
  have hstart : ∀ q : D.Face,x.val∈q.val→coeff q=0 := hsite x f haf hf0
  have htransport : ∀ z : {v // v∈D.centralBlock},
      Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CentralBlockGraph.graph D.center (originalBlock D.centralRoot)).Adj x z→
      ∀ q : D.Face,z.val∈q.val→coeff q=0 := by
    intro z hz'
    induction hz' with
    | refl=>exact hstart
    | @tail v w _ hvw ih=>
      let e : Edge D.center := edgeOfAdjacent hvw
      obtain ⟨q,hqs,hqt⟩ := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face D.normalizedCover D.rho_half e
      have htouch : touch q e := (touch_iff q e).mpr ⟨hqs,hqt⟩
      have hvq : v.val∈q.val := htouch (by simp [e,edgeOfAdjacent])
      have hwq : w.val∈q.val := htouch (by simp [e,edgeOfAdjacent])
      exact hsite w q hwq (ih q hvq)
  exact htransport ⟨b,hb⟩ hp g hbg

theorem central_face_coefficients_equal (cycle : Edge D.center→ZMod 2)
    (hsupport : ∀ e, ¬e.val⊆D.boundaryOwners→cycle e=0)
    (coeff : D.Face→ZMod 2) (hfill : (∑ f,coeff f•faceBoundary f)=cycle)
    {a b : Fin D.m} (ha : a∈D.centralBlock) (hb : b∈D.centralBlock)
    (f g : D.Face) (haf : a∈f.val) (hbg : b∈g.val) : coeff f=coeff g := by
  have hzero : coeff f=0↔coeff g=0 :=
    ⟨D.central_face_zero_propagates cycle hsupport coeff hfill ha hb f g haf hbg,
      D.central_face_zero_propagates cycle hsupport coeff hfill hb ha g f hbg haf⟩
  have htwo : ∀ x y : ZMod 2, (x=0↔y=0)→x=y := by native_decide
  exact htwo _ _ hzero

/-- A true three-step chord has an outer incident face. The input contains
only its original adjacency and the actual number of boundary owners. -/
theorem b15_three_chord_outer_face (hB : D.B=15) (a : Fin D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a)
      (D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3))) :
    ∃ f : D.Face, f∈D.outerFaces ∧ D.boundary.owner a∈f.val ∧
      D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3)∈f.val := by
  let e : Edge D.center := edgeOfAdjacent hadj
  let cycle := D.ownerChordCycle hadj 3
  obtain ⟨coeff,hfill,_⟩ := existsUnique_actual_filling D.normalizedCover cycle
    (D.ownerChordCycle_closed hadj 3 rfl)
  have hc := D.actual_nonboundary_touch_count e
    (fun j=>D.owner_three_chord_ne_step hB a j hadj)
  obtain ⟨f,g,hfg,hT⟩ := Finset.card_eq_two.mp hc
  have hfm : touch f e := by
    have : f∈Finset.univ.filter (fun q : D.Face=>touch q e) := by rw [hT];simp
    exact (Finset.mem_filter.mp this).2
  have hgm : touch g e := by
    have : g∈Finset.univ.filter (fun q : D.Face=>touch q e) := by rw [hT];simp
    exact (Finset.mem_filter.mp this).2
  by_contra! hn
  have hnot (q : D.Face) (hq : touch q e) : q∉D.outerFaces := by
    intro hqout
    exact hn q hqout (hq (by simp [e,edgeOfAdjacent])) (hq (by simp [e,edgeOfAdjacent]))
  have inner (q : D.Face) (hq : touch q e) : ∃ v∈q.val,v∈D.centralBlock := by
    have hn' : ¬q.val⊆D.boundaryOwners := fun hh=>(hnot q hq) ((D.mem_outerFaces q).mpr hh)
    obtain ⟨v,hv,hvo⟩ := Finset.not_subset.mp hn'
    exact ⟨v,hv,(D.no_outside_iff (D.fifteen_owner_central_counts hB).2.2 v).mpr hvo⟩
  obtain ⟨v,hvf,hvQ⟩ := inner f hfm
  obtain ⟨w,hwg,hwQ⟩ := inner g hgm
  have heq := D.central_face_coefficients_equal cycle
    (D.ownerChordCycle_support hadj 3) coeff hfill hvQ hwQ f g hvf hwg
  have he := edgeCoefficient_of_filling coeff cycle hfill e
  rw [edgeCoefficient_eq_filter,hT] at he
  have hval : cycle e=1 := D.owner_three_cycle_chord hB a hadj
  rw [hval] at he
  have hsum : coeff f+coeff g=1 := by simpa [hfg] using he
  rw [heq,zmodTwo_add_self] at hsum
  norm_num at hsum

theorem b15_outer_chord_face_shape (hB : D.B=15) (a : Fin D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a)
      (D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3)))
    (f : D.Face) (hf : f∈D.outerFaces) (hfa : D.boundary.owner a∈f.val)
    (hfb : D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3)∈f.val) :
    f.val={D.boundary.owner a,
        D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 1),D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3)} ∨
      f.val={D.boundary.owner a,D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 2),
        D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3)} := by
  obtain ⟨v,hvf,hva,hvb⟩ := face_exists_third_label f (D.boundary.owner a)
    (D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3))
  obtain ⟨t,ht⟩ := (D.owner_iff v).mp ((D.mem_outerFaces f).mp hf hvf)
  have hat : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner t) :=
    ⟨by rw [ht];exact hva.symm,f.witness,
      f.witness_mem D.normalizedCover.no_three_collinear _ hfa,
      by rw [ht];exact f.witness_mem D.normalizedCover.no_three_collinear _ hvf⟩
  have hbt : VoronoiAdjacent D.center (D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3))
      (D.boundary.owner t) :=
    ⟨by rw [ht];exact hvb.symm,f.witness,
      f.witness_mem D.normalizedCover.no_three_collinear _ hfb,
      by rw [ht];exact f.witness_mem D.normalizedCover.no_three_collinear _ hvf⟩
  have ht' := DiskCovering.N23.Lower.Classification.B15CapFaces.third_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a t
    (fun he=>hva (ht.symm.trans (congrArg D.boundary.owner he)))
    (fun he=>hvb (ht.symm.trans (congrArg D.boundary.owner he)))
    (by simpa only [hB] using D.owner_one_edge_span hat)
    (by simpa only [hB] using D.owner_one_edge_span hbt)
  have hverts : f.val={D.boundary.owner a,D.boundary.owner t,
      D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3)} :=
    f.eq_three_members hat.1 hadj.1 hbt.1.symm hfa (ht.symm ▸ hvf) hfb
  exact ht'.elim (fun h=>Or.inl (by rw [hverts,h]))
    (fun h=>Or.inr (by rw [hverts,h]))

theorem b15_three_chord_face_shape (hB : D.B=15) (a : Fin D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a)
      (D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3))) :
    ∃ f : D.Face, f.val={D.boundary.owner a,
        D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 1),D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3)} ∨
      f.val={D.boundary.owner a,D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 2),
        D.boundary.owner (DiskCovering.N23.Lower.Classification.B15ShortEars.advance a 3)} := by
  obtain ⟨f,hf,hfa,hfb⟩ := D.b15_three_chord_outer_face hB a hadj
  exact ⟨f,D.b15_outer_chord_face_shape hB a hadj f hf hfa hfb⟩

end StrictVoronoiCover
end
end DiskCovering.N23.Lower.Classification
