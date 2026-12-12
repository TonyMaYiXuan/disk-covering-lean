module

public import DiskCovering.N26.Lower.Minimality.NineLeaf
meta import DiskCovering.N26.Lower.Minimality.NineLeaf

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.NineFans
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality.LocalStars DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N26.Lower.Minimality.OwnerCuts
open DiskCovering.N26.Lower.Minimality.EightOrder
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=15) (full : originalBlock A.root=interiorSites D.center)

def ownerAt (i : Fin A.rim.size) (j : Fin (A.advance i+1)) : Fin 15 := finCongr hb (A.ownerAt full i j)
def width (i : Fin A.rim.size) (j : Fin (A.advance i)) : ℕ :=
  distance (ownerAt D A hb full i j.castSucc) (ownerAt D A hb full i j.succ)

private theorem site_eq (i : Fin A.rim.size) (j : Fin (A.advance i+1)) :
    owner D hb (ownerAt D A hb full i j)=(A.star i).vertex (A.slot i j) := A.ownerAt_eq full i j

theorem row (i : Fin A.rim.size) (j : Fin (A.advance i)) :
    let a:=owner D hb (ownerAt D A hb full i j.castSucc)
    let b:=owner D hb (ownerAt D A hb full i j.succ)
    let z:=A.rim.vertex i
    (A.middleFace i j).val={z,a,b} ∧ (a,b)∈directedEdges (positiveTriangle (A.middleFace i j)) := by
  dsimp only
  rw [site_eq,site_eq]
  let P := A.star i
  let f := A.middleFace i j
  let k : Fin (P.length-1) := ⟨j.val+1,by
    change j.val+1<(A.star i).length-1
    have length : 3≤(A.star i).length := A.star_three i
    have index : j.val<(A.star i).length-3 := j.isLt
    omega⟩
  let l := A.slot i j.castSucc
  let r := A.slot i j.succ
  have shape : f.val={A.rim.vertex i,P.vertex l,P.vertex r} := P.face_vertices k
  refine ⟨shape,?_⟩
  have valid := positiveTriangle_valid D.normalizedCover f
  apply (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges valid (P.face_direction k) ?_ (P.vertex_ne r) ?_).1
  · rw [positiveTriangle_vertices,shape]; simp
  · apply P.vertex.injective.ne
    intro e
    have eq := congrArg Fin.val e
    change j.val+1+1=j.val+1 at eq
    omega

theorem near (i : Fin A.rim.size) (j : Fin (A.advance i+1)) :
    VoronoiAdjacent D.center (A.rim.vertex i) (owner D hb (ownerAt D A hb full i j)) := by
  let P := A.star i
  let q := A.slot i j
  have bound : q.val<P.length-1 := by
    have := j.isLt
    have := A.star_three i
    change j.val+1<(A.star i).length-1
    unfold Classification.ActualCentral.Frame.advance at *
    omega
  let k : Fin (P.length-1) := ⟨q.val,bound⟩
  rw [site_eq]
  exact ⟨(P.vertex_ne q).symm,(P.face k).witness,
    (P.face k).witness_mem D.normalizedCover.no_three_collinear _ (by rw [P.face_vertices]; simp),
    (P.face k).witness_mem D.normalizedCover.no_three_collinear _ (by
      rw [P.face_vertices]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩

theorem owner_site (i : Fin A.rim.size) (j : Fin (A.advance i+1)) :
    owner D hb (ownerAt D A hb full i j)=D.boundary.owner (A.ownerAt full i j) := by
  change D.boundary.owner ((finCongr hb).symm ((finCongr hb) (A.ownerAt full i j)))=_
  rw [Equiv.symm_apply_apply]

include hb in
theorem physical_face (i : Fin A.rim.size) (j : Fin (A.advance i)) :
    TrueFace D (D.boundary.owner (A.ownerAt full i j.castSucc))
      (D.boundary.owner (A.ownerAt full i j.succ)) (A.rim.vertex i) := by
  have h := row D A hb full i j
  dsimp only at h
  rw [owner_site D A hb full,owner_site D A hb full] at h
  refine ⟨_,h.1.trans ?_,h.2⟩
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

private theorem offsets : ∀ a b : Fin 15, b=finRotate 15 a ∨ b=finRotate 15 (finRotate 15 a) →
    distance a b=1 ∨ distance a b=2 := by native_decide

theorem micro (hR : R≤workingUpper) (i : Fin A.rim.size) (j : Fin (A.advance i)) :
    width D A hb full i j=1 ∨ width D A hb full i j=2 := by
  let a := A.ownerAt full i j.castSucc
  let b := A.ownerAt full i j.succ
  have turn : b=D.boundary.next a ∨ b=D.boundary.next (D.boundary.next a) :=
    DiskCovering.N26.Lower.Minimality.NineLeaf.micro_forward D hb hR (site_interior D A i) (physical_face D A hb full i j)
  simp only [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] at turn
  change distance (finCongr hb a) (finCongr hb b)=1 ∨ distance (finCongr hb a) (finCongr hb b)=2
  apply offsets
  rcases turn with e|e
  · exact Or.inl ((congrArg (finCongr hb) e).trans (DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate hb a))
  · right
    rw [e,DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate hb,DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate hb]

private theorem add_small : ∀ a b c : Fin 15,
    distance a b≤4 → (distance b c=1 ∨ distance b c=2) →
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a c≤4 →
    distance a c=distance a b+distance b c ∧ distance a c≤4 := by native_decide

private theorem cast_span {k l : ℕ} (h : k=l) (a b : Fin k) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan (finCongr h a) (finCongr h b)=DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a b := by subst l; rfl

/-- True physical OOI advances add to the original adjacent-support
macro width. The sum stays in [0,4], even for the original ear. -/
theorem total (hR : R≤workingUpper) (i : Fin A.rim.size) :
    (∑ j,width D A hb full i j)=DiskCovering.N26.Lower.Minimality.EightSteps.step D A hb i ∧ DiskCovering.N26.Lower.Minimality.EightSteps.step D A hb i≤4 := by
  let a := ownerAt D A hb full i
  let w := fun n : ℕ => if hn : n<A.advance i then width D A hb full i ⟨n,hn⟩ else 0
  have grow (k : ℕ) (hk : k≤A.advance i) :
      distance (a 0) (a ⟨k,by omega⟩)=(∑ j∈Finset.range k,w j) ∧ distance (a 0) (a ⟨k,by omega⟩)≤4 := by
    induction k with
    | zero =>
      have hz : distance (a 0) (a 0)=0 := by
        unfold distance
        rw [show (a 0).val+15-(a 0).val=15 by omega]
      change distance (a 0) (a 0)=_ ∧ distance (a 0) (a 0)≤4
      simp [hz]
    | succ k ih =>
      let j : Fin (A.advance i) := ⟨k,by omega⟩
      have h0 := ih (by omega)
      have geo := span_two_fifteen D hR hb (near D A hb full i 0).symm (near D A hb full i j.succ)
      have span : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan (a 0) (a j.succ)≤4 := by
        rw [show a 0=finCongr hb (A.ownerAt full i 0) from rfl,show a j.succ=finCongr hb (A.ownerAt full i j.succ) from rfl,cast_span]
        exact geo
      have h := add_small (a 0) (a j.castSucc) (a j.succ) h0.2 (micro D A hb full hR i j) span
      refine ⟨?_,h.2⟩
      rw [Finset.sum_range_succ,←h0.1]
      have wk : w k=width D A hb full i j := dite_eq_left j.isLt
      rw [wk]
      exact h.1
  have endpt := grow (A.advance i) le_rfl
  have first : a 0=mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i) := congrArg (finCongr hb) (A.ownerAt_first full i)
  have last : a ⟨A.advance i,by omega⟩=mark D hb A i := congrArg (finCongr hb) (A.ownerAt_last full i)
  have sum := Fin.sum_univ_eq_sum_range w (A.advance i)
  have eq : (∑ j,width D A hb full i j)=(∑ k∈Finset.range (A.advance i),w k) := by
    simpa only [w,dite_eq_left (Fin.isLt _)] using sum
  rw [first,last,←eq] at endpt
  exact ⟨endpt.1.symm,endpt.2⟩

/-- A width-two actual OOI side is backed by the original three-owner
ear. The original two boundary edges fix its positive orientation. -/
theorem ear (_hR : R≤workingUpper) (i : Fin A.rim.size) (j : Fin (A.advance i))
    (two : width D A hb full i j=2) :
    let a := A.ownerAt full i j.castSucc
    let b := D.boundary.next a
    let c := D.boundary.next b
    ∃ f : D.Face,f.val={D.boundary.owner a,D.boundary.owner b,D.boundary.owner c} ∧
      (D.boundary.owner a,D.boundary.owner b)∈directedEdges (positiveTriangle f) := by
  dsimp only
  let a := A.ownerAt full i j.castSucc
  let b := A.ownerAt full i j.succ
  have tr : TrueFace D (D.boundary.owner a) (D.boundary.owner b) (A.rim.vertex i) :=
    physical_face D A hb full i j
  have exact2 {k : ℕ} (hk : k=15) (u v : Fin k) (d : distance (finCongr hk u) (finCongr hk v)=2) :
      v=finRotate k (finRotate k u) := by subst k; revert u v; native_decide
  have slide := exact2 hb a b two
  rw [←(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary),←(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] at slide
  have edge := (tr.adjacent D).symm
  rw [slide] at edge
  obtain ⟨f,_,_,shape,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar.exists_faces D.boundary D.normalizedCover D.rho_half
    D.normalizedCover D.prepared.private_points (by change 4≤D.B; omega) a edge
  exact ⟨f,shape,DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary D.normalizedCover D.rho_half a f
    (by rw [shape]; simp) (by rw [shape]; simp)⟩

end
end DiskCovering.N26.Lower.Minimality.NineFans
