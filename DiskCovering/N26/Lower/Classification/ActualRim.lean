module

public import DiskCovering.N26.Lower.Classification.ActualCentral
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath

@[expose] public section

namespace DiskCovering.N26.Lower.Classification.ActualCentral
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

/-- The positive path through every exterior face at this shell vertex. -/
def Frame.star (i : Fin A.rim.size) :=
  Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.inner A.diagram.normalized A.root A.rootDeep A.deep
    (by have := A.nine; omega) A.rim i

theorem Frame.middle_outside (i : Fin A.rim.size) (j : Fin (A.star i).length)
    (hj : 0 < j.val) (he : j.val+1 < (A.star i).length) :
    (A.star i).vertex j ∉ originalBlock A.root := by
  intro hinside
  let P := A.star i
  let k : Fin (P.length-1) := ⟨j.val,by change j.val < (A.star i).length-1; omega⟩
  have hset := P.face_vertices k
  have hv : A.rim.vertex i ∈ (P.face k).val := by rw [hset]; simp
  have hw : P.vertex j ∈ (P.face k).val := by rw [hset]; simp [k]
  have ha : Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.Adjacent d (originalBlock A.root) (A.rim.vertex i)
      (P.vertex j) := ⟨(P.vertex_ne j).symm,P.face k,P.face_allowed k,hv,hw⟩
  rcases Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.inner_exterior_neighbor A.diagram.normalized A.root
      A.rootDeep A.deep (by have := A.nine; omega) A.rim i hinside ha with hl | hr
  · have h := congrArg Fin.val (P.vertex.injective (hl.trans P.first_eq.symm))
    change j.val = 0 at h
    omega
  · have h := congrArg Fin.val (P.vertex.injective (hr.trans P.last_eq.symm))
    change j.val = (A.star i).length-1 at h
    omega

theorem Frame.middle_owner (hfull : originalBlock A.root = interiorSites d)
    (i : Fin A.rim.size) (j : Fin (A.star i).length)
    (hj : 0 < j.val) (he : j.val+1 < (A.star i).length) :
    ∃! t : Fin C.count, C.owner t = (A.star i).vertex j := by
  have ho : (A.star i).vertex j ∈ unitBoundaryCells d := by
    by_contra h
    apply A.middle_outside i j hj he
    exact (congrArg (fun Q : Finset (Fin n) => (A.star i).vertex j ∈ Q) hfull).mpr
      (mem_interiorSites.mpr h)
  obtain ⟨t,ht⟩ := (C.owner_range _).mp ho
  exact ⟨t,ht,fun s hs => C.owner_injective (hs.trans ht.symm)⟩

/-- The number of exterior faces whose two other vertices are interior entries
of the positive link path. In a saturated block these entries are actual owners. -/
def Frame.advance (i : Fin A.rim.size) : ℕ := (A.star i).length-3

theorem Frame.advance_faces (hfull : originalBlock A.root = interiorSites d)
    (i : Fin A.rim.size) (j : Fin (A.advance i)) :
    ∃ a b : Fin C.count, a ≠ b ∧
      ((A.star i).face ⟨j.val+1,by have := j.isLt; unfold Frame.advance at this; omega⟩).val =
        {A.rim.vertex i, C.owner a, C.owner b} := by
  have hj := j.isLt
  unfold Frame.advance at hj
  let p : Fin (A.star i).length := ⟨j.val+1,by omega⟩
  let q : Fin (A.star i).length := ⟨j.val+2,by omega⟩
  obtain ⟨a,ha,_⟩ := A.middle_owner hfull i p (by dsimp [p]; omega) (by dsimp [p]; omega)
  obtain ⟨b,hb,_⟩ := A.middle_owner hfull i q (by dsimp [q]; omega) (by dsimp [q]; omega)
  refine ⟨a,b,?_,?_⟩
  · intro hab
    have hv := (A.star i).vertex.injective (ha.symm.trans ((congrArg C.owner hab).trans hb))
    have := congrArg Fin.val hv
    dsimp [p,q] at this
    omega
  · rw [ha,hb]
    exact (A.star i).face_vertices _

end
end DiskCovering.N26.Lower.Classification.ActualCentral
