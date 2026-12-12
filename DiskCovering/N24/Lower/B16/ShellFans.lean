module

public import DiskCovering.N24.Lower.B16.ActualAnnulus
public import DiskCovering.N24.Lower.B14.SupportWords

@[expose] public section

namespace DiskCovering.N24.Lower.B16.ShellFans
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open DiskCovering.N24.Lower.B14 B14.OwnerFan
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (A : ActualAnnulus D)

def geom (hb : D.B=16) : CentralGeometry D where
  root:=A.root
  originCell:=A.at_origin
  rootDeep:=by
    have z : A.root.val∈deepSites D.center := by rw [A.unique_deep]; simp
    exact (Finset.mem_sdiff.mp z).2
  allDeep:=by rw [A.all_interior]; exact Finset.sdiff_subset
  rim:=A.rim
  seven:=A.size.ge
  upper:=by rw [A.size]; decide
  patchRange:=by
    rw [A.all_interior]
    have n:=(Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    change D.B+(interiorSites D.center).card=D.m at n
    have m:=A.all_centers
    omega
  allOutsideShell:=by
    intro v inside outside
    exact False.elim (outside (A.all_interior.symm ▸ inside))

theorem no_appendage (hb : D.B=16) : (outerNonowners (geom D A hb)).card=0 := by
  change ((interiorSites D.center) \ (originalBlock A.root)).card=0
  simp [A.all_interior]

theorem long (hb : D.B=16) (i : Fin A.rim.size) : 4≤(star D (geom D A hb) i).length := by
  let C:=geom D A hb
  let P:=star D C i
  obtain ⟨three,left,right⟩:=end_supports D C i
  have distinct : previous A.rim i≠i := by
    intro e
    have h:=A.rim.consecutive_ne D.normalizedCover (previous A.rim i)
    rw [next_previous,e] at h
    exact h rfl
  have guards : A.rim.support (previous A.rim i)≠A.rim.support i := by
    intro he
    apply distinct
    apply A.distinct_guards
    change (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) _=(Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) _
    congr 1
    exact Subtype.ext he
  by_contra! h
  change 3 ≤ P.length at three
  change P.length < 4 at h
  have n : P.length=3 := by omega
  apply guards
  change C.rim.support (previous C.rim i)=C.rim.support i
  rw [←left,←right]
  exact congrArg P.vertex (Fin.ext (by change 1=P.length-2; omega))

def steps (hb : D.B=16) (i : Fin A.rim.size) := (star D (geom D A hb) i).length-3

theorem steps_pos (hb : D.B=16) (i : Fin A.rim.size) : 0<steps D A hb i := by
  have h:=long D A hb i
  dsimp [steps]
  omega

def middleFace (hb : D.B=16) (i : Fin A.rim.size) (k : Fin (steps D A hb i)) : D.Face :=
  let P:=star D (geom D A hb) i
  P.face ⟨k.val+1,by have h : k.val<P.length-3:=k.isLt; omega⟩

/-- Every middle edge of the actual directed fan has two genuine owner endpoints.
Both are read at the same Voronoi witness of its original SOO face. -/
theorem soo (hb : D.B=16) (i : Fin A.rim.size) (k : Fin (steps D A hb i)) :
    ∃ u v : Fin D.B,u≠v ∧
      (middleFace D A hb i k).val={A.rim.vertex i,D.boundary.owner u,D.boundary.owner v} := by
  let C:=geom D A hb
  let P:=star D C i
  have l:=long D A hb i
  have hk : k.val<P.length-3 := k.isLt
  let j : Fin P.length := ⟨k.val+1,by omega⟩
  let z : Fin P.length := ⟨k.val+2,by omega⟩
  let edge : Fin (P.length-1) := ⟨k.val+1,by omega⟩
  obtain ⟨u,hu,_⟩:=middle_owner D C i (no_appendage D A hb) j (by dsimp [j]; omega) (by change j.val + 1 < P.length; dsimp [j]; omega)
  obtain ⟨v,hv,_⟩:=middle_owner D C i (no_appendage D A hb) z (by dsimp [z]; omega) (by change z.val + 1 < P.length; dsimp [z]; omega)
  have ne : u≠v := by
    intro eq
    have e:=P.vertex.injective (hu.symm.trans ((congrArg D.boundary.owner eq).trans hv))
    have ev:=congrArg Fin.val e
    change k.val+1=k.val+2 at ev
    omega
  refine ⟨u,v,ne,?_⟩
  rw [hu,hv]
  exact P.face_vertices edge

/-- All mixed external true triangles lie in one of the seven original fans. -/
theorem original_faces (hb : D.B=16) (f : D.Face) :
    f.val⊆originalBlock A.root ∨
    (∃ i,∃ k : Fin ((star D (geom D A hb) i).length-1),(star D (geom D A hb) i).face k=f) ∨
    ∀ v∈f.val,v∈unitBoundaryCells D.center := by
  classical
  by_cases inside : f.val⊆originalBlock A.root
  · exact Or.inl inside
  right
  by_cases outer : ∀ v∈f.val,v∈unitBoundaryCells D.center
  · exact Or.inr outer
  left
  push Not at outer
  obtain ⟨v,mem,internal⟩:=outer
  have vQ : v∈originalBlock A.root := A.all_interior.symm ▸ mem_interiorSites.mpr internal
  have shell : v∈shellSites D.center := by
    by_contra hn
    exact inside (DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover A.root vQ hn f mem)
  have img : v∈Finset.univ.image A.rim.vertex := A.rim.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨vQ,shell⟩
  obtain ⟨i,_,ei⟩:=Finset.mem_image.mp img
  exact ⟨i,(star D (geom D A hb) i).face_complete f inside (ei.symm ▸ mem)⟩

end
end DiskCovering.N24.Lower.B16.ShellFans
