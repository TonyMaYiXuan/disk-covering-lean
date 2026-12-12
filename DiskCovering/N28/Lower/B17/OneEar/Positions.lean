module

public import DiskCovering.N28.Lower.B17.OneEar.Faces

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Positions
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Classification.ActualCentral B16.Classification.ActualCentral
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.B17.FanSpan (rotate rotate_next)
open DiskCovering.N28.Lower.B17.FourCut (row_edge)
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Minimality.TwoSideCapacity
open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)
def coord (h17 : C.count=17) (a : Fin C.count) : Fin 17 := (rotate h17 T.start).symm a
theorem next_coord (h17 : C.count=17) (a : Fin C.count) : coord T h17 (C.next a)=coord T h17 a+1 :=by
  apply (rotate h17 T.start).injective
  simp only [coord,Equiv.apply_symm_apply,←rotate_next]

theorem ordinary_face (h17 : C.count=17) (hn : NormalizedCover d upperRadius) (s : Classification.OuterEar.Steps A) (ne : s≠T.cut) :
    let a:=A.ownerAt Q s.1 s.2.castSucc
    let j:=coord T h17 a
    j≠0 ∧ j≠1 ∧ DiskCovering.N28.Lower.B17.OneEar.face T h17 hn j=A.middleFace s.1 s.2 :=by
  let a:=A.ownerAt Q s.1 s.2.castSucc
  let f:=A.middleFace s.1 s.2
  let j:=coord T h17 a
  have side : (C.owner a,C.owner (C.next a))∈sides f:=by
    have k:=Classification.OuterEar.middle_directed A Q s
    simpa only [T.ordinary s ne] using k
  have distinct (u : Fin C.count) (e : a=u) (l : C.owner u∈E.val.val) (r : C.owner (C.next u)∈E.val.val) : False:=by
    have ear:=boundary_face_directed C hn (by norm_num [upperRadius,upperRadiusQ]) u E.val l r
    rw [←e] at ear
    have same:=directed_edge_unique hn _ _ _ side ear
    apply Classification.OuterEar.not_all A Q s
    change f.val ⊆ unitBoundaryCells d
    rw [same]
    exact E.property
  have undo : rotate h17 T.start j=a :=Equiv.apply_symm_apply _ _
  have o : j≠0:=by
    intro hh
    have e:=undo.symm.trans ((congrArg (rotate h17 T.start) hh).trans (rotate_zero h17 T.start))
    exact distinct _ e (by rw [T.ear];simp) (by rw [T.ear];simp)
  have t : j≠1:=by
    intro hh
    have at1 : rotate h17 T.start 1=C.next T.start :=
      (rotate_next h17 T.start 0).symm.trans (congrArg C.next (rotate_zero h17 T.start))
    have e:=undo.symm.trans ((congrArg (rotate h17 T.start) hh).trans at1)
    exact distinct _ e (by rw [T.ear];simp) (by rw [T.ear];simp)
  refine ⟨o,t,?_⟩
  change DiskCovering.N28.Lower.B17.OneEar.face T h17 hn j=f
  simp only [DiskCovering.N28.Lower.B17.OneEar.face,o,t,ite_false,undo]
  exact directed_edge_unique hn _ _ _ (row_edge hn a) side

theorem ear_pair (h17 : C.count=17) (hn : NormalizedCover d upperRadius) :
    coord T h17 T.start=0 ∧ DiskCovering.N28.Lower.B17.OneEar.face T h17 hn 0=E.val ∧ DiskCovering.N28.Lower.B17.OneEar.face T h17 hn 1=DiskCovering.N28.Lower.B17.OneEar.seam T :=by
  refine ⟨(rotate h17 T.start).injective ?_,rfl,by simp [DiskCovering.N28.Lower.B17.OneEar.face]⟩
  simp only [coord,Equiv.apply_symm_apply,rotate_zero]

theorem retained (h17 : C.count=17) (hn : NormalizedCover d upperRadius) (s : Classification.OuterEar.Steps A) :
    coord T h17 (A.ownerAt Q s.1 s.2.castSucc)≠1 ∧ coord T h17 (A.ownerAt Q s.1 s.2.succ)≠1 :=by
  by_cases cut:s=T.cut
  · subst s
    have a0:=(ear_pair T h17 hn).1
    rw [T.first,T.last,next_coord,next_coord,a0]
    decide
  obtain ⟨left,right,_⟩:=ordinary_face T h17 hn s cut
  rw [T.ordinary s cut,next_coord]
  exact ⟨right,(by decide : ∀ t:Fin 17,t≠0 → t+1≠1) _ left⟩

end
end DiskCovering.N28.Lower.B17.OneEar.Positions
