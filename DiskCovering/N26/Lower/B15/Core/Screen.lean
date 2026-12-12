module

public import DiskCovering.N26.Lower.B15.Core.OwnerWindow
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Core.Residual.B15Core
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Minimality Minimality.PhysicalFans DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Macro.Residual.B15Macro
open DiskCovering.N26.Lower.Residual.FanTopology (Faces)
open scoped Classical

def touches (k : Nat) (front : Faces) (a : Pin) (v : Label) : Bool :=
  decide (v.val<k) && front.any fun t => decide (a.val∈Minimality.FoldChart.ids t ∧ 15+v.val∈Minimality.FoldChart.ids t)

def nearby (k : Nat) (front : Faces) (f : Face) : Finset Pin :=
  Finset.univ.filter fun a => (triple f).checkAny (touches k front a)

def fitsWindow (points : Finset Pin) : Bool := (List.finRange 15).any fun start =>
  points.checkAll fun a => decide ((Macro.Residual.B15Macro.Angles.relative start a).val<6)

def admissible (k : Nat) (front : Faces) (code : Nat) : Bool :=
  (List.finRange 165).all fun f => !code.testBit f.val || fitsWindow (nearby k front f)

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary) (hb : D.B=15)
  (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper)

include cap in
theorem touch_actual {a : Pin} {v : Label} (h : touches A.rim.size (rows D A hb full) a v=true) :
    VoronoiAdjacent D.center (D.boundary.owner (OwnerWindow.arcMap D hb a)) (label D A hb v) := by
  obtain ⟨small,rest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨t,ht,used⟩ := List.any_eq_true.mp rest
  obtain ⟨ao,vo⟩ := of_decide_eq_true used
  let p := place D A hb
  obtain ⟨face,members,dir⟩ := row_sound D A hb full cap ht
  have same : (Minimality.FoldChart.ids t).image p=face.val := by rw [members]; simp [Minimality.FoldChart.ids,p]
  have owner : p a.val=D.boundary.owner (OwnerWindow.arcMap D hb a) := place_owner D A hb a
  have size : v.val<A.rim.size := of_decide_eq_true small
  have shell : p (15+v.val)=label D A hb v := (Minimality.CoreCode.site_shallow D A hb (by omega)).symm
  have distinct : p a.val≠p (15+v.val) := fun eq => by
    have bad := place_injective D A hb (j:=a.val) (k:=15+v.val) (by have := a.isLt; omega) (by omega) eq
    have n := a.isLt
    omega
  rw [←owner,←shell]
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover face distinct
    (same ▸ Finset.mem_image_of_mem p ao) (same ▸ Finset.mem_image_of_mem p vo)

set_option maxRecDepth 4096 in
include cap in
theorem actual_screen : admissible A.rim.size (rows D A hb full) (faceCode (original D A hb))=true := by
  apply List.all_eq_true.mpr
  intro f _
  apply Bool.or_eq_true_iff.mpr
  by_cases present : (faceCode (original D A hb)).testBit f.val=true
  · right
    have raw := (code_contains _ _).mp present
    have hz := (Finset.mem_filter.mp raw).2
    let face : D.Face := ⟨(triple f).image (label D A hb),(Finset.mem_filter.mp hz).1⟩
    obtain ⟨a,window⟩ := OwnerWindow.physical D hb face cap
    apply List.any_eq_true.mpr
    refine ⟨a,List.mem_finRange a,(Finset.checkAll_eq_true _ _).mpr ?_⟩
    intro p hp
    obtain ⟨v,vt,ev⟩ := (Finset.checkAny_eq_true _ _).mp (Finset.mem_filter.mp hp).2
    have hm : label D A hb v∈face.val := Finset.mem_image_of_mem _ vt
    have hit : p∈OwnerWindow.seen D hb face := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,label D A hb v,hm,touch_actual D A hb full cap ev⟩
    exact decide_eq_true (window p hit)
  · left; simp [present]

end
end DiskCovering.N26.Lower.B15.Core.Residual.B15Core
