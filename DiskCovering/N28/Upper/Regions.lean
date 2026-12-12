module

public import DiskCovering.N28.Upper.Incidence
public import DiskCovering.Geometry.FiniteComplex.FiniteRadialFan
meta import DiskCovering.N28.Upper.Incidence
meta import DiskCovering.Geometry.FiniteComplex.FiniteRadialFan

@[expose] public section

namespace DiskCovering.N28.Upper
open Geometry.Basic (cross sqNorm vsub)
open Geometry.Rod (orient)
open Geometry.Rod.MeshCertificate Root Root.Expr

def bdIndex (i : Fin 16) : Fin 43 := ⟨i.val, by omega⟩
def anchorE (i : Fin 16) : EPoint := contactWitness (bdIndex i)
def originE : EPoint := (.lit 0, .lit 0)
def vertexE (v : ℕ) : EPoint :=
  if hv : v < 16 then anchorE ⟨v,hv⟩
  else if hc : v < 44 then centerExpr ⟨v-16,by omega⟩ else originE
noncomputable def vertex (x : Vector) (v : ℕ) := pointAt x (vertexE v)
noncomputable def anchor (x : Vector) (i : Fin 16) := pointAt x (anchorE i)
@[simp] theorem vertex_anchor (x : Vector) (i : Fin 16) : vertex x i.val = anchor x i := by
  simp [vertex,vertexE,i.isLt,anchor]
@[simp] theorem vertex_center (x : Vector) (i : Fin 28) : vertex x (16+i.val) = centerAt x i := by
  simp [vertex,vertexE,centerAt,show ¬16+i.val<16 by omega,show 16+i.val<44 by omega]
@[simp] theorem vertex_origin (x : Vector) : vertex x 44 = (0,0) := by
  simp [vertex,vertexE,pointAt,originE,eval]

def coreCenter (i : Fin 38) : Fin 3 → Fin 28 :=
  ![(coreFace i).1,(coreFace i).2.1,(coreFace i).2.2]
def inactiveW (i : Fin 38) : EPoint :=
  Root.circumcenter (centerExpr (coreCenter i 0)) (centerExpr (coreCenter i 1)) (centerExpr (coreCenter i 2))
def faceW (i : Fin 38) : EPoint :=
  match activeIndex i with
  | some k => contactWitness k
  | none => inactiveW i

private theorem source_index :
    (∀ i : Fin 16, isBoundary (contact (bdIndex i)) = true ∧
      owner i ∈ members (contact (bdIndex i)) ∧ owner (next i) ∈ members (contact (bdIndex i))) ∧
    (∀ i : Fin 16, sourceFace ⟨2*i.val,by omega⟩ =
      (Geometry.Rod.MeshCertificate.Face.mk (prev i).val i.val (16+(owner i).val)).normalize) ∧
    (∀ i : Fin 16, sourceFace ⟨2*i.val+1,by omega⟩ =
      (Geometry.Rod.MeshCertificate.Face.mk i.val (16+(owner (next i)).val) (16+(owner i).val)).normalize) ∧
    (∀ (f : Fin 38) (j : Fin 3), (sourceFace ⟨32+f.val,by omega⟩).vertex j =
      16+(coreCenter f j).val) := by native_decide

def coreCheck (f : Fin 38) : Bool :=
  match activeIndex f with
  | some i => decide (∀ j : Fin 3, coreCenter f j ∈ members (contact i))
  | none => decide (∀ j : Fin 3, positive (minus (square (.coord 28))
      (normSq (subPoint (inactiveW f) (centerExpr (coreCenter f j))))) = true)

private theorem core_checked : ∀ f : Fin 38, coreCheck f = true := by native_decide

theorem face_witness {z : Vector} (hz : IsRoot z) (f : Fin 38) (j : Fin 3) :
    sqDist (pointAt z (faceW f)) (centerAt z (coreCenter f j)) ≤ (z 28)^2 := by
  have h := core_checked f
  cases ht : activeIndex f with
  | some i =>
    have hm : ∀ j : Fin 3, coreCenter f j ∈ members (contact i) :=
      of_decide_eq_true (by simpa only [coreCheck,ht] using h)
    simpa only [faceW,ht] using (contact_rod hz i _ (hm j)).le
  | none =>
    have hm : ∀ j : Fin 3, positive (minus (square (.coord 28))
        (normSq (subPoint (inactiveW f) (centerExpr (coreCenter f j))))) = true :=
      of_decide_eq_true (by simpa only [coreCheck,ht] using h)
    have hp := positive_sound hz.1 (hm j)
    simpa only [faceW,ht,centerAt] using (sub_pos.mp
      (by simpa only [eval_minus,eval_square,eval,eval_distSq] using hp :
        0 < (z 28)^2 - sqDist (pointAt z (inactiveW f)) (pointAt z (centerExpr (coreCenter f j))))).le

theorem anchors_contacts {z : Vector} (hz : IsRoot z) (i : Fin 16) :
    sqDist (anchor z (prev i)) (centerAt z (owner i)) ≤ (z 28)^2 ∧
    sqDist (anchor z i) (centerAt z (owner i)) ≤ (z 28)^2 := by
  have h : next (prev i) = i :=
    (show ∀ t : Fin 16, next (prev t) = t by decide +kernel) i
  refine ⟨?_,(contact_rod hz _ _ (source_index.1 i).2.1).le⟩
  simpa only [h, anchor, anchorE] using! (contact_rod hz _ _ (source_index.1 (prev i)).2.2).le

def orientCheck (a b c : ℕ) := positive (areaExpr (vertexE a) (vertexE b) (vertexE c))
theorem orient_sound {z : Vector} (hz : InBox z) {a b c : ℕ}
    (h : orientCheck a b c = true) :
    0 < orient (vertex z a) (vertex z b) (vertex z c) := by
  simpa only [areaExpr,eval_det,eval_subPoint,orient,vertex] using positive_sound hz h

def stepCheck : Step → Bool
  | .insert a b c u => orientCheck a b c && orientCheck a b u &&
      orientCheck b c u && orientCheck c a u
  | .flip a b c d => orientCheck a b c && orientCheck a c d &&
      orientCheck a b d && orientCheck b c d
  | .edge .. | .merge .. => false

private theorem mesh_checked : steps.all stepCheck = true := by native_decide

theorem step_valid {z : Vector} (hz : InBox z) {s : Step} (hs : s ∈ steps) : s.Valid (vertex z) := by
  have h := List.all_eq_true.mp mesh_checked s hs
  cases s with
  | insert a b c u =>
    simp only [stepCheck,Bool.and_eq_true] at h
    exact ⟨orient_sound hz h.1.1.1,orient_sound hz h.1.1.2,orient_sound hz h.1.2,orient_sound hz h.2⟩
  | flip a b c d =>
    simp only [stepCheck,Bool.and_eq_true] at h
    exact ⟨orient_sound hz h.1.1.1,orient_sound hz h.1.1.2,orient_sound hz h.1.2,orient_sound hz h.2⟩
  | edge a b c u => simp [stepCheck] at h
  | merge a b c u => simp [stepCheck] at h

def parentSide (a b c : ℕ) : Bool := decide (a = c ∨ b = c) || orientCheck a b c
private theorem parent_checked :
    (∀ f : Fin 70, orientCheck (sourceFace f).a (sourceFace f).b (sourceFace f).c = true) ∧
    (∀ (k : Fin 72) (j l : Fin 3), parentSide
      ((sourceFace (parent k)).vertex j) ((sourceFace (parent k)).vertex (next3 j))
      ((finalFace k).vertex l) = true) := by native_decide

theorem parent_sides {x : Vector} (hx : InBox x) (k : Fin 72) (j l : Fin 3) :
    0 ≤ orient (vertex x ((sourceFace (parent k)).vertex j))
      (vertex x ((sourceFace (parent k)).vertex (next3 j))) (vertex x ((finalFace k).vertex l)) := by
  rcases Bool.or_eq_true_iff.mp (parent_checked.2 k j l) with he | hp
  · rcases of_decide_eq_true he with h | h
    · rw [h]; simp [orient,vsub,cross]
    · rw [h]; simp [orient,cross,vsub,mul_comm]
  · exact (orient_sound hx hp).le

private theorem fan_checked :
    positive (determinant (anchorE 0) (anchorE 5)) = true ∧
    positive (determinant (anchorE 5) (anchorE 10)) = true ∧
    positive (determinant (anchorE 10) (anchorE 0)) = true ∧
    ∀ i : Fin 16, positive (determinant (anchorE i) (anchorE (next i))) = true := by native_decide

theorem cross_of_check {x : Vector} (hx : InBox x) {i j : Fin 16}
    (h : positive (determinant (anchorE i) (anchorE j)) = true) : 0 < cross (anchor x i) (anchor x j) := by
  simpa only [eval_det,anchor] using positive_sound hx h

theorem fan_surround {x : Vector} (hx : InBox x) :
    0 < cross (anchor x 0) (anchor x 5) ∧ 0 < cross (anchor x 5) (anchor x 10) ∧
    0 < cross (anchor x 10) (anchor x 0) ∧ ∀ i, 0 < cross (anchor x i) (anchor x (next i)) :=
  ⟨cross_of_check hx fan_checked.1,cross_of_check hx fan_checked.2.1,
    cross_of_check hx fan_checked.2.2.1,fun i => cross_of_check hx (fan_checked.2.2.2 i)⟩

theorem single_face (i : Fin 16) : sourceFace ⟨2*i.val,by omega⟩ =
    (Geometry.Rod.MeshCertificate.Face.mk (prev i).val i.val (16+(owner i).val)).normalize := source_index.2.1 i
theorem switching_face (i : Fin 16) : sourceFace ⟨2*i.val+1,by omega⟩ =
    (Geometry.Rod.MeshCertificate.Face.mk i.val (16+(owner (next i)).val) (16+(owner i).val)).normalize := source_index.2.2.1 i
theorem center_face_binding (f : Fin 38) (j : Fin 3) :
    (sourceFace ⟨32+f.val,by omega⟩).vertex j = 16+(coreCenter f j).val := source_index.2.2.2 f j
theorem source_positive {x : Vector} (hx : InBox x) (f : Fin 70) :
    0 < orient (vertex x (sourceFace f).a) (vertex x (sourceFace f).b)
      (vertex x (sourceFace f).c) := orient_sound hx (parent_checked.1 f)
theorem anchor_unit {x : Vector} (hx : IsRoot x) (i : Fin 16) : sqNorm (anchor x i) = 1 :=
  contact_unit hx _ (source_index.1 i).1

end DiskCovering.N28.Upper
