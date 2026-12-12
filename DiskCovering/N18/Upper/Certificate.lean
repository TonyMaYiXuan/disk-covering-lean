module

public import DiskCovering.N18.Upper.Intervals
public import DiskCovering.Geometry.Rod.MeshCertificate

@[expose] public section

namespace DiskCovering.N18.Upper
open Geometry.Basic (cross dot vadd)

inductive Witness where
  | root (index : Fin 16) (rods : Fin 3 → Fin 72)
  | rational (x y : ℚ)

structure CenterPatch where
  centers : Fin 3 → Fin 18
  witness : Witness

/-- Finite input for the upper-cover checker; it contains no real-valued
function, proposition, or geometric proof field. -/
structure Certificate where
  centerData : Array CenterPatch
  rewrites : List Geometry.Rod.MeshCertificate.Step
  terminal : List (Geometry.Rod.MeshCertificate.Face × Fin 46)

def Certificate.central (c : Certificate) (i : Fin 22) : CenterPatch :=
  c.centerData.getD i.val ⟨![0,0,0],.rational 0 0⟩

def CenterPatch.face (p : CenterPatch) : Geometry.Rod.MeshCertificate.Face :=
  ⟨12+(p.centers 0).val,12+(p.centers 1).val,12+(p.centers 2).val⟩

def CenterPatch.check (p : CenterPatch) : Bool :=
  match p.witness with
  | .root i es => (List.finRange 3).all (fun j => decide
      (Root.rod (es j) = (⟨30+i.val,by omega⟩,⟨12+(p.centers j).val,by omega⟩)))
  | .rational x y => (List.finRange 3).all (fun j => decide
      ((I.distSq (nodeBounds (12+(p.centers j).val)) (I.point2 x y)).hi ≤
        Root.x0Q Root.radiusIndex-Root.innerRadius))

def prev (i : Fin 12) : Fin 12 := ⟨(i.val+11)%12,by omega⟩
def next (i : Fin 12) : Fin 12 := ⟨(i.val+1)%12,by omega⟩

def singleFace (i : Fin 12) : Geometry.Rod.MeshCertificate.Face :=
  ⟨(prev i).val,i.val,12+i.val⟩
def switchingFace (i : Fin 12) : Geometry.Rod.MeshCertificate.Face :=
  ⟨i.val,12+(next i).val,12+i.val⟩

def initialFaces : List Geometry.Rod.MeshCertificate.Face :=
  (List.finRange 10).map (fun i => ⟨0,i.val+1,i.val+2⟩)

def Certificate.patchFace (c : Certificate) (i : Fin 46) : Geometry.Rod.MeshCertificate.Face :=
  if h : i.val<12 then singleFace ⟨i.val,h⟩
  else if h' : i.val<24 then switchingFace ⟨i.val-12,by omega⟩
  else (c.central ⟨i.val-24,by omega⟩).face

def stepCheck : Geometry.Rod.MeshCertificate.Step → Bool
  | .insert a b c u => decide
      (0 < (orientBounds a b c).lo ∧ 0 < (orientBounds a b u).lo ∧
       0 < (orientBounds b c u).lo ∧ 0 < (orientBounds c a u).lo)
  | .flip a b c d => decide
      (0 < (orientBounds a b c).lo ∧ 0 < (orientBounds a c d).lo ∧
       0 < (orientBounds a b d).lo ∧ 0 < (orientBounds b c d).lo)
  | .edge _ _ _ _ | .merge _ _ _ _ => false

def arcCheck (i : Fin 12) : Bool :=
  decide (0 < (I.cross (nodeBounds i.val) (nodeBounds (next i).val)).lo) &&
  decide (0 < (I.dot (I.vadd (nodeBounds i.val) (nodeBounds (next i).val))
    (nodeBounds i.val)).lo)

theorem stepCheck_sound {s : Geometry.Rod.MeshCertificate.Step} (h : stepCheck s = true) :
    s.Valid vertex := by
  cases s <;> simp only [stepCheck,decide_eq_true_eq,Bool.false_eq_true] at h
  · exact ⟨orient_pos_of_check h.1,orient_pos_of_check h.2.1,
      orient_pos_of_check h.2.2.1,orient_pos_of_check h.2.2.2⟩
  · exact ⟨orient_pos_of_check h.1,orient_pos_of_check h.2.1,
      orient_pos_of_check h.2.2.1,orient_pos_of_check h.2.2.2⟩

end DiskCovering.N18.Upper
