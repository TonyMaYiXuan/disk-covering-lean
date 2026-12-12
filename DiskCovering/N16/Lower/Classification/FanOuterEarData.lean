module

public import DiskCovering.N16.Lower.Classification.FanCertificateData
meta import DiskCovering.N16.Lower.Classification.FanCertificateData
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-! The eight outside-ear layouts of the original cases 132 and 133.
Boundary indices are forward offsets from the left anchor of owner zero.
The two windows use the right anchor of the first owner and the left
anchor of the second, with a full turn allowed at the seam. -/

namespace DiskCovering.N16.Lower.Classification.OuterEar

structure Layout where
  key : FanKey
  cut : Fin 5 → ℕ
  earLeft : Fin 12
  minus : Fin 4
  qSecond : Bool
  minusAnchor : ℕ
  plusAnchor : ℕ
  minusFace : Face
  plusFace : Face

def Layout.plus (w : Layout) : Fin 4 := w.minus + 2
def Layout.qEdge (w : Layout) : Fin 4 := if w.qSecond then w.minus + 1 else w.minus
def Layout.threeEdge (w : Layout) : Fin 4 := if w.qSecond then w.minus else w.minus + 1
def Layout.guard (w : Layout) (j : Fin 4) : Fin 12 :=
  ⟨w.cut j.succ % 12, Nat.mod_lt _ (by decide)⟩

def Layout.earMiddle (w : Layout) : Fin 12 := w.earLeft + 1
def Layout.earRight (w : Layout) : Fin 12 := w.earLeft + 2
def Layout.windowOwner (w : Layout) : Fin 12 :=
  ⟨w.minusAnchor % 12, Nat.mod_lt _ (by decide)⟩

def Layout.edgeFace (w : Layout) (j : Fin 4) : Face :=
  ((w.guard j).val, 12 + j.val, 12 + (j+1 : Fin 4).val)

def Layout.startFace (w : Layout) (j : Fin 4) : Face :=
  (w.cut j.castSucc % 12, 12 + (j-1 : Fin 4).val, 12 + j.val)

def Layout.earFace (w : Layout) : Face :=
  (w.earLeft.val, w.earMiddle.val, w.earRight.val)

def Layout.arcs (w : Layout) : List (Fin 12) :=
  [w.earLeft, w.earMiddle, w.earRight, w.guard w.plus, w.guard (w.plus+1),
    w.guard w.threeEdge, w.windowOwner]

/-- Every use of a face refers to the original fan formula. The natural
anchor indices carry the full-turn correction needed by the windows. -/
def Layout.Valid (w : Layout) : Prop :=
  w.cut 0 = 0 ∧ w.cut 4 = 12 ∧
  (∀ j : Fin 4, w.cut j.castSucc ≤ w.cut j.succ ∧ w.cut j.succ ≤ w.cut j.castSucc + 6) ∧
  (∀ j : Fin 4, w.edgeFace j ∈ fanFaces w.key ∧ w.startFace j ∈ fanFaces w.key) ∧
  w.earFace ∈ fanFaces w.key ∧
  (w.guard w.qEdge = w.earLeft ∨ w.guard w.qEdge = w.earRight) ∧
  w.minusFace ∈ fanFaces w.key ∧ w.plusFace ∈ fanFaces w.key ∧
  ((w.minusAnchor+11)%12) ∈ w.minusFace.sites ∧
  12+w.minus.val ∈ w.minusFace.sites ∧
  (w.plusAnchor%12) ∈ w.plusFace.sites ∧
  12+w.plus.val ∈ w.plusFace.sites ∧
  w.cut w.minus.castSucc ≤ w.minusAnchor ∧ w.minusAnchor ≤ w.cut w.minus.castSucc+6 ∧
  w.cut w.plus.castSucc ≤ w.plusAnchor ∧ w.plusAnchor ≤ w.cut w.plus.castSucc+6 ∧
  w.minusAnchor+1 = w.plusAnchor+(if w.plus.val < w.minus.val then 12 else 0) ∧
  w.arcs.Nodup

instance (w : Layout) : Decidable w.Valid := by
  unfold Layout.Valid
  letI : Decidable (∀ j : Fin 4, w.cut j.castSucc ≤ w.cut j.succ ∧
      w.cut j.succ ≤ w.cut j.castSucc + 6) := Fintype.decidableForallFintype
  letI : Decidable (∀ j : Fin 4, w.edgeFace j ∈ fanFaces w.key ∧
      w.startFace j ∈ fanFaces w.key) := Fintype.decidableForallFintype
  infer_instance

private def layouts : List Layout :=
  [ ⟨⟨12, 8, [2,3,3,3]⟩, ![0,2,6,9,12], 2, 3, true, 13, 2, (11,0,15), (2,12,13)⟩
  , ⟨⟨12, 2048, [2,3,3,3]⟩, ![0,2,5,8,12], 10, 3, false, 13, 2, (10,0,15), (2,12,13)⟩
  , ⟨⟨12, 8, [3,2,3,3]⟩, ![0,4,6,9,12], 2, 0, false, 5, 6, (2,4,12), (6,13,14)⟩
  , ⟨⟨12, 64, [3,2,3,3]⟩, ![0,3,5,9,12], 5, 0, true, 4, 5, (2,3,12), (5,13,14)⟩
  , ⟨⟨12, 64, [3,3,2,3]⟩, ![0,3,7,9,12], 5, 1, false, 8, 9, (5,7,13), (9,14,15)⟩
  , ⟨⟨12, 512, [3,3,2,3]⟩, ![0,3,6,8,12], 8, 1, true, 7, 8, (5,6,13), (8,14,15)⟩
  , ⟨⟨12, 512, [3,3,3,2]⟩, ![0,3,6,10,12], 8, 2, false, 11, 0, (8,10,14), (0,1,12)⟩
  , ⟨⟨12, 2, [3,3,3,2]⟩, ![0,4,7,10,12], 0, 2, true, 11, 0, (9,10,14), (0,2,12)⟩ ]

private def rowCheck (row : FanRow) : Bool :=
  match row.witness with
  | .negative _ => true
  | .model m =>
    if m.caseIndex ∈ ([132, 133] : List ℕ) then
      layouts.any (fun w => decide (w.key = row.key) && decide w.Valid)
    else true

set_option maxHeartbeats 0 in
private theorem rows_checked : fanCertificateRows.all rowCheck = true := by native_decide

theorem layout_of_row (row : FanRow) (hrow : row ∈ fanCertificateRows)
    (m : FanMap) (hmodel : row.witness = .model m) (hcase : m.caseIndex ∈ ([132,133] : List ℕ)) :
    ∃ w : Layout, w.key = row.key ∧ w.Valid := by
  have h := List.all_eq_true.mp rows_checked row hrow
  simp only [rowCheck, hmodel, ite_eq_left hcase] at h
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h
  rcases Bool.and_eq_true_iff.mp hw with ⟨hk, hv⟩
  exact ⟨w, of_decide_eq_true hk, of_decide_eq_true hv⟩

end DiskCovering.N16.Lower.Classification.OuterEar
