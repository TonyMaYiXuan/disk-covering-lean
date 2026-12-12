module

public import DiskCovering.N16.Lower.Classification.FanCertificateData
meta import DiskCovering.N16.Lower.Classification.FanCertificateData
public import DiskCovering.N16.Lower.Classification.TwoCoreNineOwner
meta import DiskCovering.N16.Lower.Classification.TwoCoreNineOwner

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

private structure Layout where
  key : FanKey
  start : Fin 12
  u : Fin 16
  v : Fin 16
  left : Face
  middle : Face
  right : Face

private def layouts : List Layout :=
  [ ⟨⟨12, 128, [2, 2, 3, 4]⟩, 4, 14, 15, (4, 5, 14), (8, 14, 15), (11, 0, 15)⟩
  , ⟨⟨12, 512, [2, 2, 4, 3]⟩, 4, 14, 15, (4, 5, 14), (8, 14, 15), (11, 0, 15)⟩
  , ⟨⟨12, 0, [2, 2, 4, 4]⟩, 4, 14, 15, (4, 5, 14), (8, 14, 15), (11, 0, 15)⟩
  , ⟨⟨12, 32, [2, 3, 4, 2]⟩, 2, 13, 14, (2, 3, 13), (6, 13, 14), (9, 10, 14)⟩
  , ⟨⟨12, 128, [2, 4, 3, 2]⟩, 2, 13, 14, (2, 3, 13), (6, 13, 14), (9, 10, 14)⟩
  , ⟨⟨12, 0, [2, 4, 4, 2]⟩, 2, 13, 14, (2, 3, 13), (6, 13, 14), (9, 10, 14)⟩
  , ⟨⟨12, 2, [3, 2, 2, 4]⟩, 8, 15, 12, (8, 9, 15), (0, 15, 12), (3, 4, 12)⟩
  , ⟨⟨12, 8, [3, 4, 2, 2]⟩, 0, 12, 13, (0, 1, 12), (4, 12, 13), (7, 8, 13)⟩
  , ⟨⟨12, 2048, [4, 2, 2, 3]⟩, 8, 15, 12, (8, 9, 15), (0, 15, 12), (3, 4, 12)⟩
  , ⟨⟨12, 0, [4, 2, 2, 4]⟩, 8, 15, 12, (8, 9, 15), (0, 15, 12), (3, 4, 12)⟩
  , ⟨⟨12, 32, [4, 3, 2, 2]⟩, 0, 12, 13, (0, 1, 12), (4, 12, 13), (7, 8, 13)⟩
  , ⟨⟨12, 0, [4, 4, 2, 2]⟩, 0, 12, 13, (0, 1, 12), (4, 12, 13), (7, 8, 13)⟩ ]

private def layoutCheck (w : Layout) : Bool :=
  decide (w.left ∈ fanFaces w.key ∧ w.middle ∈ fanFaces w.key ∧ w.right ∈ fanFaces w.key ∧
    w.start.val ∈ faceVertices w.left ∧ w.u.val ∈ faceVertices w.left ∧
    (w.start.val+4)%12 ∈ faceVertices w.middle ∧
    w.u.val ∈ faceVertices w.middle ∧ w.v.val ∈ faceVertices w.middle ∧
    (w.start.val+8)%12 ∈ faceVertices w.right ∧ w.v.val ∈ faceVertices w.right)

private def rowCheck (row : FanRow) : Bool :=
  match row.witness with
  | .negative _ => true
  | .model m =>
    if m.caseIndex ∈ ([123, 126, 151] : List ℕ) then
      layouts.any (fun w => decide (w.key = row.key) && layoutCheck w)
    else true

set_option maxHeartbeats 0 in
private theorem rows_checked : fanCertificateRows.all rowCheck = true := by native_decide

/-- The certified original model rows for 123, 126 and 151 cannot be supplied
by B12's actual owner rotation and actual face table. -/
theorem fan_nine_owner_excluded (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (key : FanKey) (rotation : Fin s.B) (site : ℕ → Fin 16)
    (houter : ∀ i < s.B, (site i).val = (rotation.val+i)%s.B)
    (hfaces : ∀ f ∈ fanFaces key, ∃ h : Fin s.faces.length,
      ∀ v ∈ faceVertices f, (site v).val ∈ faceVertices (s.faces.get h))
    (row : FanRow) (hrow : row ∈ fanCertificateRows) (hkey : row.key = key)
    (model : FanMap) (hmodel : row.witness = .model model)
    (hcase : model.caseIndex ∈ ([123,126,151] : List ℕ)) : False := by
  have hcheck := List.all_eq_true.mp rows_checked row hrow
  simp only [rowCheck, hmodel, ite_eq_left hcase] at hcheck
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hcheck
  simp only [Bool.and_eq_true] at hw
  obtain ⟨hwkey, hwcheck⟩ := hw
  have heq : w.key = key := (of_decide_eq_true hwkey).trans hkey
  unfold layoutCheck at hwcheck
  have hp := of_decide_eq_true hwcheck
  rcases hp with ⟨hl, hm, hr, hstart, hlu, hmiddle, hmu, hmv, hright, hrv⟩
  rw [heq] at hl hm hr
  obtain ⟨l, hl⟩ := hfaces w.left hl
  obtain ⟨m, hm⟩ := hfaces w.middle hm
  obtain ⟨r, hr⟩ := hfaces w.right hr
  let start : Fin s.B := ⟨(rotation.val + w.start.val)%s.B, Nat.mod_lt _ (by omega)⟩
  have howner (j : ℕ) : (site ((w.start.val+j)%12)).val = (start.val+j)%s.B := by
    have hn : (w.start.val+j)%12 < s.B := by rw [hB]; exact Nat.mod_lt _ (by decide)
    rw [houter _ hn]
    simp only [start, hB, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  apply twoCore_nine_owner_faces_false ρ s hB start 4 (by decide) (by decide)
    (site w.u.val) (site w.v.val) l m r
  · have ho := howner 0
    simp only [Nat.add_zero, Nat.mod_eq_of_lt w.start.isLt, Nat.mod_eq_of_lt start.isLt] at ho
    rw [← ho]
    exact hl _ hstart
  · exact hl _ hlu
  · rw [← howner 4]
    exact hm _ hmiddle
  · exact hm _ hmu
  · exact hm _ hmv
  · rw [← howner 8]
    exact hr _ hright
  · exact hr _ hrv

end DiskCovering.N16.Lower.Classification
