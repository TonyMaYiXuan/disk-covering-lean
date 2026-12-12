module

public import DiskCovering.N21.Root.Contacts
meta import DiskCovering.N21.Root.Contacts

@[expose] public section

namespace DiskCovering.N21.Upper
open Root.Upper (activeFace)

def fullFaceImpl : Fin 27 → Fin 3 → Fin 21 := (fun k => match k.val with
  | 0 => ![14, 15, 17]
  | 1 => ![0, 15, 14]
  | 2 => ![0, 14, 10]
  | 3 => ![15, 16, 17]
  | 4 => ![2, 16, 15]
  | 5 => ![0, 1, 15]
  | 6 => ![1, 2, 15]
  | 7 => ![11, 17, 16]
  | 8 => ![4, 11, 16]
  | 9 => ![2, 3, 16]
  | 10 => ![3, 4, 16]
  | 11 => ![11, 18, 17]
  | 12 => ![6, 18, 11]
  | 13 => ![4, 5, 11]
  | 14 => ![5, 6, 11]
  | 15 => ![12, 17, 18]
  | 16 => ![12, 18, 19]
  | 17 => ![6, 20, 18]
  | 18 => ![18, 20, 19]
  | 19 => ![12, 13, 17]
  | 20 => ![8, 13, 12]
  | 21 => ![7, 12, 19]
  | 22 => ![7, 8, 12]
  | 23 => ![13, 14, 17]
  | 24 => ![10, 14, 13]
  | 25 => ![8, 9, 13]
  | _ => ![9, 10, 13])
@[simp] theorem fullFaceImpl_0 : fullFaceImpl 0 = ![14, 15, 17] := rfl
@[simp] theorem fullFaceImpl_1 : fullFaceImpl 1 = ![0, 15, 14] := rfl
@[simp] theorem fullFaceImpl_2 : fullFaceImpl 2 = ![0, 14, 10] := rfl
@[simp] theorem fullFaceImpl_3 : fullFaceImpl 3 = ![15, 16, 17] := rfl
@[simp] theorem fullFaceImpl_4 : fullFaceImpl 4 = ![2, 16, 15] := rfl
@[simp] theorem fullFaceImpl_5 : fullFaceImpl 5 = ![0, 1, 15] := rfl
@[simp] theorem fullFaceImpl_6 : fullFaceImpl 6 = ![1, 2, 15] := rfl
@[simp] theorem fullFaceImpl_7 : fullFaceImpl 7 = ![11, 17, 16] := rfl
@[simp] theorem fullFaceImpl_8 : fullFaceImpl 8 = ![4, 11, 16] := rfl
@[simp] theorem fullFaceImpl_9 : fullFaceImpl 9 = ![2, 3, 16] := rfl
@[simp] theorem fullFaceImpl_10 : fullFaceImpl 10 = ![3, 4, 16] := rfl
@[simp] theorem fullFaceImpl_11 : fullFaceImpl 11 = ![11, 18, 17] := rfl
@[simp] theorem fullFaceImpl_12 : fullFaceImpl 12 = ![6, 18, 11] := rfl
@[simp] theorem fullFaceImpl_13 : fullFaceImpl 13 = ![4, 5, 11] := rfl
@[simp] theorem fullFaceImpl_14 : fullFaceImpl 14 = ![5, 6, 11] := rfl
@[simp] theorem fullFaceImpl_15 : fullFaceImpl 15 = ![12, 17, 18] := rfl
@[simp] theorem fullFaceImpl_16 : fullFaceImpl 16 = ![12, 18, 19] := rfl
@[simp] theorem fullFaceImpl_17 : fullFaceImpl 17 = ![6, 20, 18] := rfl
@[simp] theorem fullFaceImpl_18 : fullFaceImpl 18 = ![18, 20, 19] := rfl
@[simp] theorem fullFaceImpl_19 : fullFaceImpl 19 = ![12, 13, 17] := rfl
@[simp] theorem fullFaceImpl_20 : fullFaceImpl 20 = ![8, 13, 12] := rfl
@[simp] theorem fullFaceImpl_21 : fullFaceImpl 21 = ![7, 12, 19] := rfl
@[simp] theorem fullFaceImpl_22 : fullFaceImpl 22 = ![7, 8, 12] := rfl
@[simp] theorem fullFaceImpl_23 : fullFaceImpl 23 = ![13, 14, 17] := rfl
@[simp] theorem fullFaceImpl_24 : fullFaceImpl 24 = ![10, 14, 13] := rfl
@[simp] theorem fullFaceImpl_25 : fullFaceImpl 25 = ![8, 9, 13] := rfl
@[simp] theorem fullFaceImpl_26 : fullFaceImpl 26 = ![9, 10, 13] := rfl
def fullFace : Fin 27 → Fin 3 → Fin 21 := fullFaceImpl

def fullContactImpl : Fin 27 → Option (Fin 14) := (fun k => match k.val with
  | 0 => none
  | 1 => none
  | 2 => none
  | 3 => some 13
  | 4 => some 4
  | 5 => some 0
  | 6 => none
  | 7 => none
  | 8 => some 6
  | 9 => some 2
  | 10 => none
  | 11 => some 11
  | 12 => some 10
  | 13 => none
  | 14 => some 8
  | 15 => none
  | 16 => some 7
  | 17 => some 9
  | 18 => none
  | 19 => some 12
  | 20 => some 5
  | 21 => none
  | 22 => some 3
  | 23 => none
  | 24 => none
  | 25 => none
  | _ => some 1)
@[simp] theorem fullContactImpl_0 : fullContactImpl 0 = none := rfl
@[simp] theorem fullContactImpl_1 : fullContactImpl 1 = none := rfl
@[simp] theorem fullContactImpl_2 : fullContactImpl 2 = none := rfl
@[simp] theorem fullContactImpl_3 : fullContactImpl 3 = some 13 := rfl
@[simp] theorem fullContactImpl_4 : fullContactImpl 4 = some 4 := rfl
@[simp] theorem fullContactImpl_5 : fullContactImpl 5 = some 0 := rfl
@[simp] theorem fullContactImpl_6 : fullContactImpl 6 = none := rfl
@[simp] theorem fullContactImpl_7 : fullContactImpl 7 = none := rfl
@[simp] theorem fullContactImpl_8 : fullContactImpl 8 = some 6 := rfl
@[simp] theorem fullContactImpl_9 : fullContactImpl 9 = some 2 := rfl
@[simp] theorem fullContactImpl_10 : fullContactImpl 10 = none := rfl
@[simp] theorem fullContactImpl_11 : fullContactImpl 11 = some 11 := rfl
@[simp] theorem fullContactImpl_12 : fullContactImpl 12 = some 10 := rfl
@[simp] theorem fullContactImpl_13 : fullContactImpl 13 = none := rfl
@[simp] theorem fullContactImpl_14 : fullContactImpl 14 = some 8 := rfl
@[simp] theorem fullContactImpl_15 : fullContactImpl 15 = none := rfl
@[simp] theorem fullContactImpl_16 : fullContactImpl 16 = some 7 := rfl
@[simp] theorem fullContactImpl_17 : fullContactImpl 17 = some 9 := rfl
@[simp] theorem fullContactImpl_18 : fullContactImpl 18 = none := rfl
@[simp] theorem fullContactImpl_19 : fullContactImpl 19 = some 12 := rfl
@[simp] theorem fullContactImpl_20 : fullContactImpl 20 = some 5 := rfl
@[simp] theorem fullContactImpl_21 : fullContactImpl 21 = none := rfl
@[simp] theorem fullContactImpl_22 : fullContactImpl 22 = some 3 := rfl
@[simp] theorem fullContactImpl_23 : fullContactImpl 23 = none := rfl
@[simp] theorem fullContactImpl_24 : fullContactImpl 24 = none := rfl
@[simp] theorem fullContactImpl_25 : fullContactImpl 25 = none := rfl
@[simp] theorem fullContactImpl_26 : fullContactImpl 26 = some 1 := rfl
def fullContact : Fin 27 → Option (Fin 14) := fullContactImpl

/-- Orientation may reverse a face, but the contact selector preserves
its three physical center labels. -/
def contactLabelsCheck : Bool := decide (∀ (f : Fin 27) (a : Fin 14),
  fullContact f = some a → ∀ i : Fin 21,
    (∃ j : Fin 3, fullFace f j = i) ↔ (∃ j : Fin 3, activeFace a j = i))

theorem actual_contactLabelsCheck : contactLabelsCheck = true := by native_decide

theorem full_contact_labels (f : Fin 27) (a : Fin 14) (h : fullContact f = some a)
    (i : Fin 21) :
    (∃ j : Fin 3, fullFace f j = i) ↔ (∃ j : Fin 3, activeFace a j = i) :=
  (of_decide_eq_true actual_contactLabelsCheck) f a h i

end DiskCovering.N21.Upper
