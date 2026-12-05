module

public import DiskCovering.N21.Root.Contacts
meta import DiskCovering.N21.Root.Contacts

@[expose] public section

namespace DiskCovering.N21.Upper

def fullFace : Fin 27 → Fin 3 → Fin 21 := ![
  ![14, 15, 17],
  ![0, 15, 14],
  ![0, 14, 10],
  ![15, 16, 17],
  ![2, 16, 15],
  ![0, 1, 15],
  ![1, 2, 15],
  ![11, 17, 16],
  ![4, 11, 16],
  ![2, 3, 16],
  ![3, 4, 16],
  ![11, 18, 17],
  ![6, 18, 11],
  ![4, 5, 11],
  ![5, 6, 11],
  ![12, 17, 18],
  ![12, 18, 19],
  ![6, 20, 18],
  ![18, 20, 19],
  ![12, 13, 17],
  ![8, 13, 12],
  ![7, 12, 19],
  ![7, 8, 12],
  ![13, 14, 17],
  ![10, 14, 13],
  ![8, 9, 13],
  ![9, 10, 13]]

def fullContact : Fin 27 → Option (Fin 14) := ![none, none, none, some 13, some 4, some 0, none, none, some 6, some 2, none, some 11, some 10, none, some 8, none, some 7, some 9, none, some 12, some 5, none, some 3, none, none, none, some 1]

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
