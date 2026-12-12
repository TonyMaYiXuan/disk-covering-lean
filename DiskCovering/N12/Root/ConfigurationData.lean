module

public import DiskCovering.N12.Root.KKTSystem
public import DiskCovering.Geometry.Rod.MeshCertificate

@[expose] public section

/-! Generated from the original labelled contact graph and polynomial model.
No numerical coordinates or root-existence assumptions enter these definitions.
Regenerate with the offline certificate generator.
-/

namespace DiskCovering.N12.Root
noncomputable section

def next9 : Fin 9 → Fin 9 := ![1,2,3,4,5,6,7,8,0]
def prev9 : Fin 9 → Fin 9 := ![8,0,1,2,3,4,5,6,7]

theorem next9_prev9 (i : Fin 9) : next9 (prev9 i) = i := by
  fin_cases i <;> rfl

theorem prev9_next9 (i : Fin 9) : prev9 (next9 i) = i := by
  fin_cases i <;> rfl

def boundaryCenter (i : Fin 9) : Fin 12 := ⟨i.val, by omega⟩

def centersAt (x : Params) : Fin 12 → Point :=
  ![(-1 * (x 2), 0),
    ((-1 / 2) * (x 1) * (x 4) + (-1 / 2) * (x 1) * (x 5) * (x 6), (-1 / 2) * (x 1) * (x 4) * (x 6) + (1 / 2) * (x 1) * (x 5)),
    ((-1 / 2) * (x 1) * (x 4) + (1 / 2) * (x 1) * (x 5) * (x 6), (-1 / 2) * (x 1) * (x 4) * (x 6) + (-1 / 2) * (x 1) * (x 5)),
    ((1 / 2) * (x 2), (-1 / 2) * (x 2) * (x 6)),
    ((x 1) * (x 4), -1 * (x 1) * (x 5)),
    ((x 1) * (x 4), (x 1) * (x 5)),
    ((1 / 2) * (x 2), (1 / 2) * (x 2) * (x 6)),
    ((-1 / 2) * (x 1) * (x 4) + (1 / 2) * (x 1) * (x 5) * (x 6), (1 / 2) * (x 1) * (x 4) * (x 6) + (1 / 2) * (x 1) * (x 5)),
    ((-1 / 2) * (x 1) * (x 4) + (-1 / 2) * (x 1) * (x 5) * (x 6), (1 / 2) * (x 1) * (x 4) * (x 6) + (-1 / 2) * (x 1) * (x 5)),
    ((x 3), 0),
    ((-1 / 2) * (x 3), (1 / 2) * (x 3) * (x 6)),
    ((-1 / 2) * (x 3), (-1 / 2) * (x 3) * (x 6))]

def anchors (x : Params) : Fin 9 → Point :=
  ![((-1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 2 + -1 * (x 4) * (x 5) * (x 6) + (1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 + (-1 / 4) * (x 5) ^ 2, (-1 / 2) * (x 4) ^ 2 * (x 6) + (1 / 2) * (x 4) * (x 5) * (x 6) ^ 2 + (-1 / 2) * (x 4) * (x 5) + (1 / 2) * (x 5) ^ 2 * (x 6)),
    ((-1 / 2), (-1 / 2) * (x 6)),
    ((-1 / 2) * (x 4) ^ 2 + (x 4) * (x 5) * (x 6) + (1 / 2) * (x 5) ^ 2, (-1 / 2) * (x 4) ^ 2 * (x 6) + -1 * (x 4) * (x 5) + (1 / 2) * (x 5) ^ 2 * (x 6)),
    ((1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 + (1 / 4) * (x 4) ^ 2 + (-1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 + (-1 / 4) * (x 5) ^ 2, (-1 / 2) * (x 4) * (x 5) * (x 6) ^ 2 + (-1 / 2) * (x 4) * (x 5)),
    (1, 0),
    ((x 4) ^ 2 + -1 * (x 5) ^ 2, 2 * (x 4) * (x 5)),
    ((-1 / 2) * (x 4) ^ 2 + (x 4) * (x 5) * (x 6) + (1 / 2) * (x 5) ^ 2, (1 / 2) * (x 4) ^ 2 * (x 6) + (x 4) * (x 5) + (-1 / 2) * (x 5) ^ 2 * (x 6)),
    ((-1 / 2), (1 / 2) * (x 6)),
    ((-1 / 2) * (x 4) ^ 2 + -1 * (x 4) * (x 5) * (x 6) + (1 / 2) * (x 5) ^ 2, (1 / 2) * (x 4) ^ 2 * (x 6) + -1 * (x 4) * (x 5) + (-1 / 2) * (x 5) ^ 2 * (x 6))]

def activeWitnesses (x : Params) : Fin 6 → Point :=
  ![((-1 / 2) * (x 0) + (-1 / 2) * (x 3), (-1 / 2) * (x 0) * (x 6) + (-1 / 2) * (x 3) * (x 6)),
    ((x 0) + (x 3), 0),
    ((-1 / 2) * (x 0) + (-1 / 2) * (x 3), (1 / 2) * (x 0) * (x 6) + (1 / 2) * (x 3) * (x 6)),
    ((x 0) + -1 * (x 2), 0),
    ((-1 / 2) * (x 0) + (1 / 2) * (x 2), (1 / 2) * (x 0) * (x 6) + (-1 / 2) * (x 2) * (x 6)),
    ((-1 / 2) * (x 0) + (1 / 2) * (x 2), (-1 / 2) * (x 0) * (x 6) + (1 / 2) * (x 2) * (x 6))]

def faceIndices : Fin 13 → Fin 3 → Fin 12 :=
  ![![0,1,11],
    ![0,10,8],
    ![0,11,10],
    ![1,2,11],
    ![2,3,11],
    ![3,4,9],
    ![3,9,11],
    ![4,5,9],
    ![5,6,9],
    ![6,7,10],
    ![6,10,9],
    ![7,8,10],
    ![9,10,11]]

def activeFaces : Fin 6 → Fin 3 → Fin 12 :=
  ![![1,2,11],
    ![4,5,9],
    ![7,8,10],
    ![0,10,11],
    ![3,9,11],
    ![6,9,10]]

def globalToD3 : Fin 12 → Fin 12 := ![4,
    11,
    8,
    5,
    9,
    6,
    3,
    10,
    7,
    0,
    1,
    2]

theorem globalToD3_bijective : Function.Bijective globalToD3 := by
  decide +kernel

end
end DiskCovering.N12.Root
