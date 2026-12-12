module

public import DiskCovering.N23.Root.Definition
public import DiskCovering.N23.Root.Kinematics
public import DiskCovering.Geometry.Circle.CircleIntersection

@[expose] public section

open DiskCovering.N23.Root.Internal (radius)

/-! One physical realization for the root, upper cover, and candidate network.
Indices 0..22 are the original centers; 23..45 are the original active-face
witnesses; 46..60 are the original counterclockwise switching anchors. -/

namespace DiskCovering.N23.Root

noncomputable abbrev centersAt : Root.Vector → Fin 23 → Point := Root.Program.centerAt
noncomputable abbrev faceWitnessAt : Root.Vector → Fin 23 → Point := Root.Program.faceWitnessAt
noncomputable abbrev boundaryAt : Root.Vector → Fin 15 → Point := Root.Program.boundaryAt

noncomputable def Internal.centers : Fin 23 → Point := centersAt Root.exactRoot
noncomputable def faceWitness : Fin 23 → Point := faceWitnessAt Root.exactRoot
noncomputable def boundary : Fin 15 → Point := boundaryAt Root.exactRoot

def outerOrder : Fin 15 → Fin 23 :=
  ![18,8,11,15,17,10,21,22,20,14,12,16,13,9,19]

def reflectedCenter : Fin 23 → Fin 23 :=
  fun i =>
  match i.val with
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 4
  | 4 => 3
  | 5 => 7
  | 6 => 6
  | 7 => 5
  | 8 => 9
  | 9 => 8
  | 10 => 14
  | 11 => 13
  | 12 => 17
  | 13 => 11
  | 14 => 10
  | 15 => 16
  | 16 => 15
  | 17 => 12
  | 18 => 19
  | 19 => 18
  | 20 => 21
  | 21 => 20
  | _ => 22

noncomputable def realizationAt (z : Root.Vector) (i : Fin 61) : Point :=
  if h : i.val < 23 then centersAt z ⟨i.val,h⟩
  else if h' : i.val < 46 then faceWitnessAt z ⟨i.val-23, by omega⟩
  else boundaryAt z ⟨i.val-46, by omega⟩

noncomputable def realization : Fin 61 → Point := realizationAt Root.exactRoot

/-- The mesh additionally uses label 61 for the origin. -/
noncomputable def pointAt (z : Root.Vector) (i : ℕ) : Point :=
  if h : i < 61 then realizationAt z ⟨i,h⟩ else (0,0)

noncomputable def actualPoint : ℕ → Point := pointAt Root.exactRoot

theorem realizationAt_center (z : Root.Vector) (i : Fin 23) :
    realizationAt z ⟨i.val, by omega⟩ = centersAt z i := by
  simp only [realizationAt, i.isLt, dite_true]

theorem realizationAt_face (z : Root.Vector) (i : Fin 23) :
    realizationAt z ⟨23+i.val, by omega⟩ = faceWitnessAt z i := by
  simp [realizationAt, show ¬ 23+i.val < 23 by omega,
    show 23+i.val < 46 by omega]

theorem realizationAt_boundary (z : Root.Vector) (i : Fin 15) :
    realizationAt z ⟨46+i.val, by omega⟩ = boundaryAt z i := by
  simp [realizationAt, show ¬ 46+i.val < 23 by omega,
    show ¬ 46+i.val < 46 by omega]

theorem pointAt_center (z : Root.Vector) (i : Fin 23) :
    pointAt z i.val = centersAt z i := by
  simpa only [pointAt, show i.val < 61 by omega, dite_true] using
    realizationAt_center z i

theorem pointAt_boundary (z : Root.Vector) (i : Fin 15) :
    pointAt z (46+i.val) = boundaryAt z i := by
  simpa only [pointAt, show 46+i.val < 61 by omega, dite_true] using
    realizationAt_boundary z i

theorem origin_point (z : Root.Vector) : pointAt z 61 = (0,0) := by
  simp only [pointAt, lt_self_iff_false, dite_false]

theorem centers_radius_identity : radius = Root.exactRoot 0 := rfl

end DiskCovering.N23.Root
