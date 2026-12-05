module

public import DiskCovering.N16.Lower.Classification.Input

@[expose] public section

set_option maxRecDepth 10000

/-! Original face rows used by the 39-class fan certificate.  Their binding
    to the original Fin-176 table is a separate Lean proof obligation. -/

namespace DiskCovering.N16.Classification

def fanTargetIds : List ℕ := [40, 43, 46, 48, 55, 60, 64, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 123, 126, 128, 129, 130, 131, 132, 133, 138, 139, 140, 141, 142, 143, 151, 158, 159, 160, 161, 163]

def fanTargetFaces (k : ℕ) : List Face :=
  match k with
  | 40 => [(0,1,11), (1,2,11), (2,3,11), (8,9,12), (0,10,12), (9,10,12), (0,11,12), (3,4,13), (4,5,13), (3,11,13), (11,12,13), (5,6,14), (6,7,14), (5,13,14), (12,13,14), (7,8,15), (8,12,15), (7,14,15), (12,14,15)]
  | 43 => [(0,1,11), (1,2,11), (2,3,11), (8,9,12), (0,10,12), (9,10,12), (0,11,12), (3,4,13), (4,5,13), (3,11,13), (11,12,13), (5,6,14), (5,13,14), (12,13,14), (6,7,15), (7,8,15), (8,12,15), (6,14,15), (12,14,15)]
  | 46 => [(0,1,11), (1,2,11), (2,3,11), (8,9,12), (0,10,12), (9,10,12), (0,11,12), (3,4,13), (4,5,13), (3,11,13), (11,12,13), (6,7,14), (7,8,14), (8,12,14), (12,13,14), (5,6,15), (5,13,15), (6,14,15), (13,14,15)]
  | 48 => [(0,1,11), (1,2,11), (2,3,11), (8,9,12), (0,10,12), (9,10,12), (0,11,12), (3,4,13), (4,5,13), (3,11,13), (11,12,13), (7,8,14), (8,12,14), (12,13,14), (5,6,15), (6,7,15), (5,13,15), (7,14,15), (13,14,15)]
  | 55 => [(0,1,11), (1,2,11), (2,3,11), (8,9,12), (0,10,12), (9,10,12), (0,11,12), (3,4,13), (3,11,13), (11,12,13), (4,5,14), (5,6,14), (4,13,14), (12,13,14), (6,7,15), (7,8,15), (8,12,15), (6,14,15), (12,14,15)]
  | 60 => [(0,1,11), (1,2,11), (2,3,11), (8,9,12), (0,10,12), (9,10,12), (0,11,12), (3,4,13), (3,11,13), (11,12,13), (6,7,14), (7,8,14), (8,12,14), (12,13,14), (4,5,15), (5,6,15), (4,13,15), (6,14,15), (13,14,15)]
  | 64 => [(0,1,11), (1,2,11), (2,3,11), (8,9,12), (0,10,12), (9,10,12), (0,11,12), (4,5,13), (5,6,13), (11,12,13), (3,4,14), (3,11,14), (4,13,14), (11,13,14), (6,7,15), (7,8,15), (8,12,15), (6,13,15), (12,13,15)]
  | 66 => [(0,1,11), (1,2,11), (2,3,11), (8,9,12), (0,10,12), (9,10,12), (0,11,12), (5,6,13), (11,12,13), (3,4,14), (4,5,14), (3,11,14), (5,13,14), (11,13,14), (6,7,15), (7,8,15), (8,12,15), (6,13,15), (12,13,15)]
  | 80 => [(0,1,11), (1,2,11), (2,3,11), (0,10,12), (9,10,12), (0,11,12), (3,4,13), (4,5,13), (3,11,13), (11,12,13), (5,6,14), (6,7,14), (7,8,14), (5,13,14), (12,13,14), (8,9,15), (9,12,15), (8,14,15), (12,14,15)]
  | 81 => [(0,1,11), (1,2,11), (2,3,11), (0,10,12), (9,10,12), (0,11,12), (3,4,13), (4,5,13), (3,11,13), (11,12,13), (5,6,14), (6,7,14), (5,13,14), (12,13,14), (7,8,15), (8,9,15), (9,12,15), (7,14,15), (12,14,15)]
  | 82 => [(0,1,11), (1,2,11), (2,3,11), (0,10,12), (9,10,12), (0,11,12), (3,4,13), (4,5,13), (3,11,13), (11,12,13), (5,6,14), (5,13,14), (12,13,14), (6,7,15), (7,8,15), (8,9,15), (9,12,15), (6,14,15), (12,14,15)]
  | 83 => [(0,1,11), (1,2,11), (2,3,11), (0,10,12), (9,10,12), (0,11,12), (3,4,13), (3,11,13), (11,12,13), (4,5,14), (5,6,14), (6,7,14), (4,13,14), (12,13,14), (7,8,15), (8,9,15), (9,12,15), (7,14,15), (12,14,15)]
  | 84 => [(0,1,11), (1,2,11), (2,3,11), (0,10,12), (9,10,12), (0,11,12), (3,4,13), (3,11,13), (11,12,13), (6,7,14), (7,8,14), (8,9,14), (9,12,14), (12,13,14), (4,5,15), (5,6,15), (4,13,15), (6,14,15), (13,14,15)]
  | 85 => [(0,1,11), (1,2,11), (2,3,11), (0,10,12), (9,10,12), (0,11,12), (3,4,13), (3,11,13), (11,12,13), (7,8,14), (8,9,14), (9,12,14), (12,13,14), (4,5,15), (5,6,15), (6,7,15), (4,13,15), (7,14,15), (13,14,15)]
  | 86 => [(0,1,11), (1,2,11), (2,3,11), (0,10,12), (9,10,12), (0,11,12), (4,5,13), (5,6,13), (6,7,13), (11,12,13), (3,4,14), (3,11,14), (4,13,14), (11,13,14), (7,8,15), (8,9,15), (9,12,15), (7,13,15), (12,13,15)]
  | 87 => [(0,1,11), (1,2,11), (2,3,11), (0,10,12), (9,10,12), (0,11,12), (5,6,13), (6,7,13), (7,8,13), (11,12,13), (3,4,14), (4,5,14), (3,11,14), (5,13,14), (11,13,14), (8,9,15), (9,12,15), (8,13,15), (12,13,15)]
  | 88 => [(0,1,11), (1,2,11), (2,3,11), (0,10,12), (9,10,12), (0,11,12), (5,6,13), (6,7,13), (11,12,13), (3,4,14), (4,5,14), (3,11,14), (5,13,14), (11,13,14), (7,8,15), (8,9,15), (9,12,15), (7,13,15), (12,13,15)]
  | 89 => [(0,1,11), (1,2,11), (2,3,11), (0,10,12), (9,10,12), (0,11,12), (6,7,13), (7,8,13), (8,9,13), (9,12,13), (11,12,13), (3,4,14), (4,5,14), (3,11,14), (5,6,15), (6,13,15), (11,13,15), (5,14,15), (11,14,15)]
  | 91 => [(0,1,11), (1,2,11), (2,3,11), (0,10,12), (9,10,12), (0,11,12), (7,8,13), (8,9,13), (9,12,13), (11,12,13), (3,4,14), (4,5,14), (3,11,14), (5,6,15), (6,7,15), (7,13,15), (11,13,15), (5,14,15), (11,14,15)]
  | 123 => [(0,1,2), (0,2,12), (2,3,12), (3,4,12), (8,9,13), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (4,5,14), (5,6,14), (4,12,14), (12,13,14), (6,7,15), (7,8,15), (8,13,15), (6,14,15), (13,14,15)]
  | 126 => [(0,1,2), (0,2,12), (2,3,12), (3,4,12), (8,9,13), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (6,7,14), (7,8,14), (8,13,14), (12,13,14), (4,5,15), (5,6,15), (4,12,15), (6,14,15), (12,14,15)]
  | 128 => [(0,1,2), (0,2,12), (2,3,12), (3,4,12), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (4,5,14), (5,6,14), (6,7,14), (4,12,14), (12,13,14), (7,8,15), (8,9,15), (9,13,15), (7,14,15), (13,14,15)]
  | 129 => [(0,1,2), (0,2,12), (2,3,12), (3,4,12), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (4,5,14), (5,6,14), (4,12,14), (12,13,14), (6,7,15), (7,8,15), (8,9,15), (9,13,15), (6,14,15), (13,14,15)]
  | 130 => [(0,1,2), (0,2,12), (2,3,12), (3,4,12), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (6,7,14), (7,8,14), (8,9,14), (9,13,14), (12,13,14), (4,5,15), (5,6,15), (4,12,15), (6,14,15), (12,14,15)]
  | 131 => [(0,1,2), (0,2,12), (2,3,12), (3,4,12), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (7,8,14), (8,9,14), (9,13,14), (12,13,14), (4,5,15), (5,6,15), (6,7,15), (4,12,15), (7,14,15), (12,14,15)]
  | 132 => [(0,1,2), (0,2,12), (2,3,12), (3,4,12), (0,11,13), (10,11,13), (0,12,13), (4,5,14), (5,6,14), (6,7,14), (4,12,14), (12,13,14), (7,8,15), (8,9,15), (9,10,15), (10,13,15), (7,14,15), (13,14,15)]
  | 133 => [(0,1,2), (0,2,12), (2,3,12), (3,4,12), (0,11,13), (10,11,13), (0,12,13), (7,8,14), (8,9,14), (9,10,14), (10,13,14), (12,13,14), (4,5,15), (5,6,15), (6,7,15), (4,12,15), (7,14,15), (12,14,15)]
  | 138 => [(0,1,2), (0,2,12), (2,3,12), (8,9,13), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (3,4,14), (4,5,14), (5,6,14), (3,12,14), (12,13,14), (6,7,15), (7,8,15), (8,13,15), (6,14,15), (13,14,15)]
  | 139 => [(0,1,2), (0,2,12), (2,3,12), (8,9,13), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (3,4,14), (4,5,14), (3,12,14), (12,13,14), (5,6,15), (6,7,15), (7,8,15), (8,13,15), (5,14,15), (13,14,15)]
  | 140 => [(0,1,2), (0,2,12), (2,3,12), (8,9,13), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (5,6,14), (6,7,14), (7,8,14), (8,13,14), (12,13,14), (3,4,15), (4,5,15), (3,12,15), (5,14,15), (12,14,15)]
  | 141 => [(0,1,2), (0,2,12), (2,3,12), (8,9,13), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (6,7,14), (7,8,14), (8,13,14), (12,13,14), (3,4,15), (4,5,15), (5,6,15), (3,12,15), (6,14,15), (12,14,15)]
  | 142 => [(0,1,2), (0,2,12), (2,3,12), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (3,4,14), (4,5,14), (5,6,14), (3,12,14), (12,13,14), (6,7,15), (7,8,15), (8,9,15), (9,13,15), (6,14,15), (13,14,15)]
  | 143 => [(0,1,2), (0,2,12), (2,3,12), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (6,7,14), (7,8,14), (8,9,14), (9,13,14), (12,13,14), (3,4,15), (4,5,15), (5,6,15), (3,12,15), (6,14,15), (12,14,15)]
  | 151 => [(0,1,12), (1,2,12), (2,3,12), (3,4,12), (8,9,13), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (4,5,14), (5,6,14), (4,12,14), (12,13,14), (6,7,15), (7,8,15), (8,13,15), (6,14,15), (13,14,15)]
  | 158 => [(0,1,12), (1,2,12), (2,3,12), (3,4,12), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (4,5,14), (5,6,14), (6,7,14), (4,12,14), (12,13,14), (7,8,15), (8,9,15), (9,13,15), (7,14,15), (13,14,15)]
  | 159 => [(0,1,12), (1,2,12), (2,3,12), (3,4,12), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (4,5,14), (5,6,14), (4,12,14), (12,13,14), (6,7,15), (7,8,15), (8,9,15), (9,13,15), (6,14,15), (13,14,15)]
  | 160 => [(0,1,12), (1,2,12), (2,3,12), (3,4,12), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (6,7,14), (7,8,14), (8,9,14), (9,13,14), (12,13,14), (4,5,15), (5,6,15), (4,12,15), (6,14,15), (12,14,15)]
  | 161 => [(0,1,12), (1,2,12), (2,3,12), (3,4,12), (9,10,13), (0,11,13), (10,11,13), (0,12,13), (7,8,14), (8,9,14), (9,13,14), (12,13,14), (4,5,15), (5,6,15), (6,7,15), (4,12,15), (7,14,15), (12,14,15)]
  | 163 => [(0,1,12), (0,11,12), (1,2,12), (2,3,13), (2,12,13), (3,4,13), (4,5,13), (5,6,14), (5,13,14), (6,7,14), (7,8,14), (8,9,15), (8,14,15), (9,10,15), (10,11,15), (11,12,15), (12,13,15), (13,14,15)]
  | _ => []

theorem fanTarget40_binding :
    fanTargetFaces 40 = Classification.Input.caseFaces ⟨40, by decide⟩ ∧
    (if 40 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨40, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget43_binding :
    fanTargetFaces 43 = Classification.Input.caseFaces ⟨43, by decide⟩ ∧
    (if 43 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨43, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget46_binding :
    fanTargetFaces 46 = Classification.Input.caseFaces ⟨46, by decide⟩ ∧
    (if 46 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨46, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget48_binding :
    fanTargetFaces 48 = Classification.Input.caseFaces ⟨48, by decide⟩ ∧
    (if 48 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨48, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget55_binding :
    fanTargetFaces 55 = Classification.Input.caseFaces ⟨55, by decide⟩ ∧
    (if 55 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨55, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget60_binding :
    fanTargetFaces 60 = Classification.Input.caseFaces ⟨60, by decide⟩ ∧
    (if 60 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨60, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget64_binding :
    fanTargetFaces 64 = Classification.Input.caseFaces ⟨64, by decide⟩ ∧
    (if 64 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨64, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget66_binding :
    fanTargetFaces 66 = Classification.Input.caseFaces ⟨66, by decide⟩ ∧
    (if 66 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨66, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget80_binding :
    fanTargetFaces 80 = Classification.Input.caseFaces ⟨80, by decide⟩ ∧
    (if 80 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨80, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget81_binding :
    fanTargetFaces 81 = Classification.Input.caseFaces ⟨81, by decide⟩ ∧
    (if 81 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨81, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget82_binding :
    fanTargetFaces 82 = Classification.Input.caseFaces ⟨82, by decide⟩ ∧
    (if 82 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨82, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget83_binding :
    fanTargetFaces 83 = Classification.Input.caseFaces ⟨83, by decide⟩ ∧
    (if 83 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨83, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget84_binding :
    fanTargetFaces 84 = Classification.Input.caseFaces ⟨84, by decide⟩ ∧
    (if 84 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨84, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget85_binding :
    fanTargetFaces 85 = Classification.Input.caseFaces ⟨85, by decide⟩ ∧
    (if 85 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨85, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget86_binding :
    fanTargetFaces 86 = Classification.Input.caseFaces ⟨86, by decide⟩ ∧
    (if 86 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨86, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget87_binding :
    fanTargetFaces 87 = Classification.Input.caseFaces ⟨87, by decide⟩ ∧
    (if 87 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨87, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget88_binding :
    fanTargetFaces 88 = Classification.Input.caseFaces ⟨88, by decide⟩ ∧
    (if 88 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨88, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget89_binding :
    fanTargetFaces 89 = Classification.Input.caseFaces ⟨89, by decide⟩ ∧
    (if 89 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨89, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget91_binding :
    fanTargetFaces 91 = Classification.Input.caseFaces ⟨91, by decide⟩ ∧
    (if 91 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨91, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget123_binding :
    fanTargetFaces 123 = Classification.Input.caseFaces ⟨123, by decide⟩ ∧
    (if 123 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨123, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget126_binding :
    fanTargetFaces 126 = Classification.Input.caseFaces ⟨126, by decide⟩ ∧
    (if 126 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨126, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget128_binding :
    fanTargetFaces 128 = Classification.Input.caseFaces ⟨128, by decide⟩ ∧
    (if 128 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨128, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget129_binding :
    fanTargetFaces 129 = Classification.Input.caseFaces ⟨129, by decide⟩ ∧
    (if 129 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨129, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget130_binding :
    fanTargetFaces 130 = Classification.Input.caseFaces ⟨130, by decide⟩ ∧
    (if 130 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨130, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget131_binding :
    fanTargetFaces 131 = Classification.Input.caseFaces ⟨131, by decide⟩ ∧
    (if 131 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨131, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget132_binding :
    fanTargetFaces 132 = Classification.Input.caseFaces ⟨132, by decide⟩ ∧
    (if 132 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨132, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget133_binding :
    fanTargetFaces 133 = Classification.Input.caseFaces ⟨133, by decide⟩ ∧
    (if 133 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨133, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget138_binding :
    fanTargetFaces 138 = Classification.Input.caseFaces ⟨138, by decide⟩ ∧
    (if 138 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨138, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget139_binding :
    fanTargetFaces 139 = Classification.Input.caseFaces ⟨139, by decide⟩ ∧
    (if 139 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨139, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget140_binding :
    fanTargetFaces 140 = Classification.Input.caseFaces ⟨140, by decide⟩ ∧
    (if 140 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨140, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget141_binding :
    fanTargetFaces 141 = Classification.Input.caseFaces ⟨141, by decide⟩ ∧
    (if 141 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨141, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget142_binding :
    fanTargetFaces 142 = Classification.Input.caseFaces ⟨142, by decide⟩ ∧
    (if 142 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨142, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget143_binding :
    fanTargetFaces 143 = Classification.Input.caseFaces ⟨143, by decide⟩ ∧
    (if 143 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨143, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget151_binding :
    fanTargetFaces 151 = Classification.Input.caseFaces ⟨151, by decide⟩ ∧
    (if 151 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨151, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget158_binding :
    fanTargetFaces 158 = Classification.Input.caseFaces ⟨158, by decide⟩ ∧
    (if 158 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨158, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget159_binding :
    fanTargetFaces 159 = Classification.Input.caseFaces ⟨159, by decide⟩ ∧
    (if 159 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨159, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget160_binding :
    fanTargetFaces 160 = Classification.Input.caseFaces ⟨160, by decide⟩ ∧
    (if 160 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨160, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget161_binding :
    fanTargetFaces 161 = Classification.Input.caseFaces ⟨161, by decide⟩ ∧
    (if 161 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨161, by decide⟩ := by
  constructor <;> rfl

theorem fanTarget163_binding :
    fanTargetFaces 163 = Classification.Input.caseFaces ⟨163, by decide⟩ ∧
    (if 163 < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨163, by decide⟩ := by
  constructor <;> rfl

/-- Every table entry is definitionally the original Fin-176 case and
    retains its original boundary count. -/
theorem fanTarget_binding (n : ℕ) (h : n ∈ fanTargetIds) :
    ∃ hn : n < 176, fanTargetFaces n = Classification.Input.caseFaces ⟨n, hn⟩ ∧
      (if n < 93 then 11 else 12) = Classification.Input.caseBoundary ⟨n, hn⟩ := by
  simp only [fanTargetIds, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, fanTarget40_binding⟩
  · exact ⟨by decide, fanTarget43_binding⟩
  · exact ⟨by decide, fanTarget46_binding⟩
  · exact ⟨by decide, fanTarget48_binding⟩
  · exact ⟨by decide, fanTarget55_binding⟩
  · exact ⟨by decide, fanTarget60_binding⟩
  · exact ⟨by decide, fanTarget64_binding⟩
  · exact ⟨by decide, fanTarget66_binding⟩
  · exact ⟨by decide, fanTarget80_binding⟩
  · exact ⟨by decide, fanTarget81_binding⟩
  · exact ⟨by decide, fanTarget82_binding⟩
  · exact ⟨by decide, fanTarget83_binding⟩
  · exact ⟨by decide, fanTarget84_binding⟩
  · exact ⟨by decide, fanTarget85_binding⟩
  · exact ⟨by decide, fanTarget86_binding⟩
  · exact ⟨by decide, fanTarget87_binding⟩
  · exact ⟨by decide, fanTarget88_binding⟩
  · exact ⟨by decide, fanTarget89_binding⟩
  · exact ⟨by decide, fanTarget91_binding⟩
  · exact ⟨by decide, fanTarget123_binding⟩
  · exact ⟨by decide, fanTarget126_binding⟩
  · exact ⟨by decide, fanTarget128_binding⟩
  · exact ⟨by decide, fanTarget129_binding⟩
  · exact ⟨by decide, fanTarget130_binding⟩
  · exact ⟨by decide, fanTarget131_binding⟩
  · exact ⟨by decide, fanTarget132_binding⟩
  · exact ⟨by decide, fanTarget133_binding⟩
  · exact ⟨by decide, fanTarget138_binding⟩
  · exact ⟨by decide, fanTarget139_binding⟩
  · exact ⟨by decide, fanTarget140_binding⟩
  · exact ⟨by decide, fanTarget141_binding⟩
  · exact ⟨by decide, fanTarget142_binding⟩
  · exact ⟨by decide, fanTarget143_binding⟩
  · exact ⟨by decide, fanTarget151_binding⟩
  · exact ⟨by decide, fanTarget158_binding⟩
  · exact ⟨by decide, fanTarget159_binding⟩
  · exact ⟨by decide, fanTarget160_binding⟩
  · exact ⟨by decide, fanTarget161_binding⟩
  · exact ⟨by decide, fanTarget163_binding⟩

end DiskCovering.N16.Classification
