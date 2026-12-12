module

public import DiskCovering.N14.Root.Definition
public import DiskCovering.Geometry.Basic.Rotation

@[expose] public section

namespace DiskCovering.N14.Root
open Geometry.Basic (length)

noncomputable section

/-- The chart variable is only an import adapter for the common radius r. -/
def chartVariable : ℝ := (1 - radius) / (1 + radius)

def coordinateValue (p : List ℚ) : ℝ := evaluate p chartVariable

/-- Source coordinates before normalization. Horizontal entries in root16 are
coefficients of sqrt(z); this interpretation restores actual Euclidean points. -/
def frameNodes : List Point :=
  let a := coordinateValue Input.a
  let b := coordinateValue Input.b
  let d := coordinateValue Input.d
  let inverseRadius := coordinateValue Input.inverseRadius
  let u := coordinateValue Input.u
  let v := coordinateValue Input.v
  let c := inverseRadius + 1
  let h := (c - a) / 2
  let w := Real.sqrt chartVariable
  [ (w * c, 1), (w * (u + a), v + 1 - b), (0, inverseRadius),
    (-w * (u + a), v + 1 - b), (-w * c, 1), (-w * c, -1),
    (-w * (u + a), -v - 1 + b), (0, -inverseRadius),
    (w * (u + a), -v - 1 + b), (w * c, -1),
    (w * c, 0), (w * (a + h), 1 + d), (w * u, v), (-w * u, v),
    (-w * (a + h), 1 + d), (-w * c, 0), (-w * (a + h), -1 - d),
    (-w * u, -v), (w * u, -v), (w * (a + h), -1 - d),
    (w * a, 0), (0, b), (-w * a, 0), (0, -b),
    (w * h, b + d), (w * a, 1), (-w * h, b + d), (-w * a, 1),
    (-w * h, -b - d), (-w * a, -1), (w * h, -b - d), (w * a, -1) ]

/-- The only frame has ten anchors, fourteen centers and eight witnesses. -/
theorem frameNodes_length : frameNodes.length = 32 := by rfl

/-- Normalize directly by r. Source center 0 is already on the horizontal
reflection axis used by the public coordinate policy. Positivity and the
identity r * inverseRadius = 1 belong to the root provider's proof. -/
def node (i : Fin 32) : Point :=
  let p := frameNodes[i.val]'(by rw [frameNodes_length]; exact i.isLt)
  (radius * p.1, radius * p.2)

def anchors (i : Fin 10) : Point := node ⟨i.val, by omega⟩
def faceWitness (i : Fin 8) : Point := node ⟨24 + i.val, by omega⟩

end
end DiskCovering.N14.Root
