module

public import DiskCovering.N27.Lower.Residual.PhysicalNetwork

@[expose] public section

/-! Stable role identities for the one physical placement.
The source sum tags and the common `OwnerFaceRod.Vertex` are interpreted by
the same point function. Consumers use these identities rather than unfold
the representation of `position`. No injectivity or face nondegeneracy is
required. Keeping this proof layer separate leaves pure source data and
their numerical checks independent of role simplification. -/
namespace DiskCovering.N27.Lower.Residual.Placement

variable {actualCount : ℕ} (p : Placement actualCount) (C : Fin actualCount → Point)

@[simp] theorem point_anchor (i : ℕ) : p.point C (.anchor i) = p.anchors i := rfl

@[simp] theorem point_center (i : ℕ) : p.point C (.center i) = C (p.centerMap i) := rfl

@[simp] theorem point_face (f : ℕ) : p.point C (.face f) = p.faceWitness f := rfl

/-- All original tags retain their physical role under the common vertex
adaptation, including a variable face/anchor tag. -/
theorem position_roles (v : Hub ⊕ ℕ) : p.position C v =
    match v with
    | .inl (.anchor i) => p.anchors i
    | .inl (.face f) => p.faceWitness f
    | .inr i => C (p.centerMap i) := by
  cases v with
  | inl hub => cases hub <;> rfl
  | inr i => rfl

@[simp] theorem position_anchor (i : ℕ) :
    p.position C (.inl (.anchor i)) = p.anchors i := rfl

@[simp] theorem position_face (f : ℕ) :
    p.position C (.inl (.face f)) = p.faceWitness f := rfl

@[simp] theorem position_center (i : ℕ) :
    p.position C (.inr i) = C (p.centerMap i) := rfl

end DiskCovering.N27.Lower.Residual.Placement
