module

public import DiskCovering.Geometry.Rod.OwnerFaceRod
public import DiskCovering.N21.Lower.Classification.PhysicalRodTransport
public import DiskCovering.N21.Lower.Classification.AnchorTransport

@[expose] public section

/-! The finite source layout records original vertices, face slots, rods
and anchors. The incidence check is consumed by CyclicOwnerFaceNetwork,
which gives the corresponding distance bounds in the actual cover. -/

namespace DiskCovering.N21.Lower.Classification.OwnerFaceNetwork

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped BigOperators

abbrev Vertex (a c f : ℕ) := Geometry.Rod.OwnerFaceRod.Vertex (Fin a) (Fin (c + a)) (Fin f)

/-- Center indices below `c` are actual inner labels.  The following `a`
indices are the actual boundary owners in their responsibility-arc order. -/
structure Data (a c f v e : ℕ) where
  vertex : Fin v → Vertex a c f
  faceSite : Fin f → Fin 3 → Fin (c + a)
  rods : Fin e → Fin v × Fin v
  anchor : Fin a → Fin v

def anchorOwner {a c : ℕ} (p : Fin a) (s : Fin (c + a)) : Prop :=
  c ≤ s.val ∧ (p.val = s.val - c ∨ p.val = (s.val - c + 1) % a)

def rodIncidence {a c f v e : ℕ} (d : Data a c f v e) :
    Vertex a c f → Vertex a c f → Prop :=
  Geometry.Rod.OwnerFaceRod.Incidence anchorOwner (fun q s => ∃ h, d.faceSite q h = s)

instance {a c f v e : ℕ} (d : Data a c f v e)
    (u w : Vertex a c f) : Decidable (rodIncidence d u w) := by
  cases u <;> cases w <;> dsimp [rodIncidence, Geometry.Rod.OwnerFaceRod.Incidence, anchorOwner] <;> infer_instance

def check {a c f v e : ℕ} (d : Data a c f v e) : Bool :=
  decide ((∀ i, d.vertex (d.anchor i) = .anchor i) ∧
    ∀ k, rodIncidence d (d.vertex (d.rods k).1) (d.vertex (d.rods k).2))

end DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
