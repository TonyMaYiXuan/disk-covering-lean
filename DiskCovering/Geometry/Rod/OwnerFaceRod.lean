module

public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

/-! Physical endpoints of a rod identified by an owner or a face incidence.
The point associated with a face is fixed before inspecting any rod. -/

namespace DiskCovering.Geometry.Rod.OwnerFaceRod

inductive Vertex (Anchor Site Face : Type*) where
  | anchor : Anchor → Vertex Anchor Site Face
  | center : Site → Vertex Anchor Site Face
  | face : Face → Vertex Anchor Site Face
  deriving DecidableEq

def Incidence {Anchor Site Face : Type*} (owns : Anchor → Site → Prop)
    (member : Face → Site → Prop) :
    Vertex Anchor Site Face → Vertex Anchor Site Face → Prop
  | .anchor p, .center s | .center s, .anchor p => owns p s
  | .face f, .center s | .center s, .face f => member f s
  | _, _ => False

/-- Interpret every valid pair using one physical placement. The distance
can be ordinary or squared, with the same endpoint identities. -/
theorem bound {Anchor Site Face Point : Type*} {owns : Anchor → Site → Prop}
    {member : Face → Site → Prop} (place : Vertex Anchor Site Face → Point)
    (dist : Point → Point → ℝ) (swap : ∀ u v, dist u v = dist v u) {r : ℝ}
    (anchorBound : ∀ p s, owns p s → dist (place (.anchor p)) (place (.center s)) ≤ r)
    (faceBound : ∀ f s, member f s → dist (place (.face f)) (place (.center s)) ≤ r)
    {u v : Vertex Anchor Site Face} (h : Incidence owns member u v) :
    dist (place u) (place v) ≤ r := by
  cases u <;> cases v <;> simp only [Incidence] at h
  · exact anchorBound _ _ h
  · rw [swap]; exact anchorBound _ _ h
  · rw [swap]; exact faceBound _ _ h
  · exact faceBound _ _ h

end DiskCovering.Geometry.Rod.OwnerFaceRod
