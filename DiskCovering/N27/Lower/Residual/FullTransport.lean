module

public import DiskCovering.N27.Lower.Residual.PhysicalNetwork
public import DiskCovering.Energy.Graph.CyclicAngleTransport

@[expose] public section

/-! Full-geometry transport uses one map of each physical label and a
checked image for every rod, including zero-weight rods. -/
namespace DiskCovering.N27.Lower.Residual

structure FullTransport (source target : Geometry) where
  center : ℕ → ℕ
  anchor : ℕ → ℕ
  face : ℕ → ℕ
  rod : source.Rod → target.Rod

namespace FullTransport

def hub {source target : Geometry} (m : FullTransport source target) : Hub → Hub
  | .anchor i => .anchor (m.anchor i)
  | .face i => .face (m.face i)

def Valid {source target : Geometry} (m : FullTransport source target) : Prop :=
  ∀ e : source.Rod,
    (m.hub (source.rods.get e).1, m.center (source.rods.get e).2) =
      target.rods.get (m.rod e)

instance {source target : Geometry} (m : FullTransport source target) : Decidable m.Valid := by
  unfold Valid
  infer_instance

def check {source target : Geometry} (m : FullTransport source target) : Bool :=
  decide m.Valid

def placement {source target : Geometry} {n : ℕ}
    (m : FullTransport source target) (p : Placement n) : Placement n where
  centerMap := fun i => p.centerMap (m.center i)
  anchors := fun i => p.anchors (m.anchor i)
  faceWitness := fun i => p.faceWitness (m.face i)

def vertex {source target : Geometry} (m : FullTransport source target) :
    Hub ⊕ ℕ → Hub ⊕ ℕ
  | .inl h => .inl (m.hub h)
  | .inr i => .inr (m.center i)

theorem position {source target : Geometry} {n : ℕ}
    (m : FullTransport source target) (p : Placement n) (c : Fin n → Point)
    (v : Hub ⊕ ℕ) :
    (m.placement p).position c v = p.position c (m.vertex v) := by
  rcases v with (i | f) | i <;> rfl

/-- No center, anchor, or common face witness is chosen independently
when a source label occurs on a second rod. -/
theorem full {source target : Geometry} {n : ℕ}
    (m : FullTransport source target) (hm : m.check = true)
    (p : Placement n) (c : Fin n → Point) (r : ℝ)
    (hp : p.FullPremises target c r) :
    (m.placement p).FullPremises source c r := by
  have hb : m.Valid := of_decide_eq_true hm
  intro e
  have he := hb e
  have hh := hp (m.rod e)
  change sqDist (p.position c (.inl (target.rods.get (m.rod e)).1))
      (p.position c (.inr (target.rods.get (m.rod e)).2)) ≤ r^2 at hh
  rw [← he] at hh
  simpa only [DiskCovering.N27.Lower.Residual.Geometry.endpoints, position, vertex] using hh

end FullTransport

namespace Placement

def reflect (reverse : Bool) {n : ℕ} (p : Placement n) : Placement n where
  centerMap := p.centerMap
  anchors := fun i => Energy.Graph.Exact.CyclicAngleTransport.reflect reverse (p.anchors i)
  faceWitness := fun i => Energy.Graph.Exact.CyclicAngleTransport.reflect reverse (p.faceWitness i)

theorem reflect_position (reverse : Bool) {n : ℕ} (p : Placement n)
    (c : Fin n → Point) (v : Hub ⊕ ℕ) :
    (p.reflect reverse).position (fun i => Energy.Graph.Exact.CyclicAngleTransport.reflect reverse (c i)) v =
      Energy.Graph.Exact.CyclicAngleTransport.reflect reverse (p.position c v) := by
  rcases v with (i | f) | i <;> rfl

theorem reflect_full (reverse : Bool) {n : ℕ} (p : Placement n)
    (g : Geometry) (c : Fin n → Point) (r : ℝ)
    (hp : p.FullPremises g c r) :
    (p.reflect reverse).FullPremises g
      (fun i => Energy.Graph.Exact.CyclicAngleTransport.reflect reverse (c i)) r := by
  intro e
  rw [reflect_position, reflect_position, Energy.Graph.Exact.CyclicAngleTransport.sqDist_reflect]
  exact hp e

end Placement
end DiskCovering.N27.Lower.Residual
