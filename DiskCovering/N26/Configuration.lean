module

public import DiskCovering.N26.Root.System

@[expose] public section

namespace DiskCovering.N26

noncomputable section

def reflectX (p : Point) : Point := (p.1,-p.2)
def reflectY (p : Point) : Point := (-p.1,p.2)
def antipode (p : Point) : Point := (-p.1,-p.2)

def centersAt (x : Root.Variables) : Fin 26 → Point :=
  let q := Root.quarter x
  ![q.c0,q.c1,q.c2,q.c3,q.c4,reflectY q.c3,reflectY q.c2,reflectY q.c1,
    reflectY q.c0,antipode q.c1,antipode q.c2,antipode q.c3,reflectX q.c4,
    reflectX q.c3,reflectX q.c2,reflectX q.c1,q.c16,q.c17,q.c18,reflectY q.c17,
    reflectY q.c16,antipode q.c17,reflectX q.c18,reflectX q.c17,q.c24,reflectY q.c24]

def anchorsAt (x : Root.Variables) : Fin 16 → Point :=
  let q := Root.quarter x
  ![q.q0,q.q1,q.q2,q.q3,reflectY q.q3,reflectY q.q2,reflectY q.q1,reflectY q.q0,
    antipode q.q0,antipode q.q1,antipode q.q2,antipode q.q3,
    reflectX q.q3,reflectX q.q2,reflectX q.q1,reflectX q.q0]

def radius : ℝ := Real.sqrt (Root.coordinates 2)
def configuration : Fin 26 → Point := centersAt Root.coordinates

/-- The 26 centers of the optimal covering. -/
abbrev centers : Fin 26 → Point := configuration

def anchors : Fin 16 → Point := anchorsAt Root.coordinates

theorem radius_nonneg : 0 ≤ radius := Real.sqrt_nonneg _

theorem radius_eq_at_unique_root {x : Root.Variables} (hx : Root.IsRoot x)
    (hu : ∀ y, Root.IsRoot y → y = x) : radius = Real.sqrt (x 2) := by
  rw [radius,Root.coordinates_eq_of_unique hx hu]

theorem configuration_eq_at_unique_root {x : Root.Variables} (hx : Root.IsRoot x)
    (hu : ∀ y, Root.IsRoot y → y = x) : configuration = centersAt x := by
  rw [configuration,Root.coordinates_eq_of_unique hx hu]

end
end DiskCovering.N26
