module

public import DiskCovering.N27.Lower.Residual.PhysicalNetwork

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.OrdinaryRodTable

abbrev Table (g : Geometry) := {a : Array (Hub × Nat) // a=g.rods.toArray}

@[noinline] def materialize (g : Geometry) : Table g := ⟨g.rods.toArray,rfl⟩

def arm {g : Geometry} (t : Table g) (e : g.Rod) : Hub × Nat :=
  t.val[e.val]'(by rw [t.property,List.size_toArray]; exact e.isLt)

theorem arm_eq {g : Geometry} (t : Table g) (e : g.Rod) : arm t e=g.rods.get e := by
  obtain ⟨a,h⟩ := t
  subst a
  simp [arm,List.get_eq_getElem]

def ends {g : Geometry} (t : Table g) (e : g.Rod) : (Hub ⊕ Nat) × (Hub ⊕ Nat) :=
  let a := arm t e
  (.inl a.1,.inr a.2)

theorem ends_eq {g : Geometry} (t : Table g) (e : g.Rod) : ends t e=g.endpoints e := by
  simp only [ends,arm_eq,DiskCovering.N27.Lower.Residual.Geometry.endpoints]

end DiskCovering.N27.Lower.Residual.OrdinaryRodTable
