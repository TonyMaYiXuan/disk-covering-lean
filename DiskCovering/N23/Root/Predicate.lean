module

public import DiskCovering.N23.Root.Program

@[expose] public section

namespace DiskCovering.N23.Root

/-- The original four stationary equations, expressed by their shared DAG. -/
noncomputable abbrev equation : Vector → Vector := Program.equation

/-- The four-variable root is bound to the original rational box. -/
def IsRoot (z : Vector) : Prop := z ∈ RootBox ∧ equation z = 0

end DiskCovering.N23.Root
