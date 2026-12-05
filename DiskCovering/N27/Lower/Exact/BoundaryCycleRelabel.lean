module

public import DiskCovering.Certificate.Interval.CyclicAngleTransport

@[expose] public section

/-! A change of coordinates on two finite cycles.  This transport carries
only finite permutations and their exact cyclic/angle identities.  It has
no graph-classification, face-existence, or energy premise.  Concrete uses
construct its identities by checking their literal dihedral formulas. -/
namespace DiskCovering.Exact

structure BoundaryCycleRelabel (b k : ℕ) where
  owner : Fin b ≃ Fin b
  shell : Fin k ≃ Fin k
  edge : Fin k ≃ Fin k
  frame : CyclicAngleTransport.Data b
  frame_valid : frame.Valid
  owner_edge : ∀ i,
    (owner i=frame.anchor i ∧
      owner (finRotate b i)=finRotate b (frame.anchor i)) ∨
    (owner i=finRotate b (frame.anchor i) ∧
      owner (finRotate b i)=frame.anchor i)
  shell_edge : ∀ j,
    (shell j=edge j ∧ shell (finRotate k j)=finRotate k (edge j)) ∨
    (shell j=finRotate k (edge j) ∧ shell (finRotate k j)=edge j)

end DiskCovering.Exact
