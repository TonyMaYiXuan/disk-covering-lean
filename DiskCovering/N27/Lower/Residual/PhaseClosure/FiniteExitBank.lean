module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset

@[expose] public section

/-! A single typed bank of interpreted exits. Arrays carry the masks
consumed by the product checker; each proof is attached to that very mask.
No separate hand-maintained exit-label table is trusted. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteExitBank
open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

def target (n mask : Nat) : Target (n+1) 27 :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target (fun i => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label i.val) mask

structure Entry (n : Nat) where
  mask : Nat
  excluded : DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded (target n mask)

def masks {n : Nat} (bank : Array (Entry n)) : Array Nat := bank.map Entry.mask

theorem excluded {n : Nat} (bank : Array (Entry n)) (i : Fin (masks bank).size) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded (target n (masks bank)[i.val]) := by
  have hi : i.val < bank.size := by simpa only [masks,Array.size_map] using i.isLt
  have h : (masks bank)[i.val]=(bank[i.val]'hi).mask := by simp only [masks,Array.getElem_map]
  rw [h]
  intro R C hcount l actual outer reverse mapping realization
  exact (bank[i.val]'hi).excluded C hcount actual outer reverse mapping realization

/-- Full finite binding of an existing target to the shared mask format.
The owner map is kept exactly, and no source/path physical label changes. -/
def ofGraph {n : Nat} (g : Target (n+1) 27) (mask : Nat)
    (ho : g.owner=fun i => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label i.val)
    (hb : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding mask g.edge=true)
    (hg : DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded g) : Entry n := by
  refine ⟨mask,DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.mono ⟨ho,?_⟩ hg⟩
  intro a b hab
  exact (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding_sound hb a b).trans hab


end DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteExitBank
