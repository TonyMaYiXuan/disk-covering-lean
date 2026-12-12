module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactJointPaths
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourceRecipes
public import DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteExitBank

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.PhaseClosure.CompactJointPathMask
open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactJointPaths

def mask {n : Nat} (p : Packet n) : Nat :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourceRecipes.recipesMask (p.faces.toList.map faceRecipe)

def binding {n : Nat} (p : Packet n) : Bool :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding (mask p) p.target.edge

theorem owner_eq {n : Nat} (p : Packet n) (hB : n+1=16 ∨ n+1=17) :
    p.target.owner=fun i => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label i.val := by
  funext i
  have hi : i.val<27 := by rcases hB with hB | hB <;> have := i.isLt <;> omega
  apply Fin.ext
  simp only [CompactJointPaths.Packet.target,graph,label,dite_eq_left hi,DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label,Nat.mod_eq_of_lt hi]

def entry {n : Nat} (p : Packet n) (hB : n+1=16 ∨ n+1=17)
    (hc : p.check=true) (hb : binding p=true) : DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteExitBank.Entry n :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteExitBank.ofGraph p.target (mask p) (owner_eq p hB) hb (p.excluded hB hc)


end DiskCovering.N27.Lower.Residual.PhaseClosure.CompactJointPathMask
