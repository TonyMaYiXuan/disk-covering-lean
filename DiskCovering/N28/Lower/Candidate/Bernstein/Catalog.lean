module

public import DiskCovering.N28.Lower.Candidate.Bernstein.Blocks.Block000
public import DiskCovering.N28.Lower.Candidate.Bernstein.Blocks.Block001
public import DiskCovering.N28.Lower.Candidate.Bernstein.Blocks.Block002
public import DiskCovering.N28.Lower.Candidate.Bernstein.Blocks.Block003
public import DiskCovering.N28.Lower.Candidate.Bernstein.Blocks.Block004
public import DiskCovering.N28.Lower.Candidate.Bernstein.Blocks.Block005
public import DiskCovering.N28.Lower.Candidate.Bernstein.Blocks.Block006
public import DiskCovering.N28.Lower.Candidate.Bernstein.Blocks.Block007
public import DiskCovering.N28.Lower.Candidate.Bernstein.Blocks.Block008

@[expose] public section

namespace DiskCovering.N28.Lower.Candidate.Bernstein
open scoped BigOperators

-- Generated block width: 16
def keyLists : List (List Key) := [Blocks.Block000.keys, Blocks.Block001.keys, Blocks.Block002.keys, Blocks.Block003.keys, Blocks.Block004.keys, Blocks.Block005.keys, Blocks.Block006.keys, Blocks.Block007.keys, Blocks.Block008.keys]

private theorem covers_sorted : ∀ i j : Fin 16, i ≤ j → (i,j) ∈ keyLists.flatten := by
  decide +kernel

private theorem blocks_sound :
    keyLists.Forall (fun ks => ∀ k ∈ ks, ∀ v : Fin 15 → ℝ,
      0 ≤ DiskCovering.Energy.Graph.RationalGramRemainder.scalarQuad (shiftedForm actualModes k) v) := by
  simp only [keyLists, List.forall_cons]
  exact ⟨Blocks.Block000.sound, Blocks.Block001.sound, Blocks.Block002.sound, Blocks.Block003.sound, Blocks.Block004.sound, Blocks.Block005.sound, Blocks.Block006.sound, Blocks.Block007.sound, Blocks.Block008.sound, True.intro⟩

/-- Every degree-two simplex multiindex has its own recomputed coefficient matrix. -/
theorem all_coefficients (i j : Fin 16) (hij : i ≤ j) (v : Fin 15 → ℝ) :
    (10^25 : ℝ) * (∑ t, v t ^ 2) ≤
      DiskCovering.Energy.Graph.RationalGramRemainder.scalarQuad (coefficient actualModes (i,j)) v := by
  obtain ⟨ks, hks, hk⟩ := List.mem_flatten.mp (covers_sorted i j hij)
  exact coefficient_margin actualModes (i,j) v
    ((List.forall_iff_forall_mem.mp blocks_sound) ks hks (i,j) hk v)

end DiskCovering.N28.Lower.Candidate.Bernstein
