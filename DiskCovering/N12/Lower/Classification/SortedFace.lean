module

public import DiskCovering.N12.Lower.Classification.OrbitCheck

@[expose] public section

namespace DiskCovering.N12.Lower.Classification

theorem sortedFace_members (a b c v : ℕ) :
    v ∈ faceVertices (sortedFace a b c) ↔ v = a ∨ v = b ∨ v = c := by
  simp only [faceVertices,sortedFace,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem sortedFace_strict {a b c N : ℕ}
    (ha : a < N) (hb : b < N) (hc : c < N)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (sortedFace a b c).a < (sortedFace a b c).b ∧
    (sortedFace a b c).b < (sortedFace a b c).c ∧
    (sortedFace a b c).c < N := by
  simp only [sortedFace]
  omega

end DiskCovering.N12.Lower.Classification
