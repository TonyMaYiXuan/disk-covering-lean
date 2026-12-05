module

public import DiskCovering.N26.Lower.Candidate.StationaryLiftSection

@[expose] public section

namespace DiskCovering.N26.Candidate.StationaryLift

def seedPair : Fin 16 → Fin 4 :=
  ![0,0,1,2,3,3,2,1,0,0,1,2,3,3,2,1]
def movePair : Fin 16 → Fin 4 :=
  ![0,1,0,0,0,2,2,2,2,3,3,3,3,1,1,1]
def slotPair : Fin 16 → Fin 2 → Fin 2 :=
  ![![0,1],![0,1],![0,1],![0,1],![0,1],![1,0],![1,0],![1,0],![1,0],![0,1],![0,1],![0,1],![0,1],![1,0],![1,0],![1,0]]
def seedTri : Fin 20 → Fin 5 :=
  ![0,1,2,3,2,3,0,1,0,1,2,3,2,3,0,1,4,4,4,4]
def moveTri : Fin 20 → Fin 4 :=
  ![0,0,0,0,2,2,2,2,3,3,3,3,1,1,1,1,0,2,3,1]
def slotTri : Fin 20 → Fin 3 → Fin 3 :=
  ![![0,1,2],![0,1,2],![0,1,2],![0,1,2],![1,0,2],![0,2,1],![1,0,2],![0,2,1],![0,1,2],![0,1,2],![0,1,2],![0,1,2],![1,0,2],![0,2,1],![1,0,2],![0,1,2],![0,1,2],![1,0,2],![0,1,2],![1,0,2]]

theorem p_sites : ∀ j k, ownersOfPair j k = Upper.perm (movePair j)
    (ownersOfPair (basePair (seedPair j)) (slotPair j k)) := by decide +kernel

theorem p_anchor : ∀ j, anchorOfPair j =
    Upper.anchorPerm (movePair j) (anchorOfPair (basePair (seedPair j))) := by decide +kernel

theorem t_sites : ∀ j k, ownersOfTriple j k = Upper.perm (moveTri j)
    (ownersOfTriple (baseTriple (seedTri j)) (slotTri j k)) := by decide +kernel

theorem p_inj : ∀ j, Function.Injective (slotPair j) := by decide +kernel
theorem t_inj : ∀ j, Function.Injective (slotTri j) := by decide +kernel

noncomputable def pEquiv (j : Fin 16) : Fin 2 ≃ Fin 2 :=
  Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp (p_inj j))
noncomputable def tEquiv (j : Interior) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp (t_inj j))

end DiskCovering.N26.Candidate.StationaryLift
