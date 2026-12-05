module

public import DiskCovering.N24.Lower.Candidate.Network

@[expose] public section

namespace DiskCovering.N24.Candidate
open scoped BigOperators

def incoming (j : Fin 35) : Finset Rod := (![{60,61},
  {62,63},
  {64,65},
  {66,67},
  {68,69},
  {70,71},
  {72,73},
  {74,75},
  {76,77},
  {78,79},
  {80,81},
  {82,83},
  {84,85},
  {86,87},
  {88,89},
  {0,1,2},
  {3,4,5},
  {6,7,8},
  {9,10,11},
  {12,13,14},
  {15,16,17},
  {18,19,20},
  {21,22,23},
  {24,25,26},
  {27,28,29},
  {30,31,32},
  {33,34,35},
  {36,37,38},
  {39,40,41},
  {42,43,44},
  {45,46,47},
  {48,49,50},
  {51,52,53},
  {54,55,56},
  {57,58,59}] : Fin 35 → Finset Rod) j

theorem contact_sources (j : Fin 35) :
    (Finset.univ.filter (fun e : Rod => (edges e).1 = contactVertex j)) = incoming j := by
  revert j
  decide +kernel

theorem contact_targets (j : Fin 35) :
    (Finset.univ.filter (fun e : Rod => (edges e).2 = contactVertex j)) = ∅ := by
  revert j
  decide +kernel

theorem contact_divergence (F : Rod → Point) (j : Fin 35) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2) F (contactVertex j) =
      (∑ e ∈ incoming j, (F e).1, ∑ e ∈ incoming j, (F e).2) := by
  apply Prod.ext <;> simp only [divergence,scalarDivergence,← Finset.sum_filter,contact_sources,
    contact_targets,Finset.sum_empty,sub_zero]

end DiskCovering.N24.Candidate
