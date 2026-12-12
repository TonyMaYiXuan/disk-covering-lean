module

public import DiskCovering.N24.Lower.Candidate.Network

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open Energy.Graph (divergence scalarDivergence)
open scoped BigOperators

def incoming (j : Fin 35) : Finset Rod := ((
  _root_.Matrix.vecCons ({60,61}) <|
  _root_.Matrix.vecCons ({62,63}) <|
  _root_.Matrix.vecCons ({64,65}) <|
  _root_.Matrix.vecCons ({66,67}) <|
  _root_.Matrix.vecCons ({68,69}) <|
  _root_.Matrix.vecCons ({70,71}) <|
  _root_.Matrix.vecCons ({72,73}) <|
  _root_.Matrix.vecCons ({74,75}) <|
  _root_.Matrix.vecCons ({76,77}) <|
  _root_.Matrix.vecCons ({78,79}) <|
  _root_.Matrix.vecCons ({80,81}) <|
  _root_.Matrix.vecCons ({82,83}) <|
  _root_.Matrix.vecCons ({84,85}) <|
  _root_.Matrix.vecCons ({86,87}) <|
  _root_.Matrix.vecCons ({88,89}) <|
  _root_.Matrix.vecCons ({0,1,2}) <|
  _root_.Matrix.vecCons ({3,4,5}) <|
  _root_.Matrix.vecCons ({6,7,8}) <|
  _root_.Matrix.vecCons ({9,10,11}) <|
  _root_.Matrix.vecCons ({12,13,14}) <|
  _root_.Matrix.vecCons ({15,16,17}) <|
  _root_.Matrix.vecCons ({18,19,20}) <|
  _root_.Matrix.vecCons ({21,22,23}) <|
  _root_.Matrix.vecCons ({24,25,26}) <|
  _root_.Matrix.vecCons ({27,28,29}) <|
  _root_.Matrix.vecCons ({30,31,32}) <|
  _root_.Matrix.vecCons ({33,34,35}) <|
  _root_.Matrix.vecCons ({36,37,38}) <|
  _root_.Matrix.vecCons ({39,40,41}) <|
  _root_.Matrix.vecCons ({42,43,44}) <|
  _root_.Matrix.vecCons ({45,46,47}) <|
  _root_.Matrix.vecCons ({48,49,50}) <|
  _root_.Matrix.vecCons ({51,52,53}) <|
  _root_.Matrix.vecCons ({54,55,56}) <|
  _root_.Matrix.vecCons ({57,58,59}) <|
  _root_.Matrix.vecEmpty) : Fin 35 → Finset Rod) j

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

end DiskCovering.N24.Lower.Candidate
