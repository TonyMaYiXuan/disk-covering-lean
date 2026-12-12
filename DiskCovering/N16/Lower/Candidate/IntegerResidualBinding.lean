module

public import DiskCovering.N16.Lower.Candidate.IntegerCertificate
meta import DiskCovering.N16.Lower.Candidate.IntegerCertificate
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.Exact.Matrix.FiniteMatrixCertificate
meta import DiskCovering.Exact.Matrix.FiniteMatrixCertificate

@[expose] public section

namespace DiskCovering.N16.Lower.Candidate
namespace IntegerResidualBinding

open scoped BigOperators
open DiskCovering.N16.Lower.Candidate.IntegerCertificate
open Exact.Matrix.FiniteMatrixCertificate

private def rtEdges := compiledBody% DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.edges
private def rtWeights := compiledBody% DiskCovering.N16.Lower.Candidate.IntegerInput.weights
private def rtInverse := compiledBody% DiskCovering.N16.Lower.Candidate.IntegerInput.inverse
private def rtResidual := compiledBody% DiskCovering.N16.Lower.Candidate.IntegerResidualInput.inverseResidual

private def rtActual : ScaledCertificate where
  order := DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.centerOrder
  faces := DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.activeFaces
  edges := rtEdges
  weights := rtWeights
  target := DiskCovering.N16.Lower.Candidate.IntegerInput.target
  inverse := rtInverse
  response := DiskCovering.N16.Lower.Candidate.IntegerInput.response

private def freeLaplacianArray : Array (Array Int) :=
  Array.ofFn (n := 26) fun i =>
    Array.ofFn (n := 26) fun j =>
      freeLaplacian rtActual i j

private theorem array_ofFn_get! {α : Type} [Inhabited α] {n : Nat}
    (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  have hi : i.val < (Array.ofFn f).size := by
    rw [Array.size_ofFn]
    exact i.isLt
  rw [getElem!_pos (Array.ofFn f) i.val hi]
  exact Array.getElem_ofFn hi

private theorem freeLaplacianArray_get (i j : Fin 26) :
    (freeLaplacianArray[i.val]!)[j.val]! = freeLaplacian actual i j := by
  have h1 := array_ofFn_get!
    (fun r : Fin 26 => Array.ofFn (n := 26) (fun c => freeLaplacian rtActual r c)) i
  have h2 := array_ofFn_get! (fun c : Fin 26 => freeLaplacian rtActual i c) j
  change ((Array.ofFn (n := 26) fun r =>
    Array.ofFn (n := 26) fun c => freeLaplacian rtActual r c)[i.val]!)[j.val]! = _
  rw [h1, h2]
  rfl

private def residualBindingCheck : Bool :=
  let lap := freeLaplacianArray
  allFin (fun p : Fin 26 × Fin 26 =>
    decide (rtResidual p.1 p.2 =
      (∑ k : Fin 26, rtInverse p.1 k * (lap[k.val]!)[p.2.val]!) -
        if p.1 == p.2 then scaleInt * scaleInt else 0))

private theorem residualBindingCheck_true : residualBindingCheck = true := by
  native_decide

theorem residual_binding :
    ∀ i j : Fin 26,
      inverseResidual i j = inverseResidualComputed actual i j := by
  have h := (allFin_eq_true_iff
    (P := fun p : Fin 26 × Fin 26 =>
      rtResidual p.1 p.2 =
        (∑ k : Fin 26, rtInverse p.1 k * (freeLaplacianArray[k.val]!)[p.2.val]!) -
          if p.1 == p.2 then scaleInt * scaleInt else 0)).mp
    (by simpa [residualBindingCheck] using residualBindingCheck_true)
  intro i j
  have hij := h (i, j)
  dsimp only at hij
  have hsum :
      (∑ k : Fin 26, rtInverse i k * (freeLaplacianArray[k.val]!)[j.val]!) =
        ∑ k : Fin 26, actual.inverse i k * freeLaplacian actual k j := by
    apply Finset.sum_congr rfl
    intro k _
    rw [freeLaplacianArray_get k j]
    rfl
  rw [hsum] at hij
  exact hij

end IntegerResidualBinding
end DiskCovering.N16.Lower.Candidate
