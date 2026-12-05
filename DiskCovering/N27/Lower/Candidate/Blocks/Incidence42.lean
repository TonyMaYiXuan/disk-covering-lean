module

public import DiskCovering.N27.Lower.Candidate.Network
meta import DiskCovering.N27.Lower.Candidate.Network

@[expose] public section

namespace DiskCovering.N27.Candidate.PhysicalIncidence

open scoped BigOperators

theorem from42 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 0) : Vertex)) = ({(Sum.inr (0, 0) : Rod), (Sum.inr (0, 1) : Rod), (Sum.inr (0, 2) : Rod)} : Finset Rod) := by native_decide
theorem to42 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 0) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at42 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 0) : Vertex) =
    (f (Sum.inr (0, 0) : Rod) + f (Sum.inr (0, 1) : Rod) + f (Sum.inr (0, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 0) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 0) : Vertex))).sum f = _

  rw [from42, to42]
  simp ; ring

theorem from43 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 1) : Vertex)) = ({(Sum.inr (1, 0) : Rod), (Sum.inr (1, 1) : Rod), (Sum.inr (1, 2) : Rod)} : Finset Rod) := by native_decide
theorem to43 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 1) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at43 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 1) : Vertex) =
    (f (Sum.inr (1, 0) : Rod) + f (Sum.inr (1, 1) : Rod) + f (Sum.inr (1, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 1) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 1) : Vertex))).sum f = _

  rw [from43, to43]
  simp ; ring

theorem from44 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 2) : Vertex)) = ({(Sum.inr (2, 0) : Rod), (Sum.inr (2, 1) : Rod), (Sum.inr (2, 2) : Rod)} : Finset Rod) := by native_decide
theorem to44 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 2) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at44 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 2) : Vertex) =
    (f (Sum.inr (2, 0) : Rod) + f (Sum.inr (2, 1) : Rod) + f (Sum.inr (2, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 2) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 2) : Vertex))).sum f = _

  rw [from44, to44]
  simp ; ring

theorem from45 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 3) : Vertex)) = ({(Sum.inr (3, 0) : Rod), (Sum.inr (3, 1) : Rod), (Sum.inr (3, 2) : Rod)} : Finset Rod) := by native_decide
theorem to45 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 3) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at45 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 3) : Vertex) =
    (f (Sum.inr (3, 0) : Rod) + f (Sum.inr (3, 1) : Rod) + f (Sum.inr (3, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 3) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 3) : Vertex))).sum f = _

  rw [from45, to45]
  simp ; ring

theorem from46 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 4) : Vertex)) = ({(Sum.inr (4, 0) : Rod), (Sum.inr (4, 1) : Rod), (Sum.inr (4, 2) : Rod)} : Finset Rod) := by native_decide
theorem to46 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 4) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at46 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 4) : Vertex) =
    (f (Sum.inr (4, 0) : Rod) + f (Sum.inr (4, 1) : Rod) + f (Sum.inr (4, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 4) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 4) : Vertex))).sum f = _

  rw [from46, to46]
  simp ; ring

theorem from47 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 5) : Vertex)) = ({(Sum.inr (5, 0) : Rod), (Sum.inr (5, 1) : Rod), (Sum.inr (5, 2) : Rod)} : Finset Rod) := by native_decide
theorem to47 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 5) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at47 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 5) : Vertex) =
    (f (Sum.inr (5, 0) : Rod) + f (Sum.inr (5, 1) : Rod) + f (Sum.inr (5, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 5) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 5) : Vertex))).sum f = _

  rw [from47, to47]
  simp ; ring

theorem from48 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 6) : Vertex)) = ({(Sum.inr (6, 0) : Rod), (Sum.inr (6, 1) : Rod), (Sum.inr (6, 2) : Rod)} : Finset Rod) := by native_decide
theorem to48 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 6) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at48 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 6) : Vertex) =
    (f (Sum.inr (6, 0) : Rod) + f (Sum.inr (6, 1) : Rod) + f (Sum.inr (6, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 6) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 6) : Vertex))).sum f = _

  rw [from48, to48]
  simp ; ring

end DiskCovering.N27.Candidate.PhysicalIncidence
