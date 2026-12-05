module

public import DiskCovering.N27.Lower.Candidate.Network
meta import DiskCovering.N27.Lower.Candidate.Network

@[expose] public section

namespace DiskCovering.N27.Candidate.PhysicalIncidence

open scoped BigOperators

theorem from0 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 0 : Vertex)) = ({(Sum.inl (0, 0) : Rod), (Sum.inl (0, 1) : Rod)} : Finset Rod) := by native_decide
theorem to0 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 0 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at0 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 0 : Vertex) =
    (f (Sum.inl (0, 0) : Rod) + f (Sum.inl (0, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 0 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 0 : Vertex))).sum f = _

  rw [from0, to0]
  simp

theorem from1 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 1 : Vertex)) = ({(Sum.inl (1, 0) : Rod), (Sum.inl (1, 1) : Rod)} : Finset Rod) := by native_decide
theorem to1 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 1 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at1 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 1 : Vertex) =
    (f (Sum.inl (1, 0) : Rod) + f (Sum.inl (1, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 1 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 1 : Vertex))).sum f = _

  rw [from1, to1]
  simp

theorem from2 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 2 : Vertex)) = ({(Sum.inl (2, 0) : Rod), (Sum.inl (2, 1) : Rod)} : Finset Rod) := by native_decide
theorem to2 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 2 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at2 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 2 : Vertex) =
    (f (Sum.inl (2, 0) : Rod) + f (Sum.inl (2, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 2 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 2 : Vertex))).sum f = _

  rw [from2, to2]
  simp

theorem from3 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 3 : Vertex)) = ({(Sum.inl (3, 0) : Rod), (Sum.inl (3, 1) : Rod)} : Finset Rod) := by native_decide
theorem to3 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 3 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at3 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 3 : Vertex) =
    (f (Sum.inl (3, 0) : Rod) + f (Sum.inl (3, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 3 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 3 : Vertex))).sum f = _

  rw [from3, to3]
  simp

theorem from4 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 4 : Vertex)) = ({(Sum.inl (4, 0) : Rod), (Sum.inl (4, 1) : Rod)} : Finset Rod) := by native_decide
theorem to4 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 4 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at4 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 4 : Vertex) =
    (f (Sum.inl (4, 0) : Rod) + f (Sum.inl (4, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 4 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 4 : Vertex))).sum f = _

  rw [from4, to4]
  simp

theorem from5 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 5 : Vertex)) = ({(Sum.inl (5, 0) : Rod), (Sum.inl (5, 1) : Rod)} : Finset Rod) := by native_decide
theorem to5 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 5 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at5 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 5 : Vertex) =
    (f (Sum.inl (5, 0) : Rod) + f (Sum.inl (5, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 5 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 5 : Vertex))).sum f = _

  rw [from5, to5]
  simp

theorem from6 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 6 : Vertex)) = ({(Sum.inl (6, 0) : Rod), (Sum.inl (6, 1) : Rod)} : Finset Rod) := by native_decide
theorem to6 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 6 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at6 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 6 : Vertex) =
    (f (Sum.inl (6, 0) : Rod) + f (Sum.inl (6, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 6 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 6 : Vertex))).sum f = _

  rw [from6, to6]
  simp

end DiskCovering.N27.Candidate.PhysicalIncidence
