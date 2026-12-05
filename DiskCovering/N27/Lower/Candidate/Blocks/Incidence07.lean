module

public import DiskCovering.N27.Lower.Candidate.Network
meta import DiskCovering.N27.Lower.Candidate.Network

@[expose] public section

namespace DiskCovering.N27.Candidate.PhysicalIncidence

open scoped BigOperators

theorem from7 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 7 : Vertex)) = ({(Sum.inl (7, 0) : Rod), (Sum.inl (7, 1) : Rod)} : Finset Rod) := by native_decide
theorem to7 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 7 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at7 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 7 : Vertex) =
    (f (Sum.inl (7, 0) : Rod) + f (Sum.inl (7, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 7 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 7 : Vertex))).sum f = _

  rw [from7, to7]
  simp

theorem from8 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 8 : Vertex)) = ({(Sum.inl (8, 0) : Rod), (Sum.inl (8, 1) : Rod)} : Finset Rod) := by native_decide
theorem to8 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 8 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at8 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 8 : Vertex) =
    (f (Sum.inl (8, 0) : Rod) + f (Sum.inl (8, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 8 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 8 : Vertex))).sum f = _

  rw [from8, to8]
  simp

theorem from9 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 9 : Vertex)) = ({(Sum.inl (9, 0) : Rod), (Sum.inl (9, 1) : Rod)} : Finset Rod) := by native_decide
theorem to9 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 9 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at9 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 9 : Vertex) =
    (f (Sum.inl (9, 0) : Rod) + f (Sum.inl (9, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 9 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 9 : Vertex))).sum f = _

  rw [from9, to9]
  simp

theorem from10 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 10 : Vertex)) = ({(Sum.inl (10, 0) : Rod), (Sum.inl (10, 1) : Rod)} : Finset Rod) := by native_decide
theorem to10 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 10 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at10 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 10 : Vertex) =
    (f (Sum.inl (10, 0) : Rod) + f (Sum.inl (10, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 10 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 10 : Vertex))).sum f = _

  rw [from10, to10]
  simp

theorem from11 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 11 : Vertex)) = ({(Sum.inl (11, 0) : Rod), (Sum.inl (11, 1) : Rod)} : Finset Rod) := by native_decide
theorem to11 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 11 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at11 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 11 : Vertex) =
    (f (Sum.inl (11, 0) : Rod) + f (Sum.inl (11, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 11 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 11 : Vertex))).sum f = _

  rw [from11, to11]
  simp

theorem from12 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 12 : Vertex)) = ({(Sum.inl (12, 0) : Rod), (Sum.inl (12, 1) : Rod)} : Finset Rod) := by native_decide
theorem to12 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 12 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at12 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 12 : Vertex) =
    (f (Sum.inl (12, 0) : Rod) + f (Sum.inl (12, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 12 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 12 : Vertex))).sum f = _

  rw [from12, to12]
  simp

theorem from13 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 13 : Vertex)) = ({(Sum.inl (13, 0) : Rod), (Sum.inl (13, 1) : Rod)} : Finset Rod) := by native_decide
theorem to13 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 13 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at13 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 13 : Vertex) =
    (f (Sum.inl (13, 0) : Rod) + f (Sum.inl (13, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 13 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 13 : Vertex))).sum f = _

  rw [from13, to13]
  simp

end DiskCovering.N27.Candidate.PhysicalIncidence
