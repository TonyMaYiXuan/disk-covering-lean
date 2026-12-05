module

public import DiskCovering.N27.Lower.Candidate.Network
meta import DiskCovering.N27.Lower.Candidate.Network

@[expose] public section

namespace DiskCovering.N27.Candidate.PhysicalIncidence

open scoped BigOperators

theorem from21 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 6) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to21 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 6) : Vertex)) = ({(Sum.inl (5, 1) : Rod), (Sum.inl (6, 0) : Rod), (Sum.inr (7, 0) : Rod), (Sum.inr (8, 0) : Rod)} : Finset Rod) := by native_decide

theorem at21 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 6) : Vertex) =
    (0) - (f (Sum.inl (5, 1) : Rod) + f (Sum.inl (6, 0) : Rod) + f (Sum.inr (7, 0) : Rod) + f (Sum.inr (8, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 6) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 6) : Vertex))).sum f = _

  rw [from21, to21]
  simp ; ring

theorem from22 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 7) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to22 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 7) : Vertex)) = ({(Sum.inl (6, 1) : Rod), (Sum.inl (7, 0) : Rod), (Sum.inr (7, 1) : Rod)} : Finset Rod) := by native_decide

theorem at22 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 7) : Vertex) =
    (0) - (f (Sum.inl (6, 1) : Rod) + f (Sum.inl (7, 0) : Rod) + f (Sum.inr (7, 1) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 7) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 7) : Vertex))).sum f = _

  rw [from22, to22]
  simp ; ring

theorem from23 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 8) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to23 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 8) : Vertex)) = ({(Sum.inl (7, 1) : Rod), (Sum.inl (8, 0) : Rod), (Sum.inr (9, 0) : Rod)} : Finset Rod) := by native_decide

theorem at23 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 8) : Vertex) =
    (0) - (f (Sum.inl (7, 1) : Rod) + f (Sum.inl (8, 0) : Rod) + f (Sum.inr (9, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 8) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 8) : Vertex))).sum f = _

  rw [from23, to23]
  simp ; ring

theorem from24 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 9) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to24 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 9) : Vertex)) = ({(Sum.inl (8, 1) : Rod), (Sum.inl (9, 0) : Rod), (Sum.inr (10, 0) : Rod)} : Finset Rod) := by native_decide

theorem at24 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 9) : Vertex) =
    (0) - (f (Sum.inl (8, 1) : Rod) + f (Sum.inl (9, 0) : Rod) + f (Sum.inr (10, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 9) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 9) : Vertex))).sum f = _

  rw [from24, to24]
  simp ; ring

theorem from25 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 10) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to25 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 10) : Vertex)) = ({(Sum.inl (9, 1) : Rod), (Sum.inl (10, 0) : Rod), (Sum.inr (10, 1) : Rod), (Sum.inr (11, 0) : Rod)} : Finset Rod) := by native_decide

theorem at25 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 10) : Vertex) =
    (0) - (f (Sum.inl (9, 1) : Rod) + f (Sum.inl (10, 0) : Rod) + f (Sum.inr (10, 1) : Rod) + f (Sum.inr (11, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 10) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 10) : Vertex))).sum f = _

  rw [from25, to25]
  simp ; ring

theorem from26 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 11) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to26 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 11) : Vertex)) = ({(Sum.inl (10, 1) : Rod), (Sum.inl (11, 0) : Rod), (Sum.inr (12, 0) : Rod), (Sum.inr (13, 0) : Rod)} : Finset Rod) := by native_decide

theorem at26 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 11) : Vertex) =
    (0) - (f (Sum.inl (10, 1) : Rod) + f (Sum.inl (11, 0) : Rod) + f (Sum.inr (12, 0) : Rod) + f (Sum.inr (13, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 11) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 11) : Vertex))).sum f = _

  rw [from26, to26]
  simp ; ring

theorem from27 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 12) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to27 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 12) : Vertex)) = ({(Sum.inl (11, 1) : Rod), (Sum.inl (12, 0) : Rod), (Sum.inr (12, 1) : Rod)} : Finset Rod) := by native_decide

theorem at27 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 12) : Vertex) =
    (0) - (f (Sum.inl (11, 1) : Rod) + f (Sum.inl (12, 0) : Rod) + f (Sum.inr (12, 1) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 12) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 12) : Vertex))).sum f = _

  rw [from27, to27]
  simp ; ring

end DiskCovering.N27.Candidate.PhysicalIncidence
