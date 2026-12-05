module

public import DiskCovering.N27.Lower.Candidate.Network
meta import DiskCovering.N27.Lower.Candidate.Network

@[expose] public section

namespace DiskCovering.N27.Candidate.PhysicalIncidence

open scoped BigOperators

theorem from35 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 20) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to35 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 20) : Vertex)) = ({(Sum.inr (2, 2) : Rod), (Sum.inr (3, 2) : Rod), (Sum.inr (4, 1) : Rod), (Sum.inr (19, 1) : Rod)} : Finset Rod) := by native_decide

theorem at35 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 20) : Vertex) =
    (0) - (f (Sum.inr (2, 2) : Rod) + f (Sum.inr (3, 2) : Rod) + f (Sum.inr (4, 1) : Rod) + f (Sum.inr (19, 1) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 20) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 20) : Vertex))).sum f = _

  rw [from35, to35]
  simp ; ring

theorem from36 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 21) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to36 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 21) : Vertex)) = ({(Sum.inr (4, 2) : Rod), (Sum.inr (5, 2) : Rod), (Sum.inr (6, 1) : Rod), (Sum.inr (19, 2) : Rod)} : Finset Rod) := by native_decide

theorem at36 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 21) : Vertex) =
    (0) - (f (Sum.inr (4, 2) : Rod) + f (Sum.inr (5, 2) : Rod) + f (Sum.inr (6, 1) : Rod) + f (Sum.inr (19, 2) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 21) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 21) : Vertex))).sum f = _

  rw [from36, to36]
  simp ; ring

theorem from37 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 22) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to37 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 22) : Vertex)) = ({(Sum.inr (6, 2) : Rod), (Sum.inr (8, 1) : Rod), (Sum.inr (18, 2) : Rod)} : Finset Rod) := by native_decide

theorem at37 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 22) : Vertex) =
    (0) - (f (Sum.inr (6, 2) : Rod) + f (Sum.inr (8, 1) : Rod) + f (Sum.inr (18, 2) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 22) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 22) : Vertex))).sum f = _

  rw [from37, to37]
  simp ; ring

theorem from38 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 23) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to38 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 23) : Vertex)) = ({(Sum.inr (7, 2) : Rod), (Sum.inr (8, 2) : Rod), (Sum.inr (9, 1) : Rod), (Sum.inr (20, 1) : Rod)} : Finset Rod) := by native_decide

theorem at38 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 23) : Vertex) =
    (0) - (f (Sum.inr (7, 2) : Rod) + f (Sum.inr (8, 2) : Rod) + f (Sum.inr (9, 1) : Rod) + f (Sum.inr (20, 1) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 23) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 23) : Vertex))).sum f = _

  rw [from38, to38]
  simp ; ring

theorem from39 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 24) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to39 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 24) : Vertex)) = ({(Sum.inr (9, 2) : Rod), (Sum.inr (10, 2) : Rod), (Sum.inr (11, 1) : Rod), (Sum.inr (20, 2) : Rod)} : Finset Rod) := by native_decide

theorem at39 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 24) : Vertex) =
    (0) - (f (Sum.inr (9, 2) : Rod) + f (Sum.inr (10, 2) : Rod) + f (Sum.inr (11, 1) : Rod) + f (Sum.inr (20, 2) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 24) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 24) : Vertex))).sum f = _

  rw [from39, to39]
  simp ; ring

theorem from40 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 25) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to40 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 25) : Vertex)) = ({(Sum.inr (11, 2) : Rod), (Sum.inr (13, 1) : Rod), (Sum.inr (16, 2) : Rod)} : Finset Rod) := by native_decide

theorem at40 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 25) : Vertex) =
    (0) - (f (Sum.inr (11, 2) : Rod) + f (Sum.inr (13, 1) : Rod) + f (Sum.inr (16, 2) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 25) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 25) : Vertex))).sum f = _

  rw [from40, to40]
  simp ; ring

theorem from41 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 26) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to41 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 26) : Vertex)) = ({(Sum.inr (12, 2) : Rod), (Sum.inr (13, 2) : Rod), (Sum.inr (14, 2) : Rod), (Sum.inr (17, 2) : Rod)} : Finset Rod) := by native_decide

theorem at41 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 26) : Vertex) =
    (0) - (f (Sum.inr (12, 2) : Rod) + f (Sum.inr (13, 2) : Rod) + f (Sum.inr (14, 2) : Rod) + f (Sum.inr (17, 2) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 26) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 26) : Vertex))).sum f = _

  rw [from41, to41]
  simp ; ring

end DiskCovering.N27.Candidate.PhysicalIncidence
