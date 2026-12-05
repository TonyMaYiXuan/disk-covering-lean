module

public import DiskCovering.N27.Lower.Candidate.Network
meta import DiskCovering.N27.Lower.Candidate.Network

@[expose] public section

namespace DiskCovering.N27.Candidate.PhysicalIncidence

open scoped BigOperators

theorem from14 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 14 : Vertex)) = ({(Sum.inl (14, 0) : Rod), (Sum.inl (14, 1) : Rod)} : Finset Rod) := by native_decide
theorem to14 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 14 : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at14 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inl 14 : Vertex) =
    (f (Sum.inl (14, 0) : Rod) + f (Sum.inl (14, 1) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inl 14 : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inl 14 : Vertex))).sum f = _

  rw [from14, to14]
  simp

theorem from15 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 0) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to15 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 0) : Vertex)) = ({(Sum.inl (0, 0) : Rod), (Sum.inl (14, 1) : Rod), (Sum.inr (0, 0) : Rod), (Sum.inr (1, 0) : Rod)} : Finset Rod) := by native_decide

theorem at15 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 0) : Vertex) =
    (0) - (f (Sum.inl (0, 0) : Rod) + f (Sum.inl (14, 1) : Rod) + f (Sum.inr (0, 0) : Rod) + f (Sum.inr (1, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 0) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 0) : Vertex))).sum f = _

  rw [from15, to15]
  simp ; ring

theorem from16 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 1) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to16 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 1) : Vertex)) = ({(Sum.inl (0, 1) : Rod), (Sum.inl (1, 0) : Rod), (Sum.inr (2, 0) : Rod), (Sum.inr (3, 0) : Rod)} : Finset Rod) := by native_decide

theorem at16 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 1) : Vertex) =
    (0) - (f (Sum.inl (0, 1) : Rod) + f (Sum.inl (1, 0) : Rod) + f (Sum.inr (2, 0) : Rod) + f (Sum.inr (3, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 1) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 1) : Vertex))).sum f = _

  rw [from16, to16]
  simp ; ring

theorem from17 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 2) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to17 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 2) : Vertex)) = ({(Sum.inl (1, 1) : Rod), (Sum.inl (2, 0) : Rod), (Sum.inr (2, 1) : Rod)} : Finset Rod) := by native_decide

theorem at17 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 2) : Vertex) =
    (0) - (f (Sum.inl (1, 1) : Rod) + f (Sum.inl (2, 0) : Rod) + f (Sum.inr (2, 1) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 2) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 2) : Vertex))).sum f = _

  rw [from17, to17]
  simp ; ring

theorem from18 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 3) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to18 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 3) : Vertex)) = ({(Sum.inl (2, 1) : Rod), (Sum.inl (3, 0) : Rod), (Sum.inr (4, 0) : Rod)} : Finset Rod) := by native_decide

theorem at18 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 3) : Vertex) =
    (0) - (f (Sum.inl (2, 1) : Rod) + f (Sum.inl (3, 0) : Rod) + f (Sum.inr (4, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 3) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 3) : Vertex))).sum f = _

  rw [from18, to18]
  simp ; ring

theorem from19 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 4) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to19 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 4) : Vertex)) = ({(Sum.inl (3, 1) : Rod), (Sum.inl (4, 0) : Rod), (Sum.inr (5, 0) : Rod)} : Finset Rod) := by native_decide

theorem at19 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 4) : Vertex) =
    (0) - (f (Sum.inl (3, 1) : Rod) + f (Sum.inl (4, 0) : Rod) + f (Sum.inr (5, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 4) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 4) : Vertex))).sum f = _

  rw [from19, to19]
  simp ; ring

theorem from20 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 5) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to20 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 5) : Vertex)) = ({(Sum.inl (4, 1) : Rod), (Sum.inl (5, 0) : Rod), (Sum.inr (5, 1) : Rod), (Sum.inr (6, 0) : Rod)} : Finset Rod) := by native_decide

theorem at20 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 5) : Vertex) =
    (0) - (f (Sum.inl (4, 1) : Rod) + f (Sum.inl (5, 0) : Rod) + f (Sum.inr (5, 1) : Rod) + f (Sum.inr (6, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 5) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 5) : Vertex))).sum f = _

  rw [from20, to20]
  simp ; ring

end DiskCovering.N27.Candidate.PhysicalIncidence
