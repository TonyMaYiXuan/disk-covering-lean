module

public import DiskCovering.N27.Lower.Candidate.Network
meta import DiskCovering.N27.Lower.Candidate.Network

@[expose] public section

namespace DiskCovering.N27.Candidate.PhysicalIncidence

open scoped BigOperators

theorem from28 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 13) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to28 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 13) : Vertex)) = ({(Sum.inl (12, 1) : Rod), (Sum.inl (13, 0) : Rod), (Sum.inr (14, 0) : Rod)} : Finset Rod) := by native_decide

theorem at28 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 13) : Vertex) =
    (0) - (f (Sum.inl (12, 1) : Rod) + f (Sum.inl (13, 0) : Rod) + f (Sum.inr (14, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 13) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 13) : Vertex))).sum f = _

  rw [from28, to28]
  simp ; ring

theorem from29 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 14) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to29 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 14) : Vertex)) = ({(Sum.inl (13, 1) : Rod), (Sum.inl (14, 0) : Rod), (Sum.inr (0, 1) : Rod)} : Finset Rod) := by native_decide

theorem at29 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 14) : Vertex) =
    (0) - (f (Sum.inl (13, 1) : Rod) + f (Sum.inl (14, 0) : Rod) + f (Sum.inr (0, 1) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 14) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 14) : Vertex))).sum f = _

  rw [from29, to29]
  simp ; ring

theorem from30 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 15) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to30 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 15) : Vertex)) = ({(Sum.inr (15, 0) : Rod), (Sum.inr (16, 0) : Rod), (Sum.inr (17, 0) : Rod)} : Finset Rod) := by native_decide

theorem at30 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 15) : Vertex) =
    (0) - (f (Sum.inr (15, 0) : Rod) + f (Sum.inr (16, 0) : Rod) + f (Sum.inr (17, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 15) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 15) : Vertex))).sum f = _

  rw [from30, to30]
  simp ; ring

theorem from31 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 16) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to31 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 16) : Vertex)) = ({(Sum.inr (15, 1) : Rod), (Sum.inr (18, 0) : Rod), (Sum.inr (19, 0) : Rod)} : Finset Rod) := by native_decide

theorem at31 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 16) : Vertex) =
    (0) - (f (Sum.inr (15, 1) : Rod) + f (Sum.inr (18, 0) : Rod) + f (Sum.inr (19, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 16) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 16) : Vertex))).sum f = _

  rw [from31, to31]
  simp ; ring

theorem from32 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 17) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to32 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 17) : Vertex)) = ({(Sum.inr (16, 1) : Rod), (Sum.inr (18, 1) : Rod), (Sum.inr (20, 0) : Rod)} : Finset Rod) := by native_decide

theorem at32 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 17) : Vertex) =
    (0) - (f (Sum.inr (16, 1) : Rod) + f (Sum.inr (18, 1) : Rod) + f (Sum.inr (20, 0) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 17) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 17) : Vertex))).sum f = _

  rw [from32, to32]
  simp ; ring

theorem from33 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 18) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to33 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 18) : Vertex)) = ({(Sum.inr (0, 2) : Rod), (Sum.inr (1, 1) : Rod), (Sum.inr (14, 1) : Rod), (Sum.inr (17, 1) : Rod)} : Finset Rod) := by native_decide

theorem at33 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 18) : Vertex) =
    (0) - (f (Sum.inr (0, 2) : Rod) + f (Sum.inr (1, 1) : Rod) + f (Sum.inr (14, 1) : Rod) + f (Sum.inr (17, 1) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 18) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 18) : Vertex))).sum f = _

  rw [from33, to33]
  simp ; ring

theorem from34 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 19) : Vertex)) = (∅ : Finset Rod) := by native_decide
theorem to34 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 19) : Vertex)) = ({(Sum.inr (1, 2) : Rod), (Sum.inr (3, 1) : Rod), (Sum.inr (15, 2) : Rod)} : Finset Rod) := by native_decide

theorem at34 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inl 19) : Vertex) =
    (0) - (f (Sum.inr (1, 2) : Rod) + f (Sum.inr (3, 1) : Rod) + f (Sum.inr (15, 2) : Rod)) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inl 19) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inl 19) : Vertex))).sum f = _

  rw [from34, to34]
  simp ; ring

end DiskCovering.N27.Candidate.PhysicalIncidence
