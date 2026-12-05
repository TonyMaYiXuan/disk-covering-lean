module

public import DiskCovering.N27.Lower.Candidate.Network
meta import DiskCovering.N27.Lower.Candidate.Network

@[expose] public section

namespace DiskCovering.N27.Candidate.PhysicalIncidence

open scoped BigOperators

theorem from56 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 14) : Vertex)) = ({(Sum.inr (14, 0) : Rod), (Sum.inr (14, 1) : Rod), (Sum.inr (14, 2) : Rod)} : Finset Rod) := by native_decide
theorem to56 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 14) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at56 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 14) : Vertex) =
    (f (Sum.inr (14, 0) : Rod) + f (Sum.inr (14, 1) : Rod) + f (Sum.inr (14, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 14) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 14) : Vertex))).sum f = _

  rw [from56, to56]
  simp ; ring

theorem from57 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 15) : Vertex)) = ({(Sum.inr (15, 0) : Rod), (Sum.inr (15, 1) : Rod), (Sum.inr (15, 2) : Rod)} : Finset Rod) := by native_decide
theorem to57 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 15) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at57 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 15) : Vertex) =
    (f (Sum.inr (15, 0) : Rod) + f (Sum.inr (15, 1) : Rod) + f (Sum.inr (15, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 15) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 15) : Vertex))).sum f = _

  rw [from57, to57]
  simp ; ring

theorem from58 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 16) : Vertex)) = ({(Sum.inr (16, 0) : Rod), (Sum.inr (16, 1) : Rod), (Sum.inr (16, 2) : Rod)} : Finset Rod) := by native_decide
theorem to58 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 16) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at58 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 16) : Vertex) =
    (f (Sum.inr (16, 0) : Rod) + f (Sum.inr (16, 1) : Rod) + f (Sum.inr (16, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 16) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 16) : Vertex))).sum f = _

  rw [from58, to58]
  simp ; ring

theorem from59 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 17) : Vertex)) = ({(Sum.inr (17, 0) : Rod), (Sum.inr (17, 1) : Rod), (Sum.inr (17, 2) : Rod)} : Finset Rod) := by native_decide
theorem to59 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 17) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at59 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 17) : Vertex) =
    (f (Sum.inr (17, 0) : Rod) + f (Sum.inr (17, 1) : Rod) + f (Sum.inr (17, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 17) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 17) : Vertex))).sum f = _

  rw [from59, to59]
  simp ; ring

theorem from60 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 18) : Vertex)) = ({(Sum.inr (18, 0) : Rod), (Sum.inr (18, 1) : Rod), (Sum.inr (18, 2) : Rod)} : Finset Rod) := by native_decide
theorem to60 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 18) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at60 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 18) : Vertex) =
    (f (Sum.inr (18, 0) : Rod) + f (Sum.inr (18, 1) : Rod) + f (Sum.inr (18, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 18) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 18) : Vertex))).sum f = _

  rw [from60, to60]
  simp ; ring

theorem from61 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 19) : Vertex)) = ({(Sum.inr (19, 0) : Rod), (Sum.inr (19, 1) : Rod), (Sum.inr (19, 2) : Rod)} : Finset Rod) := by native_decide
theorem to61 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 19) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at61 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 19) : Vertex) =
    (f (Sum.inr (19, 0) : Rod) + f (Sum.inr (19, 1) : Rod) + f (Sum.inr (19, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 19) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 19) : Vertex))).sum f = _

  rw [from61, to61]
  simp ; ring

theorem from62 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 20) : Vertex)) = ({(Sum.inr (20, 0) : Rod), (Sum.inr (20, 1) : Rod), (Sum.inr (20, 2) : Rod)} : Finset Rod) := by native_decide
theorem to62 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 20) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at62 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 20) : Vertex) =
    (f (Sum.inr (20, 0) : Rod) + f (Sum.inr (20, 1) : Rod) + f (Sum.inr (20, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 20) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 20) : Vertex))).sum f = _

  rw [from62, to62]
  simp ; ring

end DiskCovering.N27.Candidate.PhysicalIncidence
