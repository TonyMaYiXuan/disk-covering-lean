module

public import DiskCovering.N27.Lower.Candidate.Network
meta import DiskCovering.N27.Lower.Candidate.Network

@[expose] public section

namespace DiskCovering.N27.Candidate.PhysicalIncidence

open scoped BigOperators

theorem from49 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 7) : Vertex)) = ({(Sum.inr (7, 0) : Rod), (Sum.inr (7, 1) : Rod), (Sum.inr (7, 2) : Rod)} : Finset Rod) := by native_decide
theorem to49 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 7) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at49 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 7) : Vertex) =
    (f (Sum.inr (7, 0) : Rod) + f (Sum.inr (7, 1) : Rod) + f (Sum.inr (7, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 7) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 7) : Vertex))).sum f = _

  rw [from49, to49]
  simp ; ring

theorem from50 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 8) : Vertex)) = ({(Sum.inr (8, 0) : Rod), (Sum.inr (8, 1) : Rod), (Sum.inr (8, 2) : Rod)} : Finset Rod) := by native_decide
theorem to50 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 8) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at50 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 8) : Vertex) =
    (f (Sum.inr (8, 0) : Rod) + f (Sum.inr (8, 1) : Rod) + f (Sum.inr (8, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 8) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 8) : Vertex))).sum f = _

  rw [from50, to50]
  simp ; ring

theorem from51 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 9) : Vertex)) = ({(Sum.inr (9, 0) : Rod), (Sum.inr (9, 1) : Rod), (Sum.inr (9, 2) : Rod)} : Finset Rod) := by native_decide
theorem to51 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 9) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at51 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 9) : Vertex) =
    (f (Sum.inr (9, 0) : Rod) + f (Sum.inr (9, 1) : Rod) + f (Sum.inr (9, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 9) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 9) : Vertex))).sum f = _

  rw [from51, to51]
  simp ; ring

theorem from52 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 10) : Vertex)) = ({(Sum.inr (10, 0) : Rod), (Sum.inr (10, 1) : Rod), (Sum.inr (10, 2) : Rod)} : Finset Rod) := by native_decide
theorem to52 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 10) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at52 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 10) : Vertex) =
    (f (Sum.inr (10, 0) : Rod) + f (Sum.inr (10, 1) : Rod) + f (Sum.inr (10, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 10) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 10) : Vertex))).sum f = _

  rw [from52, to52]
  simp ; ring

theorem from53 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 11) : Vertex)) = ({(Sum.inr (11, 0) : Rod), (Sum.inr (11, 1) : Rod), (Sum.inr (11, 2) : Rod)} : Finset Rod) := by native_decide
theorem to53 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 11) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at53 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 11) : Vertex) =
    (f (Sum.inr (11, 0) : Rod) + f (Sum.inr (11, 1) : Rod) + f (Sum.inr (11, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 11) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 11) : Vertex))).sum f = _

  rw [from53, to53]
  simp ; ring

theorem from54 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 12) : Vertex)) = ({(Sum.inr (12, 0) : Rod), (Sum.inr (12, 1) : Rod), (Sum.inr (12, 2) : Rod)} : Finset Rod) := by native_decide
theorem to54 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 12) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at54 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 12) : Vertex) =
    (f (Sum.inr (12, 0) : Rod) + f (Sum.inr (12, 1) : Rod) + f (Sum.inr (12, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 12) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 12) : Vertex))).sum f = _

  rw [from54, to54]
  simp ; ring

theorem from55 : Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 13) : Vertex)) = ({(Sum.inr (13, 0) : Rod), (Sum.inr (13, 1) : Rod), (Sum.inr (13, 2) : Rod)} : Finset Rod) := by native_decide
theorem to55 : Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 13) : Vertex)) = (∅ : Finset Rod) := by native_decide

theorem at55 (f : Rod → ℝ) : scalarDivergence (fun e => (endpoints e).1) (fun e => (endpoints e).2) f (Sum.inr (Sum.inr 13) : Vertex) =
    (f (Sum.inr (13, 0) : Rod) + f (Sum.inr (13, 1) : Rod) + f (Sum.inr (13, 2) : Rod)) - (0) := by
  unfold scalarDivergence
  simp only [← Finset.sum_filter]
  change (Finset.univ.filter (fun e : Rod => (endpoints e).1 = (Sum.inr (Sum.inr 13) : Vertex))).sum f -
    (Finset.univ.filter (fun e : Rod => (endpoints e).2 = (Sum.inr (Sum.inr 13) : Vertex))).sum f = _

  rw [from55, to55]
  simp ; ring

end DiskCovering.N27.Candidate.PhysicalIncidence
