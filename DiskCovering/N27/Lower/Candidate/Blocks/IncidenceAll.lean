module

public import DiskCovering.N27.Lower.Candidate.Bundle00
meta import DiskCovering.N27.Lower.Candidate.Bundle00

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
open Energy.Graph (scalarDivergence)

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

end DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
end

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
open Energy.Graph (scalarDivergence)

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

end DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
end

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
open Energy.Graph (scalarDivergence)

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

end DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
end

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
open Energy.Graph (scalarDivergence)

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

end DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
end

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
open Energy.Graph (scalarDivergence)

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

end DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
end

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
open Energy.Graph (scalarDivergence)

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

end DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
end

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
open Energy.Graph (scalarDivergence)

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

end DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
end

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
open Energy.Graph (scalarDivergence)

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

end DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
end

section
namespace DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
open Energy.Graph (scalarDivergence)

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

end DiskCovering.N27.Lower.Candidate.Blocks.PhysicalIncidence
end
