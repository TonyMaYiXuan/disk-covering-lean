module

public import DiskCovering.N30.Lower.B17.Base16.Geometry198
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (census)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical

noncomputable section
variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m}
variable (R : Ring D a x)

def offMark := D.interiorSites.erase (R.shell R.mark)

def valence (u : Fin D.m) := (neighbors D.center u).card

def atDegree (d : ℕ) := (offMark R).filter fun u => valence (D := D) u = d

/-- Signed valence defects of the thirteen interior vertices other than the
marked shell. Positive excesses above degree six are retained individually. -/
theorem euler_defect_identity (hn : D.m = 30) (hb : D.B = 16) (hk : R.K = 11) :
    5 + 2 * (atDegree R 4).card + (atDegree R 5).card =
      valence (D := D) (R.shell R.mark) + ∑ u ∈ offMark R, (valence (D := D) u - 6) := by
  let deg := valence (D := D)
  have census := valence_sum R hn hb
  have total : (∑ u ∈ D.interiorSites, deg u) = 83 := by
    change (∑ u ∈ D.interiorSites, (neighbors D.center u).card) = 83
    omega
  have allSites := owner_partition D
  change D.B + D.interiorSites.card = D.m at allSites
  have size : (offMark R).card = 13 := by
    rw [offMark, Finset.card_erase_of_mem (R.interior R.mark)]
    omega
  have pieces : (∑ u ∈ offMark R, deg u) + deg (R.shell R.mark) = 83 :=
    (Finset.sum_erase_add _ deg (R.interior R.mark)).trans total
  have pointwise (u : Fin D.m) (hu : u ∈ offMark R) :
      deg u + (2 * (if deg u = 4 then 1 else 0) + (if deg u = 5 then 1 else 0))
        = 6 + (deg u - 6) := by
    have hi := (Finset.mem_erase.mp hu).2
    have low : 4 ≤ deg u := interior_degree_at_least_four D.normalizedCover
      D.prepared.private_points u (mem_interiorSites.mp hi)
    split_ifs <;> omega
  have account := Finset.sum_congr rfl pointwise
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    nsmul_eq_mul, size, Nat.cast_id] at account
  change 5 + 2 * ((offMark R).filter fun u => deg u = 4).card +
    ((offMark R).filter fun u => deg u = 5).card =
    deg (R.shell R.mark) + ∑ u ∈ offMark R, (deg u - 6)
  omega

theorem euler_defect_bound (hn : D.m = 30) (hb : D.B = 16) (hk : R.K = 11) :
    valence (D := D) (R.shell R.mark) - 5 ≤ 2 * (atDegree R 4).card + (atDegree R 5).card := by
  have exactDefect := euler_defect_identity R hn hb hk
  omega

/-- If at most three labels can still carry a five-star, all three must do
so. Every other unmarked vertex then has degree six. -/
theorem euler_equality (hn : D.m = 30) (hb : D.B = 16) (hk : R.K = 11)
    (large : 8 ≤ valence (D := D) (R.shell R.mark)) (noFour : (atDegree R 4).card = 0)
    (few : (atDegree R 5).card ≤ 3) :
    valence (D := D) (R.shell R.mark) = 8 ∧ (atDegree R 5).card = 3 ∧
      ∀ u ∈ offMark R, u ∉ atDegree R 5 → valence (D := D) u = 6 := by
  have exactDefect := euler_defect_identity R hn hb hk
  have empty : atDegree R 4 = ∅ := Finset.card_eq_zero.mp noFour
  have zeroSum : (∑ v ∈ offMark R, (valence (D := D) v - 6)) = 0 := by omega
  refine ⟨by omega, by omega, ?_⟩
  intro u hu outside
  have above : valence (D := D) u - 6 ≤ ∑ v ∈ offMark R, (valence (D := D) v - 6) :=
    Finset.single_le_sum (fun v _ => Nat.zero_le (valence (D := D) v - 6)) hu
  have low : 4 ≤ valence (D := D) u := interior_degree_at_least_four D.normalizedCover
    D.prepared.private_points u (mem_interiorSites.mp (Finset.mem_erase.mp hu).2)
  have notFour : valence (D := D) u ≠ 4 := by
    intro eq
    have h : u ∈ atDegree R 4 := Finset.mem_filter.mpr ⟨hu, eq⟩
    rw [empty] at h
    exact Finset.notMem_empty u h
  have notFive : valence (D := D) u ≠ 5 := fun eq =>
    outside (Finset.mem_filter.mpr ⟨hu, eq⟩)
  omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven
end
