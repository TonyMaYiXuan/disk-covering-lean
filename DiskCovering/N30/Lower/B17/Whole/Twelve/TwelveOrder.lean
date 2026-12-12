module

public import DiskCovering.N30.Lower.B18.Planar.Run
public import DiskCovering.N30.Lower.Classification.ShortCapsFaceLinks
public import DiskCovering.N30.Lower.Classification.TwoFanFootprints

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOrder
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints Classification.ShortSeparator Classification.ShortCaps
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi
open B15.PositiveCells.ShellFan B18.Planar.B18Actual.RunGeometry
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root = M.diagram.interiorSites)

def holder (k : ℕ) := owner M.diagram P (shellAt M P k)
def address (k : ℕ) := B18.Planar.B18Actual.RunGeometry.walked M P whole (k+1)

/-- The last switch of the shell fan supports exactly its outgoing rim edge. -/
theorem support_at (span : MixedSpan M.diagram) (k : ℕ) :
    holder M P k = path M.diagram (origin M P) (address M P whole k) := by
  apply M.diagram.boundary.owner_injective
  rw [holder, owner_id, address, ←base_at_of_span M P whole span (k+1), first, shell_step]
  change P.support (shellAt M P k) =
    M.diagram.boundary.owner (index M P ((finRotate P.size).symm ((finRotate P.size) (shellAt M P k))))
  rw [Equiv.symm_apply_apply]
  exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq _ _ _).symm

theorem walked_total (span : MixedSpan M.diagram) : B18.Planar.B18Actual.RunGeometry.walked M P whole P.size = M.diagram.B := by
  unfold B18.Planar.B18Actual.RunGeometry.walked
  rw [←Fin.sum_univ_eq_sum_range _ P.size]
  calc
    _ = ∑ i : Fin P.size, B18.Planar.B18Actual.RunGeometry.steps M P whole i := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (B18.Planar.B18Actual.RunGeometry.steps M P whole) (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    _ = M.diagram.B := by
      rw [Finset.sum_congr rfl (fun i _ => sum_steps M P whole i)]
      exact (runs_of_span M P whole span).total

theorem walked_mono : Monotone (B18.Planar.B18Actual.RunGeometry.walked M P whole) := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [B18.Planar.B18Actual.RunGeometry.walked, Finset.sum_range_succ]
  omega

theorem address_mono : Monotone (address M P whole) := by
  intro i j le
  exact walked_mono M P whole (Nat.succ_le_succ le)

theorem address_le (span : MixedSpan M.diagram) {j : ℕ} (h : j<P.size) :
    address M P whole j ≤ M.diagram.B :=
  (walked_mono M P whole (show j+1≤P.size by omega)).trans_eq (walked_total M P whole span)

/-- On the closed interval of a single turn, only its two endpoints have the same label. -/
private theorem closed_path {o : Fin M.diagram.B} {a b : ℕ} (ab : a≤b) (hi : b≤M.diagram.B)
    (eq : path M.diagram o a=path M.diagram o b) : a=b ∨ (a=0 ∧ b=M.diagram.B) := by
  have unique := path_injOn M.diagram o (k:=M.diagram.B) le_rfl
  by_cases bEnd : b=M.diagram.B
  · by_cases aEnd : a=b
    · exact Or.inl aEnd
    have strict : a<M.diagram.B := by omega
    have positive : 0<M.diagram.B := Nat.zero_lt_of_lt o.isLt
    have turn : path M.diagram o M.diagram.B=path M.diagram o 0 := by
      apply Fin.ext
      simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Nat.add_mod_right,Nat.add_zero]
    exact Or.inr ⟨unique (Finset.mem_range.mpr strict) (Finset.mem_range.mpr positive)
      (eq.trans (by simpa only [bEnd] using turn)),bEnd⟩
  · exact Or.inl (unique (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) eq)

include whole in
/-- Equal true owners occupy the intervening interval, or the two complementary end intervals
meeting at the cyclic seam. A zero-width fan simply repeats its previous address. -/
theorem fiber_interval (hm : M.diagram.m≤30) (hb : M.diagram.B=17)
    {i j : ℕ} (ij : i≤j) (hj : j<P.size) (same : holder M P i=holder M P j) :
    (∀ k, i≤k → k≤j → holder M P k=holder M P i) ∨
    ((∀ k, k ≤ i → holder M P k=holder M P i) ∧
      (∀ k, j≤k → k<P.size → holder M P k=holder M P j)) := by
  have span := mixed_span_seventeen M.diagram hb hm (M.diagram.rho_lt.trans radius_lt_upperRadius)
  have name := support_at M P whole span
  have mono := address_mono M P whole
  have eq := (name i).symm.trans (same.trans (name j))
  rcases closed_path M (mono ij) (address_le M P whole span hj) eq with equal | ⟨zero,top⟩
  · left
    intro k lo hi
    have e : address M P whole k=address M P whole i := by
      have a := mono lo
      have b := mono hi
      omega
    rw [name k,name i,e]
  · right
    constructor
    · intro k lo
      have e : address M P whole k=address M P whole i := by
        have h := mono lo
        omega
      rw [name k,name i,e]
    · intro k lo hi
      have e : address M P whole k=address M P whole j := by
        have h := mono lo
        have bound := address_le M P whole span hi
        omega
      rw [name k,name j,e]

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOrder
