module

public import DiskCovering.N29.Lower.Classification.ShellCone

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators Classical
noncomputable section

private theorem count_of_tree {n : ℕ} [NeZero n] {e : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover e ρ) (C : BoundaryCycle e) (root : InteriorVertex e)
    (hd : deepSites e ⊆ originalBlock root) (P : Data e (originalBlock root))
    (small : (ShellPrice.q:ℝ)*ρ ≤ 1) {B M : ℕ} (hB : (unitBoundaryCells e).card ≤ B)
    (T : ShellPrice.Tree) {p c : ℚ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (check : T.check p c M (ShellPrice.q-1) ShellPrice.q = true)
    (margin : (M:ℝ)*c+(p:ℝ)*B*ShellPrice.angleCap < (1+p)*Real.pi) : M < P.size := by
  by_contra! hsize
  let O := ↥(unitBoundaryCells e)
  let t := fun o : O => ShellCone.scaled e o.val
  let m := ShellCone.mult P
  let cost := fun o : O => min ((m o:ℝ)*ShellPrice.h (t o)) (ShellPrice.k (t o))
  have each (o : O) : cost o+(p:ℝ)*ShellPrice.beta (t o) ≤
      (m o:ℝ)*c+(p:ℝ)*ShellPrice.angleCap := by
    have hmult : m o ≤ P.size := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have hs := ShellCone.scaled_mem h small o
    exact (T.sound M hp (m o) (hmult.trans hsize) (by push_cast; exact hs) check).2
  have H := Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) => each o)
  have hm : (∑ o : O,(m o:ℝ))=P.size := ShellCone.mult_sum P
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  rw [show Fintype.card O = (unitBoundaryCells e).card from Fintype.card_coe _] at H
  have l1 : Real.pi ≤ ∑ o,cost o := ShellCone.joint_budget h small C root hd P
  have l2 : Real.pi ≤ ∑ o : O,ShellPrice.beta (t o) := ShellCone.circle_budget h small
  have hp' : 0 ≤ (p:ℝ) := by exact_mod_cast hp
  have hc' : 0 ≤ (c:ℝ) := by exact_mod_cast hc
  have hb' : ((unitBoundaryCells e).card:ℝ) ≤ B := by exact_mod_cast hB
  have hs' : (P.size:ℝ) ≤ M := by exact_mod_cast hsize
  have ownerPrice := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb' (by norm_num [ShellPrice.angleCap] : 0 ≤ (ShellPrice.angleCap:ℝ))) hp'
  have lower := add_le_add l1 (mul_le_mul_of_nonneg_left l2 hp')
  have upper := add_le_add (mul_le_mul_of_nonneg_right hs' hc') ownerPrice
  rw [add_mul, one_mul, mul_assoc (p:ℝ)] at margin
  exact (not_lt_of_ge (lower.trans (H.trans upper))) margin

/-- Both price rows computed on one arbitrarily close *original-label*
realization. The vertex and supporter identities are those of this very
block; no new shell is selected by the scalar price tree. -/
theorem Autonomous.shell_counts {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} {Q : Finset (Fin n)}
    (A : Autonomous d mark r K Q) (hu : r ≤ (Root.cap:ℝ))
    (hattach : n < (positiveOwners d).card+Q.card+4) :
    ((positiveOwners d).card ≤ 15 → 10 ≤ (ownerShell Q (positiveOwners d) (diskEdges K.1)).card) ∧
    ((positiveOwners d).card ≤ 18 → 9 ≤ (ownerShell Q (positiveOwners d) (diskEdges K.1)).card) := by
  let η := ((100/451:ℝ)-r)/2
  have hη : 0 < η := by dsimp [η]; linarith [hu.trans_lt (by norm_num [Root.cap] : (Root.cap:ℝ)<100/451)]
  obtain ⟨ε,_,he,hρ,e,C,v,ha,hF,_,hs,_,hQ⟩ := A.samples η hη
  subst Q
  let : NeZero n := ⟨by have := v.val.isLt; omega⟩
  have small : (ShellPrice.q:ℝ)*(r+2*ε) ≤ 1 := by
    dsimp [η] at he; norm_num [ShellPrice.q]; linarith
  have hpart : (interiorSites e).card+(positiveOwners d).card = n := by
    simpa [interiorSites,ha.boundary_labels] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (unitBoundaryCells e))
  have hd := all_deep_in_originalBlock ha.normalized ha.privatePoints v (by omega)
  have hten := A.ten
  obtain ⟨P⟩ := Geometry.CentralPatch.CentralPatchBoundary.exists_data ha.normalized v hs hd (by omega)
  rw [block_shell_labels ha C (by linarith) hF v,← P.size_eq_shell_card,← ha.boundary_labels]
  constructor
  · intro hB
    exact count_of_tree ha.normalized C v hd P small hB ShellPrice.tree15 (by norm_num)
      (by norm_num) ShellPrice.checked15 (by norm_num [ShellPrice.angleCap]; linarith [Real.pi_gt_d2])
  · intro hB
    exact count_of_tree ha.normalized C v hd P small hB ShellPrice.tree18 (by norm_num)
      (by norm_num) ShellPrice.checked18 (by norm_num [ShellPrice.angleCap]; linarith [Real.pi_gt_d2])

end
end DiskCovering.N29.Lower.Classification
