module

public import DiskCovering.N29.Lower.Classification.ShellPatch
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (dot dot_comm length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_eq sqNorm vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary Geometry.Rod.TwoLayerBoundaryCount Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement
open scoped Classical BigOperators
noncomputable section

theorem ShellCone.exterior_far {n : ℕ} {e : Fin n → Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (hρ : ρ < 1/4) (root : InteriorVertex e) (hd : deepSites e ⊆ originalBlock root)
    {f : VoronoiFace e} (hf : f ∈ Geometry.UnitDiskVoronoi.VoronoiPatchWinding.exteriorFaces e (originalBlock root))
    {i : Fin n} (hi : i ∈ f.val) : ρ < length (e i) := by
  by_cases ho : i ∈ unitBoundaryCells e
  · linarith [boundary_center_far h.covering ho]
  by_cases hs : i ∈ shellSites e
  · linarith [shell_far h.covering hs]
  have hd' := Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr ho,hs⟩
  have hiQ := hd hd'
  exfalso
  apply (Finset.mem_filter.mp hf).2
  intro j hj
  by_cases hij : i=j
  · simpa [← hij] using hiQ
  · exact block_deep_neighbors root (deep_bypass h) hiQ hs
      ⟨hij,f.witness,f.witness_mem h.no_three_collinear i hi,f.witness_mem h.no_three_collinear j hj⟩

/-- One turn in the original ordering. The radial and dot-product margins
keep the principal increments continuous when a normalized cover tends to
its original weak geometry. -/
def ShellWinding {n b : ℕ} (d : Fin n → Point) (v : Fin b → Fin n) : Prop :=
  ((∀ i, (1:ℝ)/3 ≤ length (d (v i))) ∧
    ∀ i, (1:ℝ)/81 ≤ dot (d (v i)) (d (v (finRotate b i)))) ∧
  (∑ i, signedIncrement (d (v i)) (d (v (finRotate b i)))) = 2*Real.pi

theorem ShellWinding.closed {n b : ℕ} (v : Fin b → Fin n) :
    IsClosed {d | ShellWinding d v} := by
  let guard : Set (Fin n → Point) := {d | (∀ i, (1:ℝ)/3 ≤ length (d (v i))) ∧
    ∀ i, (1:ℝ)/81 ≤ dot (d (v i)) (d (v (finRotate b i)))}
  have isClosedGuard : IsClosed guard := by
    change IsClosed {d : Fin n → Point | (∀ i, (1:ℝ)/3 ≤ length (d (v i))) ∧
      ∀ i, (1:ℝ)/81 ≤ dot (d (v i)) (d (v (finRotate b i)))}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun i => ?_).inter (isClosed_iInter fun i => ?_)
    · exact isClosed_le continuous_const (by fun_prop [length, sqNorm])
    · exact isClosed_le continuous_const (by fun_prop [dot])
  refine isClosedGuard.isClosed_eq ?_ continuousOn_const
  apply continuousOn_finsetSum
  intro i _ d hd
  apply ContinuousAt.continuousWithinAt
  let j := finRotate b i
  have hp : 0 < length (d (v i)) := lt_of_lt_of_le (by norm_num) (hd.1 i)
  have hdot : 0 < dot (d (v i)) (d (v j)) := lt_of_lt_of_le (by norm_num) (hd.2 i)
  have ratio : (pointComplex (d (v j)) / pointComplex (d (v i))) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.div_re, ← add_div, Complex.normSq_eq_norm_sq, pointComplex_norm]
    change 0 < dot (d (v j)) (d (v i)) / length (d (v i))^2
    rw [dot_comm]
    exact div_pos hdot (sq_pos_of_pos hp)
  have continuousPoint (k : Fin b) : Continuous (fun x : Fin n → Point => pointComplex (x (v k))) := by
    have h : (fun x : Fin n → Point => pointComplex (x (v k))) =
        fun x => ((x (v k)).1 : ℂ) + ((x (v k)).2 : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp [pointComplex]
    rw [h]
    fun_prop
  have hdvd : ContinuousAt
      (fun x : Fin n → Point => pointComplex (x (v j)) / pointComplex (x (v i))) d :=
    (continuousPoint j).continuousAt.div (continuousPoint i).continuousAt
      (pointComplex_ne_zero_of_length_pos hp)
  change ContinuousAt
    (fun x : Fin n → Point => Complex.arg (pointComplex (x (v j)) / pointComplex (x (v i)))) d
  exact (Complex.continuousAt_arg ratio).comp_of_eq hdvd rfl

theorem ShellWinding.sample {n : ℕ} {e : Fin n → Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (hρ : ρ < 2/9) (C : BoundaryCycle e) (root : InteriorVertex e)
    (deep : deepSites e ⊆ originalBlock root) (P : Data e (originalBlock root)) :
    ShellWinding e P.vertex := by
  have radial (i : Fin P.size) : (1:ℝ)/3 ≤ length (e (P.vertex i)) := by
    linarith [shell_far h.covering (Finset.mem_inter.mp (P.vertex_mem i)).2]
  refine ⟨⟨radial, ?_⟩, ?_⟩
  · intro i
    let j := finRotate P.size i
    let f := P.insideFace i
    let p := e (P.vertex i)
    let q := e (P.vertex j)
    obtain ⟨_,_,a,b,_,_,_,_⟩ := directed_edge_owners h f (P.inside_edge i)
    have ha := length_le_radius_of_sqDist_le h.covering.1
      (cell_distance_le h.covering (f.witness_mem h.no_three_collinear _ a))
    have hb := length_le_radius_of_sqDist_le h.covering.1
      (cell_distance_le h.covering (f.witness_mem h.no_three_collinear _ b))
    have triangle := length_vsub_triangle p f.witness q
    rw [length_vsub_swap f.witness q] at triangle
    have edge : length (vsub p q) ≤ 4/9 := by
      change length (vsub f.witness p) ≤ ρ at ha
      change length (vsub f.witness q) ≤ ρ at hb
      rw [length_vsub_swap f.witness p] at ha
      rw [length_vsub_swap f.witness q] at hb
      linarith
    have chordSq : sqDist p q ≤ ((4:ℝ)/9)^2 := by
      change sqNorm (vsub p q) ≤ _
      simpa only [length_sq] using pow_le_pow_left₀ (length_nonneg _) edge 2
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/3) (radial i) 2
    have hq := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/3) (radial j) 2
    rw [sqDist_eq, ← length_sq p, ← length_sq q] at chordSq
    change ((1:ℝ)/3)^2 ≤ length p ^ 2 at hp
    change ((1:ℝ)/3)^2 ≤ length q ^ 2 at hq
    change (1:ℝ)/81 ≤ dot p q
    linarith only [chordSq, hp, hq]
  · have wind := Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one h (by linarith) C
      (originalBlock_subset root) P (fun _ hf _ hi => ShellCone.exterior_far h (by linarith) root deep hf hi)
    simp only [Geometry.Basic.SignedAngle.turn, ← Finset.sum_div] at wind
    have h0 : 2*Real.pi ≠ 0 := by positivity
    have hsum := (div_eq_iff h0).mp wind
    rw [one_mul] at hsum
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i _
    exact (signed_value_eq_increment
      (lt_of_lt_of_le (by norm_num) (radial i)) (lt_of_lt_of_le (by norm_num) (radial _))).symm

end
end DiskCovering.N29.Lower.Classification
