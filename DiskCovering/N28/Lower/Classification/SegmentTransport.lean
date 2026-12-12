module

public import DiskCovering.N28.Lower.Classification.OriginalFaces
public import DiskCovering.N28.Lower.Candidate.AnchorChart
public import DiskCovering.N28.Lower.Candidate.CenterBalance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
meta import DiskCovering.N28.Lower.Classification.OriginalFaces
meta import DiskCovering.N28.Lower.Candidate.AnchorChart
meta import DiskCovering.N28.Lower.Candidate.CenterBalance

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.CaseCover
open Root (upperRadius radius_lt_upperRadius radius_pos)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Energy.Graph (weightedEnergy weightedEnergy_le)
open DiskCovering.Energy.Analytic (weightedRodLength_pos_of_variance_gap)
open DiskCovering.Energy.Harmonic (harmonic_flow_upper targetVarianceGap target_variance_flow_gap weightedRodLength)

open DiskCovering.N28.Lower.Candidate Candidate.Response DiskCovering.Energy.Analytic.CosinePolynomial
open scoped BigOperators
noncomputable section

/-- Real cyclic gaps at the competing configuration. Both endpoint angles
are expressed in the frame of the first critical anchor. -/
structure Segment {d : Fin 28 → Point} {σ : ℝ} (Z : Realization d σ) where
  gaps : Fin 16 → ℝ
  gap_cap : ∀ i, gaps i ≤ Candidate.ChordBudget.cap
  gap_sum : ∑ i, gaps i = 2*Real.pi
  angle : Z.θ = Candidate.GapChart.lift (Candidate.AnchorChart.initial (Candidate.AnchorChart.rootAnchor 0)) gaps

namespace Segment
open Candidate.GapChart
variable {d : Fin 28 → Point} {σ : ℝ} {Z : Realization d σ} (G : Segment Z)

def start (_G : Segment Z) := Candidate.AnchorChart.rootAngle
def shift (G : Segment Z) := Candidate.GapChart.shift (Candidate.AnchorChart.initial (Candidate.AnchorChart.rootAnchor 0))
  (Candidate.AnchorChart.gap Candidate.AnchorChart.rootAnchor) G.gaps

theorem line_eq (t : ℝ) : line G.start (Fin.cases 0 G.shift) t =
    lift (Candidate.AnchorChart.initial (Candidate.AnchorChart.rootAnchor 0))
      (fun j => (1-t)*Candidate.AnchorChart.gap Candidate.AnchorChart.rootAnchor j+t*G.gaps j) := by
  let a := Candidate.AnchorChart.initial (Candidate.AnchorChart.rootAnchor 0)
  let g := Candidate.AnchorChart.gap Candidate.AnchorChart.rootAnchor
  change line (lift a g) (Fin.cases 0 (Candidate.GapChart.shift a g G.gaps)) t = _
  rw [difference,line_lift]

theorem endpoint : Z.θ = line G.start (Fin.cases 0 G.shift) 1 := by
  rw [G.line_eq]
  simpa only [sub_self,zero_mul,one_mul,zero_add] using G.angle

theorem root_anchors : ∀ v ∈ boundaryNodes, harmonicNodes G.start v = criticalNodes v :=
  Candidate.AnchorChart.root_anchor_match

theorem squared_displacement (G : Segment Z) :
    (∑ i, (Z.θ i-G.start i)^2) = ∑ i, G.shift i^2 := by
  have delta (i : Fin 16) : Z.θ i-G.start i = Fin.cases 0 G.shift i := by
    have h := congrFun (difference (Candidate.AnchorChart.initial (Candidate.AnchorChart.rootAnchor 0))
      (Candidate.AnchorChart.gap Candidate.AnchorChart.rootAnchor) G.gaps) i
    simpa only [G.angle,start,Candidate.AnchorChart.rootAngle,shift] using h.symm
  simp only [delta]
  rw [Fin.sum_univ_succ]
  simp

/-- The scalar inequality used to transport the angle and radial bounds on
this segment. The rest of the argument uses only the real rod witnesses. -/
def Price (G : Segment Z) : Prop :=
  (∑ i, G.shift i^2)/400000 ≤
    targetVarianceGap rods criticalWeight (harmonicNodes Z.θ) radius (2/25)

end Segment

private theorem circle_sq (a b : ℝ) :
    sqDist (Real.cos a,Real.sin a) (Real.cos b,Real.sin b) ≤ (a-b)^2 := by
  have hc : 1-(a-b)^2/2 ≤ Real.cos (a-b) := Real.one_sub_sq_div_two_le_cos
  rw [Real.cos_sub] at hc
  dsimp [sqDist]
  nlinarith only [hc,Real.sin_sq_add_cos_sq a,Real.sin_sq_add_cos_sq b]

private theorem anchor_index : ∀ v ∈ boundaryNodes, ∃ j : Fin 16,
    Candidate.Response.index v = Fin.castAdd 55 j := by native_decide

private theorem anchor_at (θ : Fin 16 → ℝ) {v : Fin 71} {i : Fin 16}
    (hi : Candidate.Response.index v = Fin.castAdd 55 i) :
    harmonicNodes θ v = (Real.cos (θ i),Real.sin (θ i)) := by
  rw [harmonicNodes,hi,DiskCovering.Energy.Harmonic.DirichletResponse.realization_anchor]

private theorem square_mean (a : Fin 71 → Point) :
    (weightedRodLength rods criticalWeight a)^2 ≤ weightedEnergy rods criticalWeight a := by
  let l := fun e : Fin 113 => length (vsub (a (rods e).1) (a (rods e).2))
  let S := weightedRodLength rods criticalWeight a
  have hpos := Finset.sum_nonneg (s := Finset.univ) (fun (e : Fin 113) _ =>
    mul_nonneg (weight_positive e).le (sq_nonneg (l e-S)))
  have H (e : Fin 113) : criticalWeight e * (l e-S)^2 =
      criticalWeight e*sqDist (a (rods e).1) (a (rods e).2) -
      (criticalWeight e*l e)*(2*S) + criticalWeight e*S^2 := by
    have hs : (l e)^2 = sqDist (a (rods e).1) (a (rods e).2) := length_sq _
    rw [←hs]
    ring
  simp only [H,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    weight_sum,one_mul] at hpos
  change 0 ≤ weightedEnergy rods criticalWeight a - S*(2*S) + S^2 at hpos
  change S^2 ≤ _
  nlinarith only [hpos]

theorem estimates_of_segment {d : Fin 28 → Point} {σ : ℝ} (Z : Realization d σ)
    (hσ : σ < upperRadius) (G : Segment Z) (hprice : G.Price) : Estimates Z := by
  let a := harmonicNodes Z.θ
  let D := ∑ i, G.shift i^2
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ targetVarianceGap rods criticalWeight a radius (2/25) := by
    change D/400000 ≤ targetVarianceGap rods criticalWeight a radius (2/25) at hprice
    linarith
  have hw (e : Fin 113) := (weight_positive e).le
  have hlen := weightedRodLength_pos_of_variance_gap rods criticalWeight a radius_pos
    (by norm_num) weight_positive weight_sum hv
  have hwork := harmonic_flow_upper rods criticalWeight a Z.z boundaryNodes hw Z.anchors
    (free_balance Z.θ) (fun e => (Z.rod e).trans hσ.le)
  have hgap := target_variance_flow_gap rods criticalWeight a radius_pos hw weight_sum
    (fun e => Candidate.ChordBudget.harmonic_penalty Z.θ e Z.chords)
  have bound := angular_displacement radius_lt_upperRadius.le hlen hwork (square_mean a) hgap hprice
  have hs (v : Fin 71) (hv : v ∈ boundaryNodes) : sqDist (Z.z v) (criticalNodes v) ≤ D := by
    obtain ⟨j,hj⟩ := anchor_index v hv
    rw [← Z.anchors v hv, ← G.root_anchors v hv, anchor_at _ hj, anchor_at _ hj]
    have h := circle_sq (Z.θ j) (G.start j)
    have hle := Finset.single_le_sum (f := fun i => (Z.θ i-G.start i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    rw [G.squared_displacement] at hle
    exact h.trans hle
  have hu (v : Fin 71) (hv : v ∈ boundaryNodes) : sqNorm (Z.z v)=1 ∧ sqNorm (criticalNodes v)=1 := by
    obtain ⟨j,hj⟩ := anchor_index v hv
    refine ⟨?_,critical_anchors_unit v hv⟩
    rw [← Z.anchors v hv,anchor_at _ hj]
    exact Real.cos_sq_add_sin_sq _
  have he : weightedEnergy rods criticalWeight Z.z ≤ upperRadius^2 := by
    apply weightedEnergy_le _ _ _ _ hw weight_sum
    intro e
    have h := pow_le_pow_left₀ (length_nonneg _) ((Z.rod e).trans hσ.le) 2
    rwa [length_sq] at h
  refine ⟨hv,D,bound,displacement_energy _ _ _ Candidate.Reaction.reaction he root_energy Candidate.Reaction.reaction_nonneg
    (Candidate.Reaction.total_reaction Candidate.CenterEquilibrium.balanced) (Candidate.Reaction.radial_force Candidate.CenterEquilibrium.balanced)
    (fun v hv => by simp [Candidate.Reaction.reaction,hv]) hu hs,?_⟩
  intro v hv
  apply Real.le_sqrt_of_sq_le
  rw [length_sq]
  exact hs v hv

open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization

namespace OriginalFaces

variable {d : Fin 28 → Point} {C : BoundaryCycle d} (F : OriginalFaces C)

/-- The origin rotation is chosen from the actual root anchor, in turns.
It preserves every competitor center norm and every length at the original σ. -/
def rootPhase := Candidate.AnchorChart.initial (Candidate.AnchorChart.rootAnchor 0)/(2*Real.pi)-F.turns 0

def rootSegment (hn : NormalizedCover d upperRadius) {σ : ℝ}
    (hc : covers 28 d σ) (hu : σ < upperRadius) :
    Segment ((F.contactLayout hn F.rootPhase).realize hc hu) where
  gaps := F.gap
  gap_cap := fun i => ((F.gap_domain hn).1 i).2
  gap_sum := (F.gap_domain hn).2
  angle := by
    funext i
    let a := Candidate.AnchorChart.initial (Candidate.AnchorChart.rootAnchor 0)
    let f (n : ℕ) := 2*Real.pi*F.turns n
    have hgap : F.gap = fun j => f (j.val+1)-f j.val := by
      funext j
      dsimp [gap,f]
      ring
    change 2*Real.pi*(F.turns i.val+F.rootPhase)=Candidate.GapChart.lift a F.gap i
    rw [hgap,Candidate.GapChart.lift_differences]
    dsimp [a,f,rootPhase]
    field_simp [Real.pi_ne_zero]
    ring

theorem competitor_bounds_of_price (hn : NormalizedCover d upperRadius) {σ : ℝ}
    (hc : covers 28 d σ) (hu : σ < upperRadius) (hprice : (F.rootSegment hn hc hu).Price) :
    radius ≤ σ ∧ ∀ i, length (d i)<24/25 :=
  realization_bounds _ (estimates_of_segment _ hu (F.rootSegment hn hc hu) hprice)

end OriginalFaces
end
end DiskCovering.N28.Lower.Classification.CaseCover
