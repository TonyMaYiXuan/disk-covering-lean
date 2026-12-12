module

public import DiskCovering.N24.Lower.Candidate.Incidences
public import DiskCovering.N24.Lower.Candidate.Fourier
public import DiskCovering.N24.Lower.Candidate.Response
public import DiskCovering.Geometry.Basic.Rotation
public import DiskCovering.Energy.Graph.Stationarity

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open Geometry.Basic (Rotation dot length length_nonneg length_sq vsub)
open DiskCovering.Energy.Harmonic (harmonic_variance_lower_bound targetVarianceGap_zero_of_contacts weightedRodLength_pos_of_targetVarianceGap)
open DiskCovering.Energy.Graph (divergence weightedForce)
open scoped BigOperators Matrix
open DiskCovering.Energy.Harmonic.HarmonicFourier DiskCovering.Energy.Analytic.CosinePolynomial
noncomputable section

def extended (T : Response) := DiskCovering.Energy.Harmonic.DirichletResponse.fullResponse T

def harmonic (T : Response) (θ : Anchor → ℝ) : Vertex → Point :=
  realization (extended T) θ

def ground : Finset Vertex := Finset.univ.image (Fin.castAdd 43 : Anchor → Vertex)

def reaction (T : Response) (θ : Anchor → ℝ) (v : Vertex) : Point :=
  divergence (fun e => (edges e).1) (fun e => (edges e).2)
    (weightedForce edges criticalWeight (harmonic T θ)) v

def Balanced (T : Response) : Prop :=
  DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian edges criticalWeight * T +
    DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock edges criticalWeight = 0

theorem free_reaction {T : Response} (hT : Balanced T) (θ : Anchor → ℝ) (i : Fin 43) :
    reaction T θ (Fin.natAdd 15 i) = (0,0) :=
  DiskCovering.Energy.Harmonic.DirichletResponse.response_balance edges criticalWeight T hT θ i

theorem root_tight_of_alignment {T : Response} {θ : Anchor → ℝ} (q : Rotation)
    (hq : ∀ v, harmonic T θ v = q.apply (criticalNodes v)) (e : Rod) :
    sqDist (harmonic T θ (edges e).1) (harmonic T θ (edges e).2) = radius^2 := by
  rw [hq,hq,q.sqDist_apply,all_rods_tight]

/-- The moment of the exact reaction about each boundary ray. -/
def TangentialBalance (T : Response) (θ : Anchor → ℝ) :=
  ∀ i : Anchor, Real.cos (θ i) * (reaction T θ (Fin.castAdd 43 i)).2 -
    Real.sin (θ i) * (reaction T θ (Fin.castAdd 43 i)).1 = 0

theorem first_zero {T : Response} (hT : Balanced T) {θ : Anchor → ℝ}
    (hsum : ∑ e, criticalWeight e = 1)
    (hcontact : ∀ e, sqDist (harmonic T θ (edges e).1) (harmonic T θ (edges e).2) = radius^2)
    (hb : TangentialBalance T θ) (h : Anchor → ℝ) :
    first rawFrequencyReal (trueCoefficients criticalWeight T radius) θ h = 0 := by
  have hwork (v : Vertex) : dot (reaction T θ v) (velocity (extended T) θ h v) = 0 := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) v
    · have hv : velocity (extended T) θ h (Fin.castAdd 43 i) =
          (h i * (-Real.sin (θ i)), h i * Real.cos (θ i)) :=
        DiskCovering.Energy.Harmonic.HarmonicFourier.fullResponse_anchor_velocity (fun x y => T x y) θ h i
      rw [hv, DiskCovering.Energy.Harmonic.HarmonicFourier.dot_tangent, hb i, mul_zero]
    · rw [free_reaction hT]
      simp [dot]
  have hz := targetVariance_line_zero_deriv edges criticalWeight (extended T) θ h radius (1/10)
    hcontact hwork
  have hd := ((evaluate_line_deriv rawFrequencyReal
    (trueCoefficients criticalWeight T radius) θ h 0).add_const (((1/10 : ℝ)-1)*radius^2))
  have he : (fun s : ℝ => potential criticalWeight T radius (line θ h s)) =
      (fun s => evaluate rawFrequencyReal (trueCoefficients criticalWeight T radius) (line θ h s)
        + ((1/10:ℝ)-1)*radius^2) := by
    funext s
    exact potential_eq _ _ _ _ DiskCovering.N24.Root.radius_pos.ne' hsum
  change HasDerivAt (fun s : ℝ => potential criticalWeight T radius (line θ h s)) 0 0 at hz
  rw [he] at hz
  simpa only [line_zero] using hd.unique hz

/-- The variable bounds produced by the integer checker are on the enlarged
signed-gap simplex. The barycentric vector is shared by all ninety rods. -/
structure WholeSimplex (T : Response) : Prop where
  rodSquared : ∀ (base : ℝ) (x : Anchor → ℝ), (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
    ∀ e, let θ := GapChart.lift base (fun i => GapChart.cap - GapChart.deficit*x i)
         sqDist (harmonic T θ (edges e).1) (harmonic T θ (edges e).2) ≤ (9/2)*radius^2
  curvature : ∀ (base : ℝ) (x : Anchor → ℝ), (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
    ∀ (v : Anchor → ℝ), v 0 = 0 →
      (∑ i, v i^2)/20000 ≤ second rawFrequencyReal (trueCoefficients criticalWeight T radius)
        (GapChart.lift base (fun j => GapChart.cap-GapChart.deficit*x j)) v

theorem whole_segment {T : Response} (whole : WholeSimplex T) {g h : Anchor → ℝ}
    (hg : ∀ j, g j ≤ GapChart.cap) (hh : ∀ j, h j ≤ GapChart.cap)
    (hsg : ∑ j, g j = 2*Real.pi) (hsh : ∑ j, h j = 2*Real.pi) (a : ℝ) :
    let d := fun i => GapChart.lift a h i-GapChart.lift a g i
    ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i, d i^2)/20000 ≤ second rawFrequencyReal
      (trueCoefficients criticalWeight T radius) (line (GapChart.lift a g) d t) d := by
  intro d t ht
  obtain ⟨hu,hs⟩ := GapChart.segment_gaps g h t ht hg hh hsg hsh
  obtain ⟨x,hx,h1,he⟩ := GapChart.simplex_coordinates _ hu hs
  have hd : d 0 = 0 := by simp [d,GapChart.lift]
  have hc := whole.curvature a x hx h1 d hd
  have equality := funext he
  dsimp only [d]
  rw [GapChart.line_lift,equality]
  exact hc

theorem variance_condition {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hsq : x^2 ≤ (9/2)*r^2) :
    (1/10 : ℝ)*(x+r)^2 ≤ r^2 := by
  have hu : x ≤ (43/20)*r := (sq_le_sq₀ hx (by positivity)).mp (by nlinarith [sq_nonneg r])
  have hsq' := (sq_le_sq₀ (add_nonneg hx hr.le) (by positivity : 0 ≤ (63/20)*r)).mpr
    (show x+r ≤ (63/20)*r by linarith)
  nlinarith [sq_nonneg r]

/-- Composition for a concrete boundary model, given the exact stationary
realization and the curved Bernstein inequality on its complete signed simplex. -/
theorem sharpLower {T : Response} (hT : Balanced T) (whole : WholeSimplex T)
    {ρ : ℝ} (z : Physical ρ) (g : Anchor → ℝ) (q : Rotation)
    (hg : ∀ i, g i ≤ GapChart.cap) (hsg : ∑ i, g i = 2*Real.pi)
    (hroot : ∀ v, harmonic T (GapChart.lift (z.turn 0) g) v = q.apply (criticalNodes v))
    (hb : TangentialBalance T (GapChart.lift (z.turn 0) g)) : radius ≤ ρ := by
  by_contra! smaller
  have hw := fun e => (weight_positive e).le
  have hsum := weight_sum
  have hu : ρ ≤ 245301651/1000000000 := smaller.le.trans DiskCovering.N24.Root.radius_lt_upper.le
  let θ := GapChart.lift (z.turn 0) g
  let d := fun i => z.turn i.val - θ i
  have hd : d = (fun i : Anchor => GapChart.lift (z.turn 0) z.gaps i-θ i) := by
    funext i
    rw [z.lift_eq]
  have htight := root_tight_of_alignment q hroot
  have hcrit := first_zero hT hsum htight hb d
  have hseg := whole_segment whole hg (fun i => (z.gap_bound i).trans (GapChart.angular_upper hu))
    hsg (GapChart.sum_of_angleLift z.turn z.period) (z.turn 0)
  have hcurv : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∑ i, d i^2)/20000 ≤ second rawFrequencyReal (trueCoefficients criticalWeight T radius)
        (line θ d t) d := by
    rw [hd]
    exact hseg
  have hm := DiskCovering.N24.Lower.Energy.CosineQuadraticLower.line_lower rawFrequencyReal (trueCoefficients criticalWeight T radius)
    θ d ((∑ i, d i^2)/20000) hcurv
  have endpoint : line θ d 1 = (fun i : Anchor => z.turn i.val) := by
    funext i
    simp [line,d]
  rw [endpoint,hcrit] at hm
  have hzero := targetVarianceGap_zero_of_contacts edges criticalWeight (harmonic T θ) radius
    (1/10) hsum htight
  change potential criticalWeight T radius θ = 0 at hzero
  rw [potential_eq _ _ _ _ DiskCovering.N24.Root.radius_pos.ne' hsum] at hzero
  let realAngles := fun i : Anchor => z.turn i.val
  have hgap : 0 ≤ potential criticalWeight T radius realAngles := by
    rw [potential_eq _ _ _ _ DiskCovering.N24.Root.radius_pos.ne' hsum]
    have hn : 0 ≤ ∑ i, d i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    dsimp [realAngles]
    linarith
  have anchorEq (v : Vertex) (hv : v ∈ ground) : harmonic T realAngles v = z.nodes v := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact (DiskCovering.Energy.Harmonic.DirichletResponse.realization_anchor T realAngles i).trans (z.anchor i).symm
  have freeEq (v : Vertex) (hv : v ∉ ground) : reaction T realAngles v = (0,0) := by
    revert hv
    refine Fin.addCases (fun i h => ?_) (fun i _ => free_reaction hT realAngles i) v
    exact (h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
  obtain ⟨x,hx,h1,he⟩ := z.simplex hu
  have hθ : realAngles = GapChart.lift (z.turn 0) (fun i => GapChart.cap-GapChart.deficit*x i) := by
    rw [←funext he]
    funext i
    exact (z.lift_eq i).symm
  have capRod (e : Rod) := whole.rodSquared (z.turn 0) x hx h1 e
  have cond (e : Rod) : (1/10:ℝ)*(length (vsub (harmonic T realAngles (edges e).1)
      (harmonic T realAngles (edges e).2))+radius)^2 ≤ radius^2 := by
    apply variance_condition (length_nonneg _) DiskCovering.N24.Root.radius_pos
    rw [length_sq,hθ]
    exact capRod e
  have hpos := weightedRodLength_pos_of_targetVarianceGap edges criticalWeight (harmonic T realAngles)
    DiskCovering.N24.Root.radius_pos (by norm_num : (1/10:ℝ)<1) hw hsum hgap
  exact (not_le.mpr smaller) (harmonic_variance_lower_bound edges criticalWeight
    (harmonic T realAngles) z.nodes ground DiskCovering.N24.Root.radius_pos hw hsum anchorEq freeEq cond hgap hpos z.rods)

theorem sharpLower_of_exactResponse (whole : WholeSimplex exactResponse)
    {ρ : ℝ} (z : Physical ρ) (g : Anchor → ℝ) (q : Rotation)
    (hg : ∀ i, g i ≤ GapChart.cap) (hsg : ∑ i, g i = 2*Real.pi)
    (hroot : ∀ v, harmonic exactResponse (GapChart.lift (z.turn 0) g) v = q.apply (criticalNodes v))
    (hb : TangentialBalance exactResponse (GapChart.lift (z.turn 0) g)) : radius ≤ ρ :=
  sharpLower response_equation whole z g q hg hsg hroot hb

end
end DiskCovering.N24.Lower.Candidate
