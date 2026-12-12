module

public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.Geometry.Wheel.PolarChordDistance
public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

/-! The common-midpoint lens retains both endpoint rods of each owner.
All angle parameters are real lifts. The identities below include arbitrary
unequal endpoint arc lengths and need no symmetry assumption. -/
namespace DiskCovering.Geometry.Basic.EndpointMidpoint
open DiskCovering.Geometry.UnitDiskVoronoi Wheel.PolarChordDistance
noncomputable section

def midpoint (lo hi : ℝ) : Point := blend (1/2) (boundaryPoint lo) (boundaryPoint hi)
def slack (U a : ℝ) : ℝ := Real.sqrt (U^2-(Real.sin (Real.pi*a))^2)

theorem parallelogram (p q o : Point) :
    sqDist (blend (1/2) p q) o+sqDist p q/4 =
      (sqDist p o+sqDist q o)/2 := by
  dsimp [blend,sqDist]
  ring

theorem lens_squared (lo hi U : ℝ) (o : Point)
    (hlo : sqDist (boundaryPoint lo) o≤U^2)
    (hhi : sqDist (boundaryPoint hi) o≤U^2) :
    0≤U^2-(Real.sin (Real.pi*(hi-lo)))^2 ∧
      sqDist (midpoint lo hi) o≤U^2-(Real.sin (Real.pi*(hi-lo)))^2 := by
  have hp := parallelogram (boundaryPoint lo) (boundaryPoint hi) o
  rw [boundaryPoint_chord_sq] at hp
  have hs : (Real.sin (Real.pi*(lo-hi)))^2=(Real.sin (Real.pi*(hi-lo)))^2 := by
    rw [show Real.pi*(lo-hi)=-(Real.pi*(hi-lo)) by ring,Real.sin_neg,neg_sq]
  rw [hs] at hp
  have hdist : sqDist (midpoint lo hi) o≤U^2-(Real.sin (Real.pi*(hi-lo)))^2 := by
    change sqDist (blend (1/2) (boundaryPoint lo) (boundaryPoint hi)) o≤_
    linarith
  exact ⟨(sqNorm_nonneg (vsub (midpoint lo hi) o)).trans hdist,hdist⟩

theorem lens (lo hi U : ℝ) (o : Point)
    (hlo : sqDist (boundaryPoint lo) o≤U^2)
    (hhi : sqDist (boundaryPoint hi) o≤U^2) :
    length (vsub (midpoint lo hi) o)≤slack U (hi-lo) := by
  have h := lens_squared lo hi U o hlo hhi
  apply length_le_of_sq_le (Real.sqrt_nonneg _)
  change sqDist (midpoint lo hi) o≤(Real.sqrt _)^2
  rw [Real.sq_sqrt h.1]
  exact h.2

theorem midpoint_period_one (lo hi : ℝ) : midpoint (lo+1) (hi+1)=midpoint lo hi := by
  simp only [midpoint,boundaryPoint_period_one]

theorem midpoint_polar (lo hi : ℝ) :
    midpoint lo hi=polarPoint (Real.cos (Real.pi*(hi-lo))) (Real.pi*(lo+hi)) := by
  have hlow : 2*Real.pi*lo=Real.pi*(lo+hi)-Real.pi*(hi-lo) := by ring
  have hhigh : 2*Real.pi*hi=Real.pi*(lo+hi)+Real.pi*(hi-lo) := by ring
  apply Prod.ext <;>
    simp only [midpoint,blend,boundaryPoint,polarPoint,hlow,hhigh,
      Real.cos_sub,Real.cos_add,Real.sin_sub,Real.sin_add] <;> ring

theorem common_lens (a₀ a₁ b₀ b₁ U r : ℝ) (oa ob x : Point)
    (ha₀ : sqDist (boundaryPoint a₀) oa≤U^2)
    (ha₁ : sqDist (boundaryPoint a₁) oa≤U^2)
    (hb₀ : sqDist (boundaryPoint b₀) ob≤U^2)
    (hb₁ : sqDist (boundaryPoint b₁) ob≤U^2)
    (hax : length (vsub oa x)≤2*r) (hbx : length (vsub ob x)≤2*r) :
    length (vsub (midpoint a₀ a₁) (midpoint b₀ b₁))≤
      4*r+slack U (a₁-a₀)+slack U (b₁-b₀) := by
  have ha := lens a₀ a₁ U oa ha₀ ha₁
  have hb := lens b₀ b₁ U ob hb₀ hb₁
  have h0 := length_vsub_triangle (midpoint a₀ a₁) oa (midpoint b₀ b₁)
  have h1 := length_vsub_triangle oa x (midpoint b₀ b₁)
  have h2 := length_vsub_triangle x ob (midpoint b₀ b₁)
  rw [length_vsub_swap x ob] at h2
  rw [length_vsub_swap ob (midpoint b₀ b₁)] at h2
  linarith

/-- Exact four-endpoint identity. The first interval is [θ,θ+a] and the
last is [θ+h-b,θ+h], so their common block span is h. -/
theorem midpoint_distance_sq (θ a b h : ℝ) :
    sqDist (midpoint θ (θ+a)) (midpoint (θ+h-b) (θ+h)) =
      4*(Real.cos (Real.pi*((a+b)/2)))^2*
        (Real.sin (Real.pi*(h-(a+b)/2)))^2-
      4*(Real.sin (Real.pi*((a-b)/2)))^2*
        ((Real.sin (Real.pi*(h-(a+b)/2)))^2-
          (Real.sin (Real.pi*((a+b)/2)))^2) := by
  rw [midpoint_polar,midpoint_polar,sqDist_eq,
    sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint]
  let X := Real.pi*((a+b)/2)
  let T := Real.pi*((a-b)/2)
  let δ := Real.pi*(h-(a+b)/2)
  have ha : Real.pi*(θ+a-θ)=X+T := by dsimp [X,T]; ring
  have hb : Real.pi*(θ+h-(θ+h-b))=X-T := by dsimp [X,T]; ring
  have hd : Real.pi*((θ+h-b)+(θ+h))-Real.pi*(θ+(θ+a))=2*δ := by
    dsimp [δ]
    ring
  rw [ha,hb,hd,Real.cos_add,Real.cos_sub,Real.cos_two_mul_eq_one_sub]
  change _=4*(Real.cos X)^2*(Real.sin δ)^2-
    4*(Real.sin T)^2*((Real.sin δ)^2-(Real.sin X)^2)
  have hX := Real.cos_sq_add_sin_sq X
  have hT := Real.cos_sq_add_sin_sq T
  linear_combination 4*(Real.sin δ)^2*(Real.cos X)^2*hT-
    4*(Real.sin T)^2*(Real.sin δ)^2*hX

theorem midpoint_distance_sq_of_lifts (a₀ a₁ b₀ b₁ : ℝ) :
    let a := a₁-a₀
    let b := b₁-b₀
    let h := b₁-a₀
    sqDist (midpoint a₀ a₁) (midpoint b₀ b₁) =
      4*(Real.cos (Real.pi*((a+b)/2)))^2*
        (Real.sin (Real.pi*(h-(a+b)/2)))^2-
      4*(Real.sin (Real.pi*((a-b)/2)))^2*
        ((Real.sin (Real.pi*(h-(a+b)/2)))^2-
          (Real.sin (Real.pi*((a+b)/2)))^2) := by
  simpa only [show a₀+(a₁-a₀)=a₁ by ring,
    show a₀+(b₁-a₀)-(b₁-b₀)=b₀ by ring,
    show a₀+(b₁-a₀)=b₁ by ring,
    show b₁-(b₁-b₀)=b₀ by ring] using
      midpoint_distance_sq a₀ (a₁-a₀) (b₁-b₀) (b₁-a₀)

end
end DiskCovering.Geometry.Basic.EndpointMidpoint
