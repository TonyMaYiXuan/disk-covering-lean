module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
Area bounds on the actual faces of an interior star. Each triangle uses
its original Voronoi witness. An affine bound in the angle can be summed
using the full turn at the same interior site.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open DiskCovering.Geometry.Basic (cross dot length length_sq sqNorm vsub)

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section

def A : ℝ := 3 * Real.sqrt 3 / 4

def height (t : ℝ) := Real.sin t * (1 + Real.cos t)
def slope (a : ℝ) := 2 * (Real.cos a)^2 + Real.cos a - 1
private def tilted (a x : ℝ) := height x - slope a * x

private theorem derivative (a x : ℝ) : HasDerivAt (tilted a)
    ((Real.cos x-Real.cos a)*(1+2*(Real.cos x+Real.cos a))) x := by
  have h := ((Real.hasDerivAt_sin x).mul ((Real.hasDerivAt_cos x).const_add 1)).sub
    ((hasDerivAt_id x).const_mul (slope a))
  have he : Real.cos x*(1+Real.cos x)+Real.sin x*(-Real.sin x) - slope a*1 =
      (Real.cos x-Real.cos a)*(1+2*(Real.cos x+Real.cos a)) := by
    unfold slope
    nlinarith only [Real.sin_sq_add_cos_sq x]
  rw [← he]
  exact h

/-- At angles at most π/3 the second factor in the derivative of the
tilted height is nonnegative on the entire physical angle interval. -/
theorem supporting {a x : ℝ} (ha : a∈Set.Icc (0:ℝ) (Real.pi/3))
    (hx : x∈Set.Icc (0:ℝ) Real.pi) : height x ≤ height a+slope a*(x-a) := by
  have hp : a≤Real.pi := ha.2.trans (by linarith only [Real.pi_pos])
  have ha' : a∈Set.Icc (0:ℝ) Real.pi := ⟨ha.1,hp⟩
  have h3 : Real.pi/3∈Set.Icc (0:ℝ) Real.pi := by constructor <;> linarith only [Real.pi_pos]
  have hc := Real.antitoneOn_cos ha' h3 ha.2
  rw [Real.cos_pi_div_three] at hc
  have coeff (t : ℝ) : 0≤1+2*(Real.cos t+Real.cos a) := by linarith only [hc,Real.neg_one_le_cos t]
  have hpeak : tilted a x≤tilted a a := by
    by_cases hxa : x≤a
    · have mono : MonotoneOn (tilted a) (Set.Icc 0 a) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (by fun_prop [tilted,height])
          (fun t _ => (derivative a t).hasDerivWithinAt)
        intro t ht
        have ht' : t∈Set.Icc (0:ℝ) a := interior_subset ht
        exact mul_nonneg (sub_nonneg.mpr (Real.antitoneOn_cos ⟨ht'.1,ht'.2.trans hp⟩ ha' ht'.2)) (coeff t)
      exact mono ⟨hx.1,hxa⟩ ⟨ha.1,le_rfl⟩ hxa
    · have anti : AntitoneOn (tilted a) (Set.Icc a Real.pi) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (by fun_prop [tilted,height])
          (fun t _ => (derivative a t).hasDerivWithinAt)
        intro t ht
        have ht' : t∈Set.Icc a Real.pi := interior_subset ht
        exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (Real.antitoneOn_cos ha' ⟨ha.1.trans ht'.1,ht'.2⟩ ht'.1)) (coeff t)
      exact anti ⟨le_rfl,hp⟩ ⟨le_of_not_ge hxa,hx.2⟩ (le_of_not_ge hxa)
  unfold tilted at hpeak
  linarith only [hpeak]

theorem one_triangle {n : ℕ} {d : Fin n → Point} {r : ℝ} (hn : NormalizedCover d r)
    {z : Fin n} (f : IncidentFace d z) :
    |cross (ray₀ f) (ray₁ f)| / 2 ≤ r^2*(Real.sin (faceAngle f)*(1+Real.cos (faceAngle f))) := by
  let u := ray₀ f
  let v := ray₁ f
  let t := faceAngle f
  have ht : 0<t ∧ t<Real.pi := angle_pos_lt_pi_of_cross_ne (face_cross_ne hn f)
  have hx : Real.cos t<1 := by simpa using Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨ht.1.le,ht.2.le⟩ ht.1
  have hsin : 0≤Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨ht.1.le,ht.2.le⟩
  have he : (oppositeLength f)^2=(length u)^2+(length v)^2-2*(length u*length v*Real.cos t) := by
    rw [show length u*length v*Real.cos t=dot u v from (gram u v).symm]
    simp only [oppositeLength,length_sq,u,v,ray₀,ray₁,sqNorm,vsub,dot]
    ring
  have hle : 2*length u*length v*(1-Real.cos t) ≤ (oppositeLength f)^2 := by
    rw [he]; nlinarith only [sq_nonneg (length u-length v)]
  have rr := radius_bound hn f
  have hr2 := mul_self_le_mul_self rr.1 rr.2
  have hside : (oppositeLength f)^2 ≤ 4*r^2*(Real.sin t)^2 := by
    rw [opposite_sine hn f]
    change (2*faceRadius f*Real.sin t)^2≤_
    nlinarith only [mul_le_mul_of_nonneg_right hr2 (sq_nonneg (Real.sin t))]
  have sqid : 4*r^2*(Real.sin t)^2 = 4*r^2*(1+Real.cos t)*(1-Real.cos t) := by
    linear_combination (4*r^2)*(Real.sin_sq_add_cos_sq t)
  have prod : length u*length v ≤ 2*r^2*(1+Real.cos t) := by
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr hx)).mp
    rw [sqid] at hside
    linarith only [hle.trans hside]
  have hcross : |cross u v| = length u*length v*Real.sin t := by
    by_cases h : 0≤cross u v
    · rw [abs_of_nonneg h]; exact cross_eq_of_nonneg h
    · rw [abs_of_neg (lt_of_not_ge h), cross_eq_of_nonpos (le_of_not_ge h), neg_neg]
      rfl
  change |cross u v|/2 ≤ _
  rw [hcross]
  linarith only [mul_le_mul_of_nonneg_right prod hsin]

def area {n : ℕ} {d : Fin n → Point} (f : VoronoiFace d) :=
  (∑ e ∈ directedEdges (positiveTriangle f), cross (d e.1) (d e.2))/2

theorem area_at_site {n : ℕ} {d : Fin n → Point} {r : ℝ} (hn : NormalizedCover d r)
    {z : Fin n} (f : IncidentFace d z) : area f.val ≤ |cross (ray₀ f) (ray₁ f)|/2 := by
  let t := positiveTriangle f.val
  have ht := positiveTriangle_valid hn f.val
  have ab : (t.a,t.b)≠(t.b,t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have ac : (t.a,t.b)≠(t.c,t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have bc : (t.b,t.c)≠(t.c,t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have hshape : t.vertices={z,other f 0,other f 1} := (positiveTriangle_vertices _).trans (face_eq f)
  have disj {i : Fin n} (hi : i∈t.vertices) : i=z ∨ i=other f 0 ∨ i=other f 1 := by
    rw [hshape] at hi; simpa only [Finset.mem_insert,Finset.mem_singleton] using hi
  have perm (i j k : Fin n) (hi : i∈t.vertices) (hj : j∈t.vertices) (hk : k∈t.vertices) :
      cross (d i) (d j) + cross (d j) (d k) + cross (d k) (d i) ≤ |cross (ray₀ f) (ray₁ f)| := by
    have h0 := abs_nonneg (cross (ray₀ f) (ray₁ f))
    have h1 := le_abs_self (cross (ray₀ f) (ray₁ f))
    have h2 := neg_le_abs (cross (ray₀ f) (ray₁ f))
    rcases disj hi with rfl|rfl|rfl <;> rcases disj hj with rfl|rfl|rfl <;> rcases disj hk with rfl|rfl|rfl
    all_goals
      dsimp [ray₀,ray₁,vsub,cross] at h0 h1 h2 ⊢
      linarith only [h0,h1,h2]
  unfold area
  apply div_le_div_of_nonneg_right _ (by norm_num)
  change (∑ e ∈ directedEdges t,cross (d e.1) (d e.2))≤_
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,ab,ac,bc,
    or_self,not_false_eq_true,Finset.sum_singleton]
  simpa only [add_assoc] using perm t.a t.b t.c (by simp [FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    (by simp [FiniteComplex.FiniteLinkEuler.Triangle.vertices]) (by simp [FiniteComplex.FiniteLinkEuler.Triangle.vertices])

theorem sum_affine {n : Nat} {d : Fin n → Point} {r : ℝ} (hn : NormalizedCover d r)
    {z : Fin n} (hz : z∉unitBoundaryCells d) (p b : ℝ)
    (h : ∀ t∈Set.Icc (0:ℝ) Real.pi,height t≤b+p*t) :
    ((DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card*(A-b)-p*(2*Real.pi))*r^2 ≤
      ∑ f : IncidentFace d z,(A*r^2-area f.val) := by
  have step (f : IncidentFace d z) : area f.val≤r^2*(b+p*faceAngle f) :=
    ((area_at_site hn f).trans (one_triangle hn f)).trans
      (mul_le_mul_of_nonneg_left (h _ (angle_mem_Icc _ _)) (sq_nonneg r))
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => step f)
  have ht := angle_sum_eq_two_pi hn hz
  have hf := incident_card_eq_neighbor_card hn hz
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hf] at H
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hf]
  linarith only [H]

/-- At least eight incident faces spend more than 0.735 of the
equilateral-face area budget, in units of the squared covering radius. -/
theorem eight_le_loss {n : Nat} {d : Fin n → Point} {r : ℝ} (hn : NormalizedCover d r)
    {z : Fin n} (hz : z ∉ unitBoundaryCells d)
    (hdeg : 8 ≤ (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card) :
    (7354/10000 : ℝ) * r^2 ≤ ∑ f : IncidentFace d z, (A * r^2 - area f.val) := by
  let a : ℝ := Real.pi / 4
  let p := slope a
  let b := height a - p * a
  have ha : a ∈ Set.Icc (0 : ℝ) (Real.pi / 3) := by
    dsimp [a]
    exact ⟨by positivity, by linarith only [Real.pi_pos]⟩
  have hc : p = Real.sqrt 2 / 2 := by
    dsimp [p, slope, a]
    rw [Real.cos_pi_div_four]
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hh : height a = (1 + Real.sqrt 2) / 2 := by
    dsimp [height, a]
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hs₂ : Real.sqrt 2 ≤ 1414214/1000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs₃ : 1732050/1000000 ≤ Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hbase : (7354/10000 : ℝ) ≤ 8 * (A - height a) := by
    rw [hh]
    unfold A
    linarith only [hs₂, hs₃]
  have hcoef : 0 ≤ A - b := by
    dsimp only [b]
    have hp : 0 ≤ p := by rw [hc]; positivity
    linarith only [hbase, mul_nonneg hp ha.1]
  have hdeg' : (8 : ℝ) ≤ (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card := by exact_mod_cast hdeg
  have hmin := mul_le_mul_of_nonneg_right hdeg' hcoef
  have hturn : 8 * a = 2 * Real.pi := by dsimp [a]; ring
  have hbudget : (7354/10000 : ℝ) ≤
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card * (A - b) - p * (2 * Real.pi) := by
    calc
      _ ≤ 8 * (A - height a) := hbase
      _ = 8 * (A - b) - p * (2 * Real.pi) := by rw [← hturn]; dsimp only [b]; ring
      _ ≤ _ := sub_le_sub_right hmin _
  exact (mul_le_mul_of_nonneg_right hbudget (sq_nonneg r)).trans
    (sum_affine hn hz p b (fun t ht => by dsimp only [b, p]; linarith only [supporting ha ht]))

end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
