module

public import DiskCovering.N28.Lower.Classification.FaceBudget
public import DiskCovering.N28.Configuration
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! The full-angle supporting line for a physical interior star. The same
support pays the 27/100 area deficit for both four and five original faces. -/
namespace DiskCovering.N28.Lower.B16.StarArea
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped BigOperators Classical
noncomputable section

def target (t : ℝ) := Real.sin t*(1+Real.cos t)+t/2
private def a : ℝ := 2*Real.pi/5
private def b : ℝ := 4*Real.pi/5

private theorem cosine_values : Real.cos a=(Real.sqrt 5-1)/4 ∧ Real.cos b=(-1-Real.sqrt 5)/4 := by
  have q := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have ca : Real.cos a=(Real.sqrt 5-1)/4 := by
    rw [show a=2*(Real.pi/5) by dsimp [a]; ring,Real.cos_two_mul,Real.cos_pi_div_five]
    nlinarith only [q]
  refine ⟨ca,?_⟩
  rw [show b=2*a by dsimp [a,b]; ring,Real.cos_two_mul,ca]
  nlinarith only [q]

private theorem derivative (x : ℝ) : HasDerivAt target
    (2*(Real.cos x-Real.cos a)*(Real.cos x-Real.cos b)) x := by
  have H := ((Real.hasDerivAt_sin x).mul ((Real.hasDerivAt_cos x).const_add 1)).add
    ((hasDerivAt_id x).div_const 2)
  have he : 2*(Real.cos x-Real.cos a)*(Real.cos x-Real.cos b) =
      Real.cos x*(1+Real.cos x)+Real.sin x*(-Real.sin x)+1/2 := by
    rw [cosine_values.1,cosine_values.2]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Real.sin_sq_add_cos_sq x]
  rw [he]
  exact H

private theorem intervals : 0≤a ∧ a≤b ∧ b≤Real.pi := by
  dsimp [a,b]
  exact ⟨by positivity, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem peak : target a≤187327/100000 := by
  have rt : 2236067/1000000 ≤ Real.sqrt 5 ∧ Real.sqrt 5≤2236068/1000000 := by
    constructor
    · exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    · exact (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have c : 309016/1000000≤Real.cos a ∧ Real.cos a≤309017/1000000 := by
    rw [cosine_values.1]; constructor <;> linarith only [rt.1,rt.2]
  have sine : 0≤Real.sin a := Real.sin_nonneg_of_mem_Icc ⟨intervals.1,intervals.2.1.trans intervals.2.2⟩
  have hsin : Real.sin a≤951058/1000000 := by
    have q := (sq_le_sq₀ (by norm_num : (0:ℝ)≤309016/1000000) (by linarith only [c.1])).2 c.1
    apply (sq_le_sq₀ sine (by norm_num)).1
    linarith only [q,Real.sin_sq_add_cos_sq a]
  have H := mul_le_mul hsin (add_le_add_left c.2 1) (by linarith only [c.1]) (by norm_num)
  dsimp [target,a] at H ⊢
  linarith only [H,Real.pi_lt_d6]

theorem angular_bound {t : ℝ} (ht : t∈Set.Icc (0:ℝ) Real.pi) :
    Real.sin t*(1+Real.cos t) ≤ 187327/100000 - t/2 := by
  have hs := intervals
  have ha : a ∈ Set.Icc (0:ℝ) Real.pi := ⟨hs.1,hs.2.1.trans hs.2.2⟩
  have hb : b ∈ Set.Icc (0:ℝ) Real.pi := ⟨hs.1.trans hs.2.1,hs.2.2⟩
  have mono {l u : ℝ} (H : ∀ x∈Set.Icc l u, 0≤2*(Real.cos x-Real.cos a)*(Real.cos x-Real.cos b)) :
      MonotoneOn target (Set.Icc l u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (by fun_prop [target])
      (fun x _ => (derivative x).hasDerivWithinAt) (fun x hx => H x (interior_subset hx))
  have m1 := mono (l:=0) (u:=a) (by
    intro x hx
    have hxc : x∈Set.Icc (0:ℝ) Real.pi := ⟨hx.1,hx.2.trans ha.2⟩
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.antitoneOn_cos hxc ha hx.2)))
      (sub_nonneg.mpr (Real.antitoneOn_cos hxc hb (hx.2.trans hs.2.1))))
  have m2 : AntitoneOn target (Set.Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (by fun_prop [target]) (fun x _ => (derivative x).hasDerivWithinAt)
    intro x hx
    have hx' : x∈Set.Icc a b := interior_subset hx
    have hxc : x∈Set.Icc (0:ℝ) Real.pi := ⟨ha.1.trans hx'.1,hx'.2.trans hb.2⟩
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr (Real.antitoneOn_cos ha hxc hx'.1))) (sub_nonneg.mpr (Real.antitoneOn_cos hxc hb hx'.2))
  have m3 := mono (l:=b) (u:=Real.pi) (by
    intro x hx
    have hxc : x∈Set.Icc (0:ℝ) Real.pi := ⟨hb.1.trans hx.1,hx.2⟩
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr (Real.antitoneOn_cos ha hxc (hs.2.1.trans hx.1))))
      (sub_nonpos.mpr (Real.antitoneOn_cos hb hxc hx.1)))
  have H : target t≤187327/100000 := by
    by_cases ht1 : t≤a
    · exact (m1 ⟨ht.1,ht1⟩ ⟨ha.1,le_rfl⟩ ht1).trans peak
    by_cases ht2 : t≤b
    · exact (m2 ⟨le_rfl,hs.2.1⟩ ⟨le_of_not_ge ht1,ht2⟩ (le_of_not_ge ht1)).trans peak
    · apply (m3 ⟨le_of_not_ge ht2,ht.2⟩ ⟨hs.2.2,le_rfl⟩ ht.2).trans
      simp only [target,Real.sin_pi,Real.cos_pi,zero_mul,zero_add]
      linarith only [Real.pi_lt_d2]
  dsimp [target] at H
  linarith only [H]

/-- Four or five actual incident faces pay the same deficit from the
equilateral-face area budget. -/
theorem star_loss {n : ℕ} {d : Fin n → Point} {r : ℝ} (hn : NormalizedCover d r) {z : Fin n}
    (hz : z∉unitBoundaryCells d) (hk : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨
      (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) :
    27/100*r^2 ≤ ∑ f : IncidentFace d z,(A*r^2-area f.val) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg r))
    (sum_affine hn hz (-1/2) (187327/100000) (fun t ht => by
      unfold height
      linarith only [angular_bound ht]))
  have h3 : 173205/100000 ≤ Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  rcases hk with hk|hk <;> rw [hk] <;> unfold A <;> norm_num only [Nat.cast_ofNat] <;>
    linarith only [h3, Real.pi_gt_d6]

/-- Actual 16-owner polygon budget, on the original 38-face diagram with
one common radius and without assuming an inner polygon or an annular word. -/
theorem owner_budget_faces {d : Fin 28 → Point} (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius)
    (m : Nat) (hm : m+C.count=54) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hk : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) :
    (∑ i, cross (d (C.owner i)) (d (C.owner (C.next i))))/2 ≤ ((m:ℝ)*A-27/100)*upperRadius^2 := by
  let r := upperRadius
  let loss (f : VoronoiFace d) := A*r^2-area f
  have hhalf : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hc : Fintype.card (VoronoiFace d)=m := by
    rw [Fintype.card_coe]
    have h := Geometry.Radial.BoundaryFaceOrientation.face_count C hn hhalf
    omega
  have hf (f : VoronoiFace d) : 0≤loss f := by
    have H := Classification.FaceBudget.face_bound hn f
    dsimp [loss,area,A,r]
    linarith only [H]
  have split := Fintype.sum_subtype_add_sum_subtype (fun f : VoronoiFace d => z∈f.val) loss
  have rest : 0≤∑ f : {f : VoronoiFace d // z∉f.val}, loss f.val := Finset.sum_nonneg (fun f _ => hf f.val)
  have h := star_loss hn hz hk
  change 27/100*r^2 ≤ ∑ f : IncidentFace d z,loss f.val at h
  have all : 27/100*r^2 ≤ ∑ f : VoronoiFace d,loss f := by linarith only [h,rest,split]
  dsimp only [loss] at all
  rw [Finset.sum_sub_distrib] at all
  simp only [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul] at all
  rw [Classification.FaceBudget.owner_eq_faces C hn hhalf,Finset.sum_div]
  change (∑ f : VoronoiFace d,area f)≤((m:ℝ)*A-27/100)*r^2
  linarith only [all]

theorem owner_budget {d : Fin 28 → Point} (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius)
    (h16 : C.count=16) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hk : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) :
    (∑ i, cross (d (C.owner i)) (d (C.owner (C.next i))))/2 ≤ (38*A-27/100)*upperRadius^2 :=
  owner_budget_faces C hn 38 (by omega) hz hk

/-- The low-degree alternative and its original polygon deficit are obtained
for every 28-site, 16-owner normalized competitor. Private points are used
at the smaller radius at which this competitor really covers. -/
theorem flat_or_low {d : Fin 28 → Point} {σ : ℝ} (C : BoundaryCycle d)
    (hn : NormalizedCover d upperRadius) (hσ : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (h16 : C.count=16) :
    (∀ z∉unitBoundaryCells d, 6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card) ∨
    ∃ z∉unitBoundaryCells d,
      ((Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) ∧
      (∑ i, cross (d (C.owner i)) (d (C.owner (C.next i))))/2 ≤ (38*A-27/100)*upperRadius^2 := by
  classical
  by_cases H : ∀ z∉unitBoundaryCells d, 6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card
  · exact Or.inl H
  · push Not at H
    obtain ⟨z,hz,hdeg⟩ := H
    have h4 := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four hσ hp z hz
    have hk : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5 := by omega
    exact Or.inr ⟨z,hz,hk,owner_budget C hn h16 hz hk⟩

end
end DiskCovering.N28.Lower.B16.StarArea
