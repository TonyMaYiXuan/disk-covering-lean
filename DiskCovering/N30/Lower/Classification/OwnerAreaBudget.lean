module

public import DiskCovering.N30.Lower.Classification.FewCenters
public import DiskCovering.N30.Lower.B16.TwoFiveStars
public import DiskCovering.N30.Lower.B16.Individual.AreaCap
meta import DiskCovering.N30.Lower.Classification.FewCenters
meta import DiskCovering.N30.Lower.B16.TwoFiveStars
meta import DiskCovering.N30.Lower.B16.Individual.AreaCap
public import DiskCovering.N30.Lower.Classification.SupportTable
meta import DiskCovering.N30.Lower.Classification.SupportTable

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerAreaBudget
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)

open B16.StarFaceGeometry B16.TwoFiveStars B16.StarAngleSupport
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def flux := ∑ i : Fin D.B, cross (D.center (D.boundary.owner i))
  (D.center (D.boundary.owner (D.boundary.next i)))

theorem positive_radius : 0 < D.rho := by
  let i : Fin D.B := ⟨0,D.boundary.count_pos⟩
  exact (Real.sin_pos_of_pos_of_lt_pi (D.halfArc_pos i)
    ((D.halfArc_lt_pi_div_six i).trans (by linarith [Real.pi_pos]))).trans_le
    (D.halfArc_sine_le i)

theorem face_flux_eq (f : D.Face) :
    ∑ e ∈ directedEdges (positiveTriangle f), cross (D.center e.1) (D.center e.2) =
      (2*D.rho^2)*area f D.rho := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hab : (t.a,t.b) ≠ (t.b,t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have hac : (t.a,t.b) ≠ (t.c,t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have hbc : (t.b,t.c) ≠ (t.c,t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have hm : ∀ v ∈ t.vertices, v ∈ f.val := fun _ h => positiveTriangle_vertices f ▸ h
  have ha := hm t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have hb := hm t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have hc := hm t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  rw [named_area ha hb hc ht.1.1 ht.2.2.1.symm ht.2.1.1,
    abs_of_pos (positiveTriangle_positive D.normalizedCover f)]
  change (∑ e ∈ directedEdges t, _) = _
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton]
  have hr := positive_radius D
  field_simp [hr.ne']
  dsimp [orient,cross,vsub]
  ring

theorem flux_eq : flux D = (2*D.rho^2) * ∑ f : D.Face, area f D.rho := by
  let wt := fun e : Fin D.m × Fin D.m => cross (D.center e.1) (D.center e.2)
  have H := sum_faces_eq_boundary (Finset.univ : Finset D.Face)
    (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt,cross]; ring)
  rw [(diagram_faces D).1,outerEdges,Finset.sum_image] at H
  · change _ = flux D at H
    rw [←H,Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => face_flux_eq D f
  · intro i _ j _ h
    exact D.boundary.owner_injective (congrArg Prod.fst h)

/-- The entire polygon uses each original positively oriented triangle once. -/
theorem total_tax_eq :
    (∑ f : D.Face, tax D.rho f) =
      (D.faces.card : ℝ)*maximumArea - ∑ f : D.Face, area f D.rho := by
  have hc : Fintype.card D.Face=D.faces.card := Fintype.card_coe _
  rw [← hc]
  simp only [tax, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem maximum_upper : maximumArea < 12990382/10000000 := by
  have h : Real.sqrt 3 < (17320509/10000000 : ℝ) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      Real.sqrt_nonneg 3]
  unfold maximumArea
  linarith

theorem normalized_area_floor {b : Nat} (hB : D.B=b) (bl : 15≤b) (bu : b≤19)
    (hU : D.rho<upperRadius) :
    ((support b).floor : ℝ) < ∑ f : D.Face, area f D.rho := by
  let i : Fin 5 := ⟨b-15,by omega⟩
  have hc : valid b=true := by simpa only [i,show 15+(b-15)=b by omega] using rows i
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hcheck,hs,hq,hf,ht⟩ := hc
  have H := priced_boundary_flux hcheck hs hq D hU
  change ((support b).slope : ℝ)*(2*Real.pi) ≤ flux D + (D.B : ℝ)*((support b).offset : ℝ) at H
  rw [hB,flux_eq D] at H
  have ht' : 2*upperRadius^2*((support b).floor : ℝ)+(b:ℝ)*((support b).offset : ℝ) <
      ((support b).slope : ℝ)*(2*(3141592/1000000)) := by
    change 2*(upperRadiusQ:ℝ)^2*_+_ < _
    have bound := (Rat.cast_lt (K := ℝ)).mpr ht
    push_cast at bound
    norm_num at bound ⊢
    exact bound
  have hπ := mul_le_mul_of_nonneg_left (show 2*(3141592/1000000 : ℝ) ≤ 2*Real.pi by
    linarith only [Real.pi_gt_d6]) (Rat.cast_nonneg.mpr (by linarith : 0≤(support b).slope))
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D.radius_nonneg hU.le 2)
    (Rat.cast_nonneg.mpr hf)
  have hpos := positive_radius D
  apply (mul_lt_mul_iff_right₀ (show 0 < 2*D.rho^2 by positivity)).mp
  linarith only [H,ht',hπ,hu]

theorem deficit_budget {b : Nat} (hB : D.B=b) (bl : 15≤b) (bu : b≤19)
    (hU : D.rho<upperRadius) :
    (∑ f : D.Face, tax D.rho f) < (deficitCap D.m b : ℝ) := by
  rw [total_tax_eq D]
  have he := (diagram_faces D).2
  have hcnt : D.faces.card = 2*D.m-b-2 := by omega
  have ha := mul_le_mul_of_nonneg_left maximum_upper.le (Nat.cast_nonneg D.faces.card)
  have hf := normalized_area_floor D hB bl bu hU
  unfold deficitCap
  push_cast
  rw [←hcnt]
  linarith only [ha,hf]

end
end DiskCovering.N30.Lower.Classification.OwnerAreaBudget
