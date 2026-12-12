module

public import DiskCovering.N23.Lower.Classification.FaceArea
public import DiskCovering.N23.Lower.Geometry.FixedFiveStar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
public import DiskCovering.Geometry.FiniteComplex.FiniteSubcomplexFilling

@[expose] public section

/-! Local B13 losses on the original Voronoi face family.  The full star
angle is obtained from `VoronoiPositiveStar.angle_sum_eq_two_pi`; it is
never an extra premise.  Overlapping stars use each physical face once.
The only finite data below are actual incidence, degree and adjacency. -/
namespace DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (adjacent_five_star_union_card degree faceArea faceArea_eq faceRadius_equidistant faceRadius_le_U faceRadius_nonneg starFaces starFaces_card starFaces_inter_card)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)
open Root (U U_pos)
open DiskCovering.Geometry.Basic (vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.N23.Lower.Geometry.B13StarLoss DiskCovering.N23.Lower.Geometry.B13FanPrice
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

/-- The angle of a physical face at a physical site, extended by zero
off that site's actual star. -/
def starAngle (a : Fin D.m) (f : D.Face) : ℝ :=
  if h : a ∈ f.val then DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.faceAngle ⟨f,h⟩ else 0

theorem starAngle_of_mem {a : Fin D.m} {f : D.Face} (ha : a ∈ f.val) :
    (starAngle D) a f = DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.faceAngle ⟨f,ha⟩ := by
  simp only [starAngle, dite_eq_left ha]

theorem starAngle_of_not_mem {a : Fin D.m} {f : D.Face} (ha : a ∉ f.val) :
    (starAngle D) a f = 0 := by simp only [starAngle, dite_eq_right ha]

theorem mem_starFaces (a : Fin D.m) (f : D.Face) :
    f ∈ D.starFaces a ↔ a ∈ f.val := by simp only [starFaces, Finset.mem_filter,
      Finset.mem_univ, true_and]

theorem starAngle_eq {a b c : Fin D.m} {f : D.Face}
    (ha : a ∈ f.val) (hb : b ∈ f.val) (hc : c ∈ f.val)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (starAngle D) a f = angle (vsub (D.center b) (D.center a))
      (vsub (D.center c) (D.center a)) := by
  rw [(starAngle_of_mem D) ha]
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.faceAngle_eq_of_vertices ⟨f,ha⟩ hab.symm hac.symm hbc
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three D.normalizedCover f
      hab hac hbc ha hb hc)

theorem starAngle_nonneg (a : Fin D.m) (f : D.Face) : 0 ≤ (starAngle D) a f := by
  unfold starAngle
  split_ifs
  · exact (angle_mem_Icc _ _).1
  · exact le_rfl

theorem star_angle_sum {a : Fin D.m} (ha : a ∈ D.interiorSites) :
    (∑ f ∈ D.starFaces a, (starAngle D) a f) = 2*Real.pi := by
  have he := DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.sum_predicate (fun f : D.Face => a ∈ f.val)
    (fun f => (starAngle D) a f)
  change (∑ f : IncidentFace D.center a, (starAngle D) a f.val) =
    ∑ f ∈ D.starFaces a, (starAngle D) a f at he
  rw [← he]
  calc
    _ = ∑ f : IncidentFace D.center a, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.faceAngle f := by
      apply Finset.sum_congr rfl
      intro f _
      exact (starAngle_of_mem D) f.property
    _ = 2*Real.pi := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.angle_sum_eq_two_pi D.normalizedCover
      (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp ha)

theorem star_angle_sum_over {a : Fin D.m} (ha : a ∈ D.interiorSites)
    (T : Finset D.Face) (hsub : D.starFaces a ⊆ T) :
    (∑ f ∈ T, (starAngle D) a f) = 2*Real.pi := by
  rw [← (star_angle_sum D) ha]
  symm
  apply Finset.sum_subset hsub
  intro f hf hn
  exact (starAngle_of_not_mem D) (fun h => hn (((mem_starFaces D) a f).mpr h))

theorem face_equilateral (f : D.Face) :
    D.faceArea f ≤ U^2*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral := by
  exact DiskCovering.N23.Lower.Geometry.B13StarLoss.actual_equilateral (D.faceRadius_nonneg f) U_pos.le
    (D.faceRadius_le_U f)
    (D.faceRadius_equidistant f (f.labels_mem 0))
    (D.faceRadius_equidistant f (f.labels_mem 1))
    (D.faceRadius_equidistant f (f.labels_mem 2))
    (D.normalizedCover.no_three_collinear _ _ _
      (f.labels.injective.ne (by decide)) (f.labels.injective.ne (by decide))
      (f.labels.injective.ne (by decide)))

theorem incident_face_price {a : Fin D.m} {f : D.Face} (ha : a ∈ f.val)
    {price C : ℝ}
    (hprice : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, DiskCovering.N23.Lower.Geometry.StarPrice.F t+price*t ≤ C) :
    D.faceArea f+U^2*price*(starAngle D) a f ≤ U^2*C := by
  let g : IncidentFace D.center a := ⟨f,ha⟩
  have h₀ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other_mem g 0
  have h₁ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other_mem g 1
  have harea := D.faceArea_eq f ha h₀ h₁ (other_ne g 0).symm
    (other_distinct g) (other_ne g 1).symm
  rw [harea, (starAngle_of_mem D) ha]
  exact DiskCovering.N23.Lower.Geometry.StarPrice.actual_face_price (D.faceRadius_nonneg f) U_pos.le
    (D.faceRadius_le_U f) (D.faceRadius_equidistant f ha)
    (D.faceRadius_equidistant f h₀) (D.faceRadius_equidistant f h₁)
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.face_cross_ne D.normalizedCover g) hprice

/-- Full-star pricing, with its degree and angle sum both derived from
the same actual incident faces. -/
theorem star_area_price {a : Fin D.m} (ha : a ∈ D.interiorSites)
    {price C : ℝ}
    (hprice : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, DiskCovering.N23.Lower.Geometry.StarPrice.F t+price*t ≤ C) :
    (∑ f ∈ D.starFaces a, D.faceArea f) ≤
      U^2*((D.degree a : ℝ)*C-2*Real.pi*price) := by
  have hp := Finset.sum_le_sum (s:=D.starFaces a)
    (fun f hf => (incident_face_price D) (((mem_starFaces D) a f).mp hf) hprice)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, D.starFaces_card ha, (star_angle_sum D) ha] at hp
  nlinarith

theorem four_star_loss {a : Fin D.m} (ha : a ∈ D.interiorSites)
    (hd : D.degree a = 4) :
    (∑ f ∈ D.starFaces a, D.faceArea f) <
      U^2*(4*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral-1/2) := by
  apply DiskCovering.N23.Lower.Geometry.B13StarLoss.four_area_loss U_pos
  have h := (star_area_price D) ha DiskCovering.N23.Lower.Geometry.B13StarLoss.half_positive
  norm_num [hd] at h ⊢
  nlinarith

theorem five_star_loss {a : Fin D.m} (ha : a ∈ D.interiorSites)
    (hd : D.degree a = 5) :
    (∑ f ∈ D.starFaces a, D.faceArea f) <
      U^2*(5*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral-1/4) := by
  apply DiskCovering.N23.Lower.Geometry.B13StarLoss.five_area_loss U_pos
  have h := (star_area_price D) ha DiskCovering.N23.Lower.Geometry.B13StarLoss.half_positive
  norm_num [hd] at h ⊢
  nlinarith

private theorem third_vertex {a b : Fin D.m} {f : D.Face}
    (ha : a ∈ f.val) (_hb : b ∈ f.val) :
    ∃ c ∈ f.val, a ≠ c ∧ b ≠ c := by
  let g : IncidentFace D.center a := ⟨f,ha⟩
  by_cases he : b = other g 0
  · refine ⟨other g 1, other_mem g 1, (other_ne g 1).symm, ?_⟩
    rw [he]
    exact other_distinct g
  · exact ⟨other g 0, other_mem g 0, (other_ne g 0).symm, he⟩

theorem shared_incident_face_price {a b : Fin D.m} {f : D.Face}
    (hab : a ≠ b) (ha : a ∈ f.val) (hb : b ∈ f.val) {price C : ℝ}
    (hprice : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, DiskCovering.N23.Lower.Geometry.StarPrice.F t+(-price)*t ≤ C) :
    D.faceArea f+U^2*price*((starAngle D) a f+(starAngle D) b f) ≤
      U^2*(C+price*Real.pi) := by
  obtain ⟨c,hc,hac,hbc⟩ := (third_vertex D) ha hb
  rw [D.faceArea_eq f ha hb hc hab hbc hac,
    (starAngle_eq D) ha hb hc hab hbc hac,
    (starAngle_eq D) hb hc ha hbc hac.symm hab.symm]
  exact DiskCovering.N23.Lower.Geometry.B13StarLoss.shared_face_price (D.faceRadius_nonneg f) U_pos.le
    (D.faceRadius_le_U f) (D.faceRadius_equidistant f ha)
    (D.faceRadius_equidistant f hb) (D.faceRadius_equidistant f hc)
    (D.normalizedCover.no_three_collinear _ _ _ hab hbc hac) hprice

theorem one_mark_face_price {a b : Fin D.m} {f : D.Face}
    (hf : f ∈ (D.starFaces a ∪ D.starFaces b) \ (D.starFaces a ∩ D.starFaces b))
    {price C : ℝ}
    (hprice : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, DiskCovering.N23.Lower.Geometry.StarPrice.F t+price*t ≤ C) :
    D.faceArea f+U^2*price*((starAngle D) a f+(starAngle D) b f) ≤ U^2*C := by
  obtain ⟨hunion,hnot⟩ := Finset.mem_sdiff.mp hf
  rcases Finset.mem_union.mp hunion with ha | hb
  · have hb : b ∉ f.val := by
      intro hb
      exact hnot (Finset.mem_inter.mpr ⟨ha,((mem_starFaces D) b f).mpr hb⟩)
    rw [(starAngle_of_not_mem D) hb, add_zero]
    exact (incident_face_price D) (((mem_starFaces D) a f).mp ha) hprice
  · have ha : a ∉ f.val := by
      intro ha
      exact hnot (Finset.mem_inter.mpr ⟨((mem_starFaces D) a f).mpr ha,hb⟩)
    rw [(starAngle_of_not_mem D) ha, zero_add]
    exact (incident_face_price D) (((mem_starFaces D) b f).mp hb) hprice

/-- The actual eight-face union of adjacent degree-five stars.  The two
shared faces each carry both angles but their area is paid only once. -/
theorem adjacent_five_stars_loss {a b : Fin D.m}
    (ha : a ∈ D.interiorSites) (hb : b ∈ D.interiorSites)
    (hab : VoronoiAdjacent D.center a b) (hda : D.degree a = 5)
    (hdb : D.degree b = 5) :
    (∑ f ∈ D.starFaces a ∪ D.starFaces b, D.faceArea f) <
      U^2*(8*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral-1/2) := by
  let J := D.starFaces a ∩ D.starFaces b
  let T := D.starFaces a ∪ D.starFaces b
  let S := T \ J
  have hJT : J ⊆ T := fun f hf => Finset.mem_union.mpr
    (Or.inl (Finset.mem_inter.mp hf).1)
  have hJ : J.card = 2 := by
    dsimp [J]
    rw [D.starFaces_inter_card ha hab.1, ite_eq_left hab]
  have hT : T.card = 8 := D.adjacent_five_star_union_card ha hb hab hda hdb
  have hS : S.card = 6 := by
    have he := Finset.card_sdiff_add_card_eq_card hJT
    dsimp [S]
    omega
  let ang := fun f => (starAngle D) a f+(starAngle D) b f
  have hangle : (∑ f ∈ T, ang f) = 4*Real.pi := by
    rw [Finset.sum_add_distrib,
      (star_angle_sum_over D) ha T Finset.subset_union_left,
      (star_angle_sum_over D) hb T Finset.subset_union_right]
    ring
  have hs := Finset.sum_le_sum (s:=S) (fun f hf =>
    (one_mark_face_price D) hf DiskCovering.N23.Lower.Geometry.B13StarLoss.half_positive)
  have hnegative : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      DiskCovering.N23.Lower.Geometry.StarPrice.F t+(-(1/2 : ℝ))*t ≤ DiskCovering.N23.Lower.Geometry.B13StarLoss.halfMinus := by
    intro t ht
    simpa only [neg_div] using DiskCovering.N23.Lower.Geometry.B13StarLoss.half_negative t ht
  have hj := Finset.sum_le_sum (s:=J) (fun f hf =>
    (shared_incident_face_price D (price:=1/2)) hab.1
      (((mem_starFaces D) a f).mp (Finset.mem_inter.mp hf).1)
      (((mem_starFaces D) b f).mp (Finset.mem_inter.mp hf).2)
      hnegative)
  have hsplit (w : D.Face → ℝ) :
      (∑ f ∈ S, w f)+(∑ f ∈ J, w f) = ∑ f ∈ T, w f := by
    have hdis : Disjoint S J := Finset.disjoint_left.mpr (by
      intro f hf hj
      exact (Finset.mem_sdiff.mp hf).2 hj)
    have he : S ∪ J = T := by
      ext f
      constructor
      · intro hf
        rcases Finset.mem_union.mp hf with hs | hj
        · exact (Finset.mem_sdiff.mp hs).1
        · exact hJT hj
      · intro hf
        by_cases hj : f ∈ J
        · exact Finset.mem_union.mpr (Or.inr hj)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hf,hj⟩))
    rw [← Finset.sum_union hdis, he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    hS, hJ, nsmul_eq_mul, Nat.cast_ofNat] at hs hj
  have hsum : (∑ f ∈ T, D.faceArea f)+U^2/2*(4*Real.pi) ≤
      U^2*(6*DiskCovering.N23.Lower.Geometry.B13StarLoss.halfPlus+2*(DiskCovering.N23.Lower.Geometry.B13StarLoss.halfMinus+Real.pi/2)) := by
    have hadd := hsplit (fun f => D.faceArea f+U^2*(1/2)*ang f)
    dsimp [ang] at hadd hangle
    rw [Finset.sum_add_distrib] at hangle
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hangle] at hadd
    have hc1 : U^2 * (1/2) * (4*Real.pi) = U^2 / 2 * (4*Real.pi) := by ring
    have hc2 : U^2 * (2 * DiskCovering.N23.Lower.Geometry.B13StarLoss.halfMinus + 1/2 * (2 * Real.pi)) =
        U^2 * (2 * (DiskCovering.N23.Lower.Geometry.B13StarLoss.halfMinus + Real.pi / 2)) := by ring
    have hc3 : U^2 * (6 * DiskCovering.N23.Lower.Geometry.B13StarLoss.halfPlus + 2 * (DiskCovering.N23.Lower.Geometry.B13StarLoss.halfMinus + Real.pi / 2)) =
        U^2 * (6 * DiskCovering.N23.Lower.Geometry.B13StarLoss.halfPlus) +
          U^2 * (2 * (DiskCovering.N23.Lower.Geometry.B13StarLoss.halfMinus + Real.pi / 2)) := by ring
    linarith [hs, hj, hadd, hc1, hc2, hc3]
  have hl := mul_lt_mul_of_pos_left DiskCovering.N23.Lower.Geometry.B13StarLoss.adjacent_five_loss
    (sq_pos_of_pos U_pos)
  change (∑ f ∈ T, D.faceArea f) < _
  nlinarith

theorem nonadjacent_five_stars_loss {a b : Fin D.m}
    (ha : a ∈ D.interiorSites) (hb : b ∈ D.interiorSites) (hab : a ≠ b)
    (hn : ¬ VoronoiAdjacent D.center a b) (hda : D.degree a = 5)
    (hdb : D.degree b = 5) :
    (∑ f ∈ D.starFaces a ∪ D.starFaces b, D.faceArea f) <
      U^2*(10*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral-1/2) := by
  have hinter : D.starFaces a ∩ D.starFaces b = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [D.starFaces_inter_card ha hab, ite_eq_right hn]
  have hdis : Disjoint (D.starFaces a) (D.starFaces b) :=
    Finset.disjoint_iff_inter_eq_empty.mpr hinter
  rw [Finset.sum_union hdis]
  have h₀ := (five_star_loss D) ha hda
  have h₁ := (five_star_loss D) hb hdb
  nlinarith

theorem nonadjacent_five_star_union_card {a b : Fin D.m}
    (ha : a ∈ D.interiorSites) (hb : b ∈ D.interiorSites) (hab : a ≠ b)
    (hn : ¬ VoronoiAdjacent D.center a b) (hda : D.degree a = 5)
    (hdb : D.degree b = 5) :
    (D.starFaces a ∪ D.starFaces b).card = 10 := by
  have h := Finset.card_union_add_card_inter (D.starFaces a) (D.starFaces b)
  rw [D.starFaces_card ha,D.starFaces_card hb,D.starFaces_inter_card ha hab,
    ite_eq_right hn,hda,hdb] at h
  omega

/-- A specified physical opposite edge retains its half-chord in the
complete five-star budget. No cyclic presentation of that star is given. -/
theorem fixed_five_star {a b c : Fin D.m} {f : D.Face}
    (haI : a ∈ D.interiorSites) (hdegree : D.degree a = 5)
    (ha : a ∈ f.val) (hb : b ∈ f.val) (hc : c ∈ f.val)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (∑ g ∈ D.starFaces a, D.faceArea g) ≤
      U^2*(DiskCovering.N23.Lower.Geometry.FixedFiveStar.starConstant+
        max (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (DiskCovering.N23.Lower.Geometry.SeamTransport.actualBeta (D.center b) (D.center c)))
          (DiskCovering.N23.Lower.Geometry.FixedFiveStar.H2 (DiskCovering.N23.Lower.Geometry.SeamTransport.actualBeta (D.center b) (D.center c)))) := by
  have hf : f ∈ D.starFaces a := ((mem_starFaces D) a f).mpr ha
  have hp := DiskCovering.N23.Lower.Geometry.FixedFiveStar.actual_profile (D.faceRadius_nonneg f)
    (D.faceRadius_le_U f) (D.faceRadius_equidistant f ha)
    (D.faceRadius_equidistant f hb) (D.faceRadius_equidistant f hc)
    (D.normalizedCover.no_three_collinear _ _ _ hab hbc hac)
  rw [← D.faceArea_eq f ha hb hc hab hbc hac,
    ← (starAngle_eq D) ha hb hc hab hbc hac] at hp
  have hs := Finset.sum_le_sum (s:=(D.starFaces a).erase f) (fun g hg =>
    (incident_face_price D) (((mem_starFaces D) a g).mp (Finset.mem_erase.mp hg).2)
      DiskCovering.N23.Lower.Geometry.B13StarLoss.half_positive)
  have hcard : ((D.starFaces a).erase f).card = 4 := by
    have h := Finset.card_erase_add_one hf
    rw [D.starFaces_card haI, hdegree] at h
    omega
  have harea := Finset.sum_erase_add (D.starFaces a) D.faceArea hf
  have hangle := Finset.sum_erase_add (D.starFaces a) ((starAngle D) a) hf
  rw [(star_angle_sum D) haI] at hangle
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    hcard, nsmul_eq_mul, Nat.cast_ofNat] at hs
  unfold DiskCovering.N23.Lower.Geometry.FixedFiveStar.starConstant
  nlinarith

end
end DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
