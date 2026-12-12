module

public import DiskCovering.N30.Lower.B16.StarFaceGeometry

@[expose] public section

namespace DiskCovering.N30.Lower.B16.TwoFiveStars
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.StarAngleSupport Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}

def maximumArea : ℝ := 3 * Real.sqrt 3 / 4

def tax (r : ℝ) (f : VoronoiFace c) : ℝ := maximumArea - area f r

theorem maximum_lower : (1299038/1000000 : ℝ) < maximumArea := by
  have h : (17320507/10000000 : ℝ) < Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  unfold maximumArea
  linarith

theorem support_le (x : ℝ) : faceSupport x ≤ maximumArea := by
  let t := Real.cos x
  have hp : 0 ≤ (2*t-1)^2 * ((2*t+3)^2+2) := by positivity
  have hs := congrArg (fun z : ℝ => z*((1+t)^2)) (Real.sin_sq_add_cos_sq x)
  change (Real.sin x^2+t^2)*(1+t)^2 = 1*(1+t)^2 at hs
  have hsq : (Real.sin x*(1+t))^2 ≤ 27/16 := by linarith only [hp,hs]
  have ha : 0 ≤ maximumArea := by unfold maximumArea; positivity
  have he : maximumArea^2=27/16 := by
    unfold maximumArea
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  change Real.sin x * (1+t) ≤ maximumArea
  nlinarith only [ha,hsq,he]

theorem tax_nonneg (h : NormalizedCover c r) (hr : 0 < r) (f : VoronoiFace c) :
    0 ≤ tax r f := sub_nonneg.mpr
  ((face_bound h hr f (f.labels_mem 0)).trans (support_le _))

theorem single (h : NormalizedCover c r) (hr : 0 < r) {z : Fin n}
    (hz : z ∉ unitBoundaryCells c) (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card=5) :
    27/100 < ∑ f ∈ DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z, tax r f := by
  have hcnt := (star_card h hz).trans hd
  have hu : ∑ f ∈ DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z, (area f r + (1/2:ℝ) * angleAt z f) ≤
      ∑ _f ∈ DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z, (93667/50000:ℝ) := by
    apply Finset.sum_le_sum
    intro f hf
    have hm := (mem_star f z).mp hf
    linarith only [face_bound h hr f hm,DiskCovering.N30.Lower.B16.StarAngleSupport.single (angle_domain hm)]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,all_angles h hz (Finset.Subset.refl _)] at hu
  simp only [Finset.sum_const,nsmul_eq_mul,hcnt] at hu
  simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hcnt]
  norm_num at hu ⊢
  linarith only [maximum_lower,hu,Real.pi_gt_d6]

theorem common_count (h : NormalizedCover c r) {z w : Fin n}
    (hz : z ∉ unitBoundaryCells c) (hn : z ≠ w)
    (hne : ¬ Disjoint (DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z) (DiskCovering.N30.Lower.B16.StarFaceGeometry.star c w)) :
    (DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z ∩ DiskCovering.N30.Lower.B16.StarFaceGeometry.star c w).card=2 := by
  obtain ⟨f,hfz,hfw⟩ := Finset.not_disjoint_iff.mp hne
  have he : VoronoiAdjacent c z w :=
    ⟨hn,f.witness,f.witness_mem h.no_three_collinear z ((mem_star f z).mp hfz),
      f.witness_mem h.no_three_collinear w ((mem_star f w).mp hfw)⟩
  have heq : DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z ∩ DiskCovering.N30.Lower.B16.StarFaceGeometry.star c w =
      Finset.univ.filter (fun g : VoronoiFace c => z∈g.val ∧ w∈g.val) := by
    ext g
    simp
  rw [heq]
  exact Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card h hz he

theorem union_tax (h : NormalizedCover c r) (hr : 0 < r) {z w : Fin n}
    (hz : z ∉ unitBoundaryCells c) (hw : w ∉ unitBoundaryCells c) (hn : z ≠ w)
    (hzd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card=5)
    (hwd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c w).card=5) :
    (54/100 : ℝ) < ∑ f ∈ DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z ∪ DiskCovering.N30.Lower.B16.StarFaceGeometry.star c w, tax r f := by
  by_cases dis : Disjoint (DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z) (DiskCovering.N30.Lower.B16.StarFaceGeometry.star c w)
  · rw [Finset.sum_union dis]
    linarith only [single h hr hz hzd,single h hr hw hwd]
  let S := DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z ∪ DiskCovering.N30.Lower.B16.StarFaceGeometry.star c w
  let I := DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z ∩ DiskCovering.N30.Lower.B16.StarFaceGeometry.star c w
  let d := (18/25:ℝ) + 5*Real.pi/8 - 51/25
  have hi : I.card = 2 := common_count h hz hn dis
  have hs : S.card = 8 := by
    have hc := Finset.card_union_add_card_inter (DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z) (DiskCovering.N30.Lower.B16.StarFaceGeometry.star c w)
    change S.card+I.card=_ at hc
    rw [(star_card h hz).trans hzd,(star_card h hw).trans hwd] at hc
    omega
  have hiS : I ⊆ S := fun _ hf => Finset.mem_union_left _ (Finset.mem_inter.mp hf).1
  have hu : ∑ f ∈ S, (area f r + (5/8 : ℝ)*(angleAt z f + angleAt w f)) ≤
      ∑ f ∈ S, ((51/25 : ℝ) + if f ∈ I then d else 0) := by
    apply Finset.sum_le_sum
    intro f hf
    have hmem := Finset.mem_union.mp hf
    by_cases hI : f ∈ I
    · obtain ⟨hzf,hwf⟩ := Finset.mem_inter.mp hI
      have mz := (mem_star f z).mp hzf
      have mw := (mem_star f w).mp hwf
      obtain ⟨v,mv,hsum⟩ := remaining h mz mw hn
      simp only [ite_eq_left hI]
      dsimp [d]
      linarith only [face_bound h hr f mv,negative (angle_domain mv),hsum]
    · simp only [ite_eq_right hI,add_zero]
      rcases hmem with hfz | hfw
      · have mz := (mem_star f z).mp hfz
        have nw : w ∉ f.val := fun mw =>
          hI (Finset.mem_inter.mpr ⟨hfz,(mem_star f w).mpr mw⟩)
        simp only [angleAt,dite_eq_right nw,add_zero,dite_eq_left mz]
        have hh := positive (angle_domain mz)
        have ha := face_bound h hr f mz
        simp only [angleAt,dite_eq_left mz] at ha hh
        linarith only [ha,hh]
      · have mw := (mem_star f w).mp hfw
        have nz : z ∉ f.val := fun mz =>
          hI (Finset.mem_inter.mpr ⟨(mem_star f z).mpr mz,hfw⟩)
        simp only [angleAt,dite_eq_right nz,zero_add,dite_eq_left mw]
        have hh := positive (angle_domain mw)
        have ha := face_bound h hr f mw
        simp only [angleAt,dite_eq_left mw] at ha hh
        linarith only [ha,hh]
  have hAz := all_angles h hz (S:=S) (Finset.subset_union_left (s₂:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star c w))
  have hAw := all_angles h hw (S:=S) (Finset.subset_union_right (s₁:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,hAz,hAw,
    Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.inter_eq_right.mpr hiS] at hu
  simp only [Finset.sum_const,nsmul_eq_mul,hi,hs] at hu
  change 54/100 < ∑ f ∈ S, tax r f
  simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hs]
  dsimp [d] at hu
  norm_num at hu ⊢
  linarith only [maximum_lower,hu,Real.pi_gt_d6]

/-- The same face can be charged only once even if both stars use it. -/
theorem same_region_tax (h : NormalizedCover c r) (hr : 0 < r) {z w : Fin n}
    (hz : z ∉ unitBoundaryCells c) (hw : w ∉ unitBoundaryCells c) (hn : z ≠ w)
    (hzd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card=5)
    (hwd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c w).card=5)
    (F : Finset (VoronoiFace c)) (hzF : DiskCovering.N30.Lower.B16.StarFaceGeometry.star c z ⊆ F) (hwF : DiskCovering.N30.Lower.B16.StarFaceGeometry.star c w ⊆ F) :
    (54/100 : ℝ) < ∑ f ∈ F, tax r f :=
  (union_tax h hr hz hw hn hzd hwd).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hzF hwF)
      (fun f _ _ => tax_nonneg h hr f))

end
end DiskCovering.N30.Lower.B16.TwoFiveStars
