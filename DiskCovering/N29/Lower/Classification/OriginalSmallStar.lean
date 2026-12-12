module

public import DiskCovering.N29.Lower.B18.TwoFans
public import DiskCovering.N29.Lower.Classification.OriginalScaledTariff

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.SmallStar
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalScaled Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}

private theorem single (M : CappedMinimum 29 n r d) (T : Orientation A.labels)
    (positive : ∀ f,0<tripleArea d (T.val f)) {f : Finset (Fin n)} (hf : f∈A.labels.1) {z : Fin n} (hz : z∈f) :
    raw T d f≤r^2*((B15.Classification.FifteenStarPrice.ceiling:ℝ)-DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z/2) := by
  have rp := cover_radius_pos M.covering
  have sz : (f.erase z).card=2 := by rw [Finset.card_erase_of_mem hz,(A.incidences.faces f hf).1]
  obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp sz
  have aa := Finset.mem_erase.mp (show a∈f.erase z by rw [eq];simp)
  have bb := Finset.mem_erase.mp (show b∈f.erase z by rw [eq];simp)
  have apex := DiskCovering.N29.Lower.Classification.OriginalScaled.physical (inv_pos.mpr rp) (by simp [rp.ne']) M T positive hf hz aa.2 bb.2 aa.1.symm bb.1.symm ab
  obtain ⟨ang,R,lo,hi,_,pay⟩ := apex
  let θ := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z
  have sq : R^2≤1 := by nlinarith only [lo,hi,mul_nonneg lo (sub_nonneg.mpr hi)]
  have bound := mul_le_mul_of_nonneg_right sq (DiskCovering.N29.Lower.Classification.FivePrice.f_nonneg ang)
  have theta := B15.Classification.FifteenStarPrice.all_angles ang
  have sum : (r⁻¹)^2*raw T d f≤(B15.Classification.FifteenStarPrice.ceiling:ℝ)-θ/2 := by
    change (r⁻¹)^2*raw T d f≤R^2*DiskCovering.N29.Lower.Classification.FivePrice.f θ at pay
    change R^2*DiskCovering.N29.Lower.Classification.FivePrice.f θ≤1*DiskCovering.N29.Lower.Classification.FivePrice.f θ at bound
    have id : DiskCovering.N29.Lower.Classification.FivePrice.f θ=Real.sin θ*(1+Real.cos θ) := by unfold DiskCovering.N29.Lower.Classification.FivePrice.f;rw [Real.sin_two_mul];ring
    rw [id] at pay bound
    change Real.sin θ*(1+Real.cos θ)+θ/2≤_ at theta
    linarith only [pay,bound,theta]
  calc
    raw T d f=r^2*((r⁻¹)^2*raw T d f) := by field_simp [rp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left sum (sq_nonneg r)

/-- Subtract the same 27/100 radius-squared loss in any actual face union
that contains the complete interior low-degree star. -/
theorem contained (M : CappedMinimum 29 n r d) (T : Orientation A.labels)
    (positive : ∀ f,0<tripleArea d (T.val f)) (z : Fin n) (no : z∉positiveOwners d)
    (deg : (neighbors A.labels.1 z).card≤5) (F : FaceSet n) (allowed : F⊆A.labels.1)
    (full : A.labels.1.filter (fun f => z∈f)⊆F) :
    (∑ f∈F,raw T d f)≤((F.card:ℝ)*(faceCap:ℝ)-27/100)*r^2 := by
  let U := A.labels.1.filter (fun f => z∈f)
  have kN : U.card≤5 := (original_degree A no).2.le.trans deg
  have k : (U.card:ℝ)≤5 := by exact_mod_cast kN
  have angle := DiskCovering.N29.Lower.Classification.OriginalAngles.star A M z no
  change (∑ f∈U,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z)=2*Real.pi at angle
  have h := Finset.sum_le_sum (s:=U) (fun f hf =>
    single M T positive (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.sum_div,angle] at h
  have hi := Finset.sum_le_sum (s:=F \ U) (fun f hf => raw_cap T M.covering (allowed (Finset.mem_sdiff.mp hf).1))
  simp only [Finset.sum_const,nsmul_eq_mul] at hi
  have total := Finset.sum_sdiff (f:=raw T d) full
  have size := Finset.card_sdiff_add_card_eq_card full
  have num : ((F \ U).card:ℝ)+(U.card:ℝ)=F.card := by exact_mod_cast size
  have sufficient : (U.card:ℝ)*(B15.Classification.FifteenStarPrice.ceiling:ℝ)-2*Real.pi/2+
      ((F \ U).card:ℝ)*(faceCap:ℝ)≤(F.card:ℝ)*(faceCap:ℝ)-27/100 := by
    norm_num [faceCap,B15.Classification.FifteenStarPrice.ceiling]; linarith only [k,num,Real.pi_gt_d6]
  have prod := mul_le_mul_of_nonneg_right sufficient (sq_nonneg r)
  change (∑ f∈F \ U,raw T d f)+(∑ f∈U,raw T d f)=_ at total
  nlinarith only [prod,h,hi,total]

end
end DiskCovering.N29.Lower.Classification.SmallStar
