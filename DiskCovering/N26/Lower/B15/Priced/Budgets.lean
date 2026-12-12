module

public import DiskCovering.N26.Lower.B15.Priced.Placement

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Minimality Minimality.OriginalAreaLedger
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

def Within (s : RowSpec) : Prop :=
  (s.k=9 ∨ s.k=10) ∧ s.k=A.rim.size ∧
  (s.mode=1 → originalBlock A.root≠interiorSites D.center) ∧
  (s.mode=2 → ∃ f : D.Face, f.val⊆unitBoundaryCells D.center)

private theorem areaBound : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A≤(maxArea:ℝ) := by
  have rt : Real.sqrt 3≤(1732050808:ℝ)/1000000000 := by apply Real.sqrt_le_iff.mpr; norm_num
  norm_num [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A,maxArea]
  linarith only [rt]

theorem core_sizes {s : RowSpec} (hm : D.m=26) (hb : D.B=15) (w : Within D A s) :
    s.minFaces≤(core D A).card ∧ (core D A).card≤s.maxFaces ∧ 11-(originalBlock A.root).card≤s.outside := by
  obtain ⟨size,hk,hout,ear⟩ := w
  have off := A.root_off_rim
  rcases size with nine|ten
  · have eq := nine_core_card D A hm hb (hk ▸ nine)
    simp only [RowSpec.minFaces,RowSpec.maxFaces,RowSpec.outside,nine]
    by_cases full : originalBlock A.root=interiorSites D.center
    · have ne : s.mode≠1 := fun h => hout h full
      rw [ite_eq_left full] at eq
      simp only [ite_eq_right ne]
      omega
    · rw [ite_eq_right full] at eq
      split_ifs <;> omega
  · obtain ⟨full,eq⟩ := ten_core_card D A hm hb (hk ▸ ten)
    simp only [RowSpec.minFaces,RowSpec.maxFaces,RowSpec.outside,ten,eq]
    split_ifs <;> omega

theorem reserve {s : RowSpec} (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) (w : Within D A s) :
    ((required s.mode-2*s.outside*maxArea:ℚ):ℝ)*D.rho^2 ≤ rimArea D A+exteriorArea D A := by
  have size := core_sizes D A hm hb w
  have area := areaBound
  have outside : (2*(11-(originalBlock A.root).card):ℕ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A≤
      ((2*s.outside*maxArea:ℚ):ℝ) := by
    push_cast
    have hcast : ((11-(originalBlock A.root).card:ℕ):ℝ)≤(s.outside:ℝ) := by exact_mod_cast size.2.2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcast (by norm_num)) area
      (by unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A; positivity) (by positivity)
  have baseLE : (capBase:ℝ)≤Minimality.AnnulusFloor.base := by
    norm_num [capBase,Minimality.AnnulusFloor.base]; linarith only [Real.pi_gt_d20]
  have weak : ((required s.mode-2*s.outside*maxArea:ℚ):ℝ)*workingUpper^2≤rimArea D A+exteriorArea D A := by
    by_cases h : s.mode=2
    · obtain ⟨f,ff⟩ := w.2.2.2 h
      apply le_trans _ (Minimality.CapLedger.lower D A cap hm hb f ff)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simp only [required,h,ite_eq_left,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast] at *
      norm_num at *
      linarith only [outside]
    · apply le_trans _ (Minimality.AnnulusFloor.lower D A cap hm hb)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [required,ite_eq_right h,Rat.cast_sub] using sub_le_sub baseLE outside
  have radius := mul_self_le_mul_self D.radius_nonneg (D.rho_lt.trans_le cap).le
  have nonneg : 0≤(required s.mode-2*s.outside*maxArea:ℚ) := by
    rcases w.1 with n|n <;> simp [required,RowSpec.outside,n,capBase,maxArea] <;> split_ifs <;> norm_num
  exact (mul_le_mul_of_nonneg_left (by simpa only [sq] using radius) (by exact_mod_cast nonneg)).trans weak

theorem complement {s : RowSpec} (hm : D.m=26) (hb : D.B=15) (w : Within D A s) (coreOn extOn : Bool) :
    ownerArea D-(if coreOn then rimArea D A else 0)-(if extOn then exteriorArea D A else 0) ≤
    (((35-(if coreOn then s.minFaces else 0)-(if extOn then s.k else 0):Nat):ℝ)*(maxArea:ℝ))*D.rho^2 := by
  apply (cost D A hm hb coreOn extOn).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul _ areaBound (by unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A; positivity) (Nat.cast_nonneg _)
  have h := (core_sizes D A hm hb w).1
  have k := w.2.1
  exact_mod_cast (show 35-((if coreOn then (core D A).card else 0)+(if extOn then A.rim.size else 0))≤
    35-(if coreOn then s.minFaces else 0)-(if extOn then s.k else 0) from by cases coreOn <;> cases extOn <;> simp <;> omega)

theorem inside {s : RowSpec} (hm : D.m=26) (hb : D.B=15) (w : Within D A s) :
    rimArea D A≤(s.maxFaces:ℝ)*(maxArea:ℝ)*D.rho^2 := by
  apply (shell_area_cost D A).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul (by exact_mod_cast (core_sizes D A hm hb w).2.1) areaBound
    (by unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A; positivity) (Nat.cast_nonneg _)

end
end DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
