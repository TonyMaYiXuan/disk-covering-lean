module

public import DiskCovering.N30.Lower.Classification.OwnerChord.Eighteen
meta import DiskCovering.N30.Lower.Classification.OwnerChord.Eighteen

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerChord
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral B16.Individual.PhysicalFloor
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem fifteen_tariff : DiskCovering.N30.Lower.Classification.AngleSupport.check 1.2 0.1735 17 0 (1/2)=true := by native_decide

private theorem fifteen_cross (hb : D.B=18) (hU : D.rho<upperRadius) {i : Fin D.B}
    (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i 3))) :
    37*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)<arcCross D i 3 15+cross (point D i 0) (point D i 3) := by
  let a:=point D i 0
  let b:=point D i 3
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  have row (j : ℕ) : (1.2:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value (point D i (3+j)) (point D i (3+j+1))≤
      cross (point D i (3+j)) (point D i (3+j+1))+0.1735:=by
    obtain ⟨hg,hh,unit,geo,cr⟩:=switch_angle_budget D hU (path D i (3+j))
    have pay:=(DiskCovering.N30.Lower.Classification.AngleSupport.affine_support fifteen_tariff (by norm_num) (by norm_num) hg hh unit geo).trans_eq
      (congrArg (fun z:ℝ=>z+(0.1735:ℚ)) cr.symm)
    simpa [point,path_step] using pay
  have paid:=Finset.sum_le_sum (s:=Finset.range 15) (fun j _=>row j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at paid
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at paid
  change 1.2*arcTurn D i 3 15≤arcCross D i 3 15+(15:ℝ)*0.1735 at paid
  rw [remaining D (by omega) (by decide) hU edge] at paid
  change 1.2*(2*Real.pi-d)≤_ at paid
  have gap : |d|<0.5654:=outer_chord_gap D hU edge
  have cap : d≤0.5654:=(abs_lt.mp gap).2.le
  have det : cross a b=length a*length b*Real.sin d:=DiskCovering.Geometry.Basic.SignedAngle.cross_value a b
  change 37*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)<arcCross D i 3 15+cross a b
  by_cases non : 0≤d
  · have far (j : Fin D.B) : 1-upperRadius≤length (D.center (D.boundary.owner j)):=
      (sub_le_sub_left hU.le 1).trans (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary j))
    have mul : (1-upperRadius)*(1-upperRadius)≤length a*length b:=
      mul_le_mul (far _) (far _) (by norm_num [upperRadius,upperRadiusQ]) (length_nonneg _)
    have sine : (1-(0.5654:ℝ)^2/6)*d≤Real.sin d:=by
      have mono:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ non cap 2) non
      nlinarith only [Real.sin_ge_sub_cube non,mono]
    have lower:=mul_le_mul mul sine (mul_nonneg (by norm_num : (0:ℝ)≤1-0.5654^2/6) non)
      (mul_nonneg (length_nonneg _) (length_nonneg _))
    change _≤length a*length b*Real.sin d at lower
    rw [←det] at lower
    norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadius,upperRadiusQ] at lower ⊢
    linarith only [lower,paid,cap,Real.pi_gt_d6]
  · have nd:=le_of_not_ge non
    have upper (j : Fin D.m) : length (D.center j)≤1:=by
      nlinarith [D.radial_wall j,length_sq (D.center j),sq_nonneg D.rho,sq_nonneg (length (D.center j)-1)]
    have prod : length a*length b≤1:=
      (mul_le_mul (upper _) (upper _) (length_nonneg b) (by norm_num)).trans_eq (one_mul _)
    have sign:=Real.sin_nonpos_of_nonpos_of_neg_pi_le nd (by linarith only [(abs_lt.mp gap).1,Real.pi_gt_three])
    have si:=Real.sin_le (neg_nonneg.mpr nd)
    rw [Real.sin_neg] at si
    have low:=mul_le_mul_of_nonpos_right prod sign
    norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ]
    linarith only [low,si,det,paid,nd,Real.pi_gt_d6]

/-- A true span-three owner diagonal in B18 cuts at most two original faces off
its short side. The integral and the tariff have the same physical endpoints. -/
theorem triple_cap (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) {i : Fin D.B}
    (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i 3))) :
    (cap D edge).card≤2 := by
  have diag:=internal_eighteen D hb (by decide) (by decide) edge
  have low:=fifteen_cross D hb hU edge
  have actual:=outside_sum D (k:=3) (l:=15) (by omega) edge diag
  have pay:=Finset.sum_le_sum (s:=Finset.univ\cap D edge) (fun f _=>face_charge_le D hU f)
  change (∑ f∈Finset.univ\cap D edge,faceFlux D f)≤_ at pay
  rw [Finset.sum_const,nsmul_eq_mul] at pay
  have count:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (cap D edge))
  rw [Finset.card_univ,show Fintype.card D.Face=D.faces.card from Fintype.card_coe _] at count
  have euler:=(diagram_faces D).2
  by_contra! large
  have size : ((Finset.univ\cap D edge).card:ℝ)≤37:=by exact_mod_cast (show (Finset.univ\cap D edge).card≤37 by omega)
  have bound:=mul_le_mul_of_nonneg_right size (by norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ] : 0≤(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ))
  linarith only [low,actual,pay,bound]

end
end DiskCovering.N30.Lower.Classification.OwnerChord
