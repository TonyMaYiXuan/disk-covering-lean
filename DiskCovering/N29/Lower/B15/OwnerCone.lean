module

public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
public import DiskCovering.N29.Lower.B15.OwnerParameters
public import DiskCovering.N29.Lower.Classification.PositiveOwnerCount
public import DiskCovering.Exact.Interval.InverseTrigUpper
meta import DiskCovering.N29.Lower.Classification.PhysicalDiagram
meta import DiskCovering.N29.Lower.B15.OwnerParameters
meta import DiskCovering.Exact.Interval.InverseTrigUpper

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenOwner
open DiskCovering.N29.Lower.Classification (CappedMinimum positiveOwners positive_owner_at_boundary positive_subset_touch)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle unitDisk_iff vsmul vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Circle.CircleDiskCapacity Geometry.FiniteComplex.FiniteCircularCaps Geometry.CentralPatch.DiskRayCone
open scoped Classical BigOperators

theorem angles_checked :
    Exact.Interval.InverseTrigUpper.asinCheck Root.cap alpha=true ∧
    Exact.Interval.InverseTrigUpper.asinCheck (2*Root.cap) gammaMax=true ∧
    Exact.Interval.RationalTrig.checkSinRadian theta (4432759/10000000) (4432760/10000000)=true ∧
    Exact.Interval.RationalTrig.checkCosRadian theta (8963851/10000000) (8963853/10000000)=true ∧
    Exact.Interval.RationalTrig.checkSinRadian cut (999/100000) 1=true := by native_decide

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ}

theorem owner_far (M : CappedMinimum 29 n r d) {i : Fin n} (hi : i∈positiveOwners d) :
    1-r≤length (d i) := DiskCovering.N29.Lower.Classification.NineDisk.far M.covering.1 i (positive_subset_touch M hi)

private theorem unit_footprint {i : Fin n} (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (hi : i∈positiveOwners d) {u : ℝ} (near : sqDist (boundaryPoint u) (d i)≤r^2) :
    PeriodicCap (center (d i)) ((alpha:ℝ)/Real.pi) u := by
  have small : r<1 := hu.trans_lt (by norm_num [Root.cap])
  have pos : 0<length (d i) := by linarith [owner_far M hi]
  have use := Geometry.Circle.CircleDiskCapacity.disk_footprint (c:=d i) (q:=1) (t:=u) (by norm_num) pos
    (show sqDist (vsmul 1 (boundaryPoint u)) (d i)≤r^2 by simpa [vsmul] using near)
  have ha := Exact.Interval.InverseTrigUpper.asin_sound angles_checked.1 hu
  exact periodicCap_mono ((DiskCovering.N29.Lower.Classification.NineDisk.width_le M.covering.1 small pos).trans
    (div_le_div_of_nonneg_right ha Real.pi_pos.le)) use

/-- Replace exactly the given positive owners by a single proven angular
cap and keep every other original owner at its own target footprint. -/
theorem merged (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) {F : Finset (Fin n)}
    (sub : F⊆positiveOwners d) (c w : ℝ) (hwidth : w∈Set.Icc (0:ℝ) 1)
    (pay : ∀ i∈F,∀ u,sqDist (boundaryPoint u) (d i)≤r^2 → PeriodicCap c w u) :
    Real.pi≤w*Real.pi+(((positiveOwners d).card-F.card:ℕ):ℝ)*alpha := by
  let S := positiveOwners d \ F
  let centerAt : Unit ⊕ ↥S→ℝ := Sum.elim (fun _ => normalizeCenter c) (fun j => center (d j.val))
  let widthAt : Unit ⊕ ↥S→ℝ := Sum.elim (fun _ => w) (fun _ => (alpha:ℝ)/Real.pi)
  have hw : (alpha:ℝ)/Real.pi∈Set.Icc (0:ℝ) 1 := ⟨by dsimp [alpha]; positivity,
    (div_le_one Real.pi_pos).mpr (by norm_num [alpha]; linarith [Real.pi_gt_three])⟩
  have hh := Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths centerAt widthAt (by
    intro j; cases j with
    | inl j => exact normalizeCenter_mem c
    | inr j => exact center_mem _)
    (by intro j; cases j with | inl j => exact hwidth | inr j => exact hw) (by
      intro u _
      obtain ⟨i,hi,near⟩ := positive_owner_at_boundary M ⟨boundaryPoint u,boundaryPoint_sqNorm u⟩
      have rod := cell_distance_le M.covering (show VoronoiCell d i (boundaryPoint u) from
        ⟨(unitDisk_iff _).mpr (boundaryPoint_sqNorm u).le,near⟩)
      by_cases f : i∈F
      · exact ⟨.inl (), (periodicCap_normalize_iff _ _ _).mpr (pay i f u rod)⟩
      · exact ⟨.inr ⟨i,Finset.mem_sdiff.mpr ⟨hi,f⟩⟩,unit_footprint M hu hi rod⟩)
  have bound := mul_le_mul_of_nonneg_right hh Real.pi_pos.le
  have eq : S.card=(positiveOwners d).card-F.card := Finset.card_sdiff_of_subset sub
  simp only [widthAt,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
    Finset.card_univ,Fintype.card_unit,Fintype.card_coe,nsmul_eq_mul,eq,Nat.cast_one,one_mul] at bound
  rwa [add_mul,mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at bound

/-- The same circumcenter and common radius for the three members of the
original face. The lower radius of this necessary window also bounds r. -/
theorem circle_window (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=15) {F : Finset (Fin n)} (hF : F.card=3)
    (sub : F⊆positiveOwners d) (w : Point) (R : ℝ) (R0 : 0≤R) (Rr : R≤r)
    (geom : ∀ i∈F,sqDist (d i) w=R^2) :
    let γ := Real.arccos ((length w^2+1-(R+r)^2)/(2*length w))
    889/1000<length w ∧ length w<904/1000 ∧ 2216/10000<R ∧ 2216/10000<r ∧
      (theta:ℝ)<γ ∧ γ≤gammaMax := by
  let t := length w
  let s := R+r
  let v := (t^2+1-s^2)/(2*t)
  let γ := Real.arccos v
  have S : 0≤s := add_nonneg R0 M.covering.1
  have sr : s≤2*(Root.cap:ℝ) := by dsimp [s]; linarith
  have small : s<1 := sr.trans_lt (by norm_num [Root.cap])
  have rod (i : Fin n) (hi : i∈F) : length (vsub (d i) w)=R := by
    apply (sq_eq_sq₀ (length_nonneg _) R0).mp
    rw [length_sq]
    exact geom i hi
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<F.card by omega)
  have pos : 0<t := by
    have tri := length_vsub_triangle (d i) w (0,0)
    rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,rod i hi] at tri
    dsimp [s] at small
    linarith only [tri,owner_far M (sub hi),small]
  have merge := merged M hu sub (center w) (Geometry.Circle.CircleDiskCapacity.width 1 s t) (Geometry.Circle.CircleDiskCapacity.width_mem _ _ _) (by
    intro j hj u H
    have tri := length_vsub_triangle (boundaryPoint u) (d j) w
    have len := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le M.covering.1 H
    rw [rod j hj] at tri
    have total : length (vsub (boundaryPoint u) w)≤r+R := by linarith only [tri,len]
    have sq := pow_le_pow_left₀ (length_nonneg _) total 2
    apply Geometry.Circle.CircleDiskCapacity.disk_footprint (q:=1) (by norm_num) pos
    rw [length_sq] at sq
    change sqDist (boundaryPoint u) w ≤ (r+R)^2 at sq
    simpa [vsmul,s,add_comm] using sq)
  rw [hb,hF] at merge
  have widthEq : Geometry.Circle.CircleDiskCapacity.width 1 s t=γ/Real.pi := by simp [Geometry.Circle.CircleDiskCapacity.width,γ,v]
  rw [widthEq,div_mul_cancel₀ _ Real.pi_ne_zero] at merge
  have lower : (theta:ℝ)<γ := by norm_num [theta,alpha] at merge ⊢; linarith [Real.pi_gt_d6]
  have upper : γ≤(gammaMax:ℝ) := by
    have sr' : s≤((2*Root.cap:ℚ):ℝ) := by exact_mod_cast sr
    have x := (DiskCovering.N29.Lower.Classification.NineDisk.width_le S small pos).trans
      (div_le_div_of_nonneg_right (Exact.Interval.InverseTrigUpper.asin_sound angles_checked.2.1 sr') Real.pi_pos.le)
    rw [widthEq] at x; exact (div_le_div_iff_of_pos_right Real.pi_pos).mp x
  have vpos : 0≤v := by
    unfold v
    exact div_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr small.le) (show 0≤1+s by linarith),sq_nonneg t]) (by positivity)
  have vsmall : v≤1 := by
    by_contra! h
    have eq : γ=0 := Real.arccos_of_one_le h.le
    norm_num [theta,eq] at lower
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num [theta] : 0≤(theta:ℝ))
    (Real.arccos_le_pi v) lower.le
  change Real.cos (Real.arccos v)≤_ at hcos
  rw [Real.cos_arccos (by linarith) vsmall] at hcos
  have ratio := (div_le_iff₀ (show 0<2*t by positivity)).mp hcos
  have trig := Real.sin_sq_add_cos_sq (theta:ℝ)
  have norm : (t-Real.cos (theta:ℝ))^2+Real.sin (theta:ℝ)^2≤s^2 := by nlinarith only [ratio,trig]
  have sin := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ angles_checked.2.2.1).1
  have cos := Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ angles_checked.2.2.2.1
  norm_num at sin cos
  have cap2 : s^2≤(2*(Root.cap:ℝ))^2 := pow_le_pow_left₀ S sr 2
  norm_num [Root.cap] at cap2 hu
  have lowS : 4432759/10000000≤s := sin.trans (le_of_sq_le_sq (by linarith only [sq_nonneg (t-Real.cos (theta:ℝ)),norm]) S)
  have sinSq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4432759/10000000) sin 2
  have dist : |t-Real.cos (theta:ℝ)|≤727/100000 := abs_le_of_sq_le_sq
    (by nlinarith only [norm,cap2,sinSq]) (by norm_num)
  obtain ⟨dl,du⟩ := abs_le.mp dist
  change 889/1000<t ∧ t<904/1000 ∧ 2216/10000<R ∧ 2216/10000<r ∧ (theta:ℝ)<γ ∧ γ≤gammaMax
  dsimp [s] at lowS
  exact ⟨by linarith only [dl,cos.1],by linarith only [du,cos.2],by linarith,by linarith,lower,upper⟩

end
end DiskCovering.N29.Lower.B15.Classification.FifteenOwner
