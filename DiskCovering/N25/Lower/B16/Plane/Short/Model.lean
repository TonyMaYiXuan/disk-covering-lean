module

public import DiskCovering.N25.Lower.B16.Plane.Actual
public import DiskCovering.N25.Lower.B16.LensEnvelope.Catalog
public import DiskCovering.Exact.Interval.RationalTrig50
public import DiskCovering.Energy.SupportCapacity.SupportCapacityLength

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Short
open DiskCovering.Geometry.Basic (Rotation length length_le_of_sq_le length_nonneg sqNorm unitDisk_iff vsmul)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity
open DiskCovering.Geometry.Wheel.PolarChordDistance
open scoped BigOperators

variable {ρ : ℝ} {C : Prepared25 ρ} {count : Nat} {hB : C.boundary.count=count}
    {frame : Classification.EightHub.Source C count}
    (P : CatalogPlacement C hB frame)

noncomputable def radiusAt (h : Nat) : ℝ := length (node P h)/U

theorem witness_radial (i : Fin 8) :
    radialT U (P.arc i)-1≤length (P.outside i).witness/U := by
  have hw := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_face_witness_radial C.boundary
    (Classification.CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos C.general_position.no_three
    (P.ownerIndex i) (P.outside i) (by rw [P.outside_vertices]; simp)
  dsimp only [Classification.B16CandidateSource.CatalogPlacement.arc, U] at hw ⊢
  exact (le_div_iff₀ Residual.Capacity.upper_pos).mpr (by simpa [mul_comm] using hw)

theorem center_radial (i : Fin 8) :
    radialT U (P.arc i)-2≤P.endpointRadius i := by
  have hc := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_face_center_radial C.boundary
    (Classification.CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos C.general_position.no_three
    (P.ownerIndex i) (P.outside i) (by rw [P.outside_vertices]; simp)
    (P.shell i) (by rw [P.outside_vertices]; simp)
  dsimp only [Classification.B16CandidateSource.CatalogPlacement.arc, Classification.B16CandidateSource.CatalogPlacement.endpointRadius, U] at hc ⊢
  exact (le_div_iff₀ Residual.Capacity.upper_pos).mpr (by simpa [mul_comm] using hc)

theorem radial_minimum (i : Fin 8) : 1/U-1≤radialT U (P.arc i) := by
  have a := P.arc_physical i
  have hh := radialT_monotoneOn Residual.Capacity.upper_pos Residual.Capacity.upper_sq
    (show (0:ℝ)∈physicalDomain U from ⟨le_rfl,a.1.trans a.2⟩) a a.1
  have z : radialT U 0=1/U-1 := by
    simp only [radialT,outerRadius,radialRoot,mul_zero,Real.sin_zero,Real.cos_zero,
      zero_pow (by decide : 2≠0),sub_zero,Real.sqrt_sq Residual.Capacity.upper_pos.le]
    field_simp [ne_of_gt Residual.Capacity.upper_pos]
  dsimp only [Classification.B16CandidateSource.CatalogPlacement.arc, U] at hh ⊢
  simpa only [z] using hh

theorem radius_min (h : Nat) : 1/U-(if h%2=0 then 3 else 2)≤radiusAt P h := by
  have t := radial_minimum P (shellSlot h)
  by_cases he : h%2=0
  · simp only [radiusAt,node,ite_eq_left he]
    have hc := center_radial P (shellSlot h)
    dsimp only [Classification.B16CandidateSource.CatalogPlacement.endpointRadius] at hc
    linarith only [hc,t]
  · simp only [radiusAt,node,ite_eq_right he]
    linarith only [witness_radial P (shellSlot h),t]

theorem face_mem (F : VoronoiFace C.center) : inUnitDisk F.witness :=
  (F.witness_mem C.general_position.no_three _ (F.labels_mem 0)).1

theorem node_mem (h : Nat) : inUnitDisk (node P h) := by
  by_cases he : h%2=0
  · have hu : inUnitDisk (C.center (P.shell (shellSlot h))) :=
      (unitDisk_iff _).mpr (by nlinarith [C.normalizedCover.radial_wall (P.shell (shellSlot h)), sq_nonneg ρ])
    exact (by simpa only [node,ite_eq_left he] using hu)
  · exact (by simpa only [node,ite_eq_right he] using face_mem (P.outside (shellSlot h)))

theorem radiusAt_bounds (h : Nat) : 0≤radiusAt P h ∧ radiusAt P h≤5 := by
  have hd := node_mem P h
  have hl : length (node P h)≤1 := length_le_of_sq_le (by norm_num)
    (by simpa [inUnitDisk,sqNorm,sqDist] using hd)
  exact ⟨div_nonneg (length_nonneg _) Residual.Capacity.upper_pos.le,
    (div_le_iff₀ Residual.Capacity.upper_pos).mpr (hl.trans (by
      norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper]))⟩

theorem hub_site : P.site 8=C.originSite.val := by
  change frame.label 8=_
  exact frame.label_hub

theorem hub_rod (t : ℝ) : sqDist (place P t (C.center (P.site 8))) (0,0)≤1 := by
  have hz : place P t (0,0)=(0,0) := by
    apply Prod.ext <;> cases hr : P.reversed <;>
      simp [place,DiskCovering.Geometry.Basic.OrthogonalPhase.reflected,DiskCovering.Geometry.Basic.OrthogonalPhase.reflect,DiskCovering.Geometry.Basic.Rotation.apply,vsmul,hr]
  rw [←hz,place_distance,hub_site,sqDist_swap]
  exact (div_le_iff₀ (sq_pos_of_pos Residual.Capacity.upper_pos)).mpr
    (by simpa only [one_mul] using cell_distance_le (Classification.CapacityGeometry.cover_upper C) C.originSite_cell)

theorem node_rod (t : ℝ) (h : Nat) :
    sqDist (place P t (node P h)) (place P t (node P (h+1)))≤1 := by
  by_cases he : h%2=0
  · have hne : (h+1)%2≠0 := by omega
    have same : shellSlot (h+1)=shellSlot h := by
      apply Fin.ext
      change ((h+1)/2)%8=(h/2)%8
      omega
    rw [node,ite_eq_left he,node,ite_eq_right hne,same,sqDist_swap]
    exact exterior_rod P t _ _ (by rw [P.outside_vertices]; simp)
  · have hne : (h+1)%2=0 := by omega
    have same : shellSlot (h+1)=nextShell (shellSlot h) := by
      apply Fin.ext
      change ((h+1)/2)%8=((h/2)%8+1)%8
      omega
    rw [node,ite_eq_right he,node,ite_eq_left hne,same]
    exact exterior_rod P t _ _ (by rw [P.outside_vertices]; simp)

theorem witness_plane (i : Fin 8) (d : DiskCovering.N25.Lower.Energy.RadialPlane.Certificate)
    (checked : DiskCovering.N25.Lower.Energy.RadialPlane.check DiskCovering.N25.Lower.B16.LensEnvelope.U DiskCovering.N25.Lower.B16.LensEnvelope.A DiskCovering.N25.Lower.B16.LensEnvelope.B d=true) :
    (d.intercept:ℝ)+(d.arcPrice:ℝ)*P.arc i+1≤length (P.outside i).witness/U := by
  have h := DiskCovering.N25.Lower.Energy.RadialPlane.profile_lower checked Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [DiskCovering.N25.Lower.B16.LensEnvelope.B]) (P.arc_physical i)
  have hu : (DiskCovering.N25.Lower.B16.LensEnvelope.U : ℝ) = U := by
    norm_num [U, Residual.Capacity.upper, Classification.AngularCaps.upper, DiskCovering.N25.Lower.B16.LensEnvelope.U]
  rw [hu] at h
  change (d.intercept:ℝ)+(d.arcPrice:ℝ)*P.arc i+2≤radialT U (P.arc i) at h
  linarith only [h,witness_radial P i]

theorem shell_plane (i : Fin 8) (before : Bool) (d : DiskCovering.N25.Lower.Energy.RadialPlane.Certificate)
    (checked : DiskCovering.N25.Lower.Energy.RadialPlane.check DiskCovering.N25.Lower.B16.LensEnvelope.U DiskCovering.N25.Lower.B16.LensEnvelope.A DiskCovering.N25.Lower.B16.LensEnvelope.B d=true)
    (nonneg : 0≤d.turnPrice) :
    (d.intercept:ℝ)+(d.arcPrice:ℝ)*P.arc (Classification.B16CandidateSource.CatalogPlacement.incident i before)+
    (d.turnPrice:ℝ)*P.endpointHalf i before≤P.endpointRadius i := by
  obtain ⟨hp,hl,_,_,hb⟩ := P.endpoint_facts i before
  have hb' : |P.endpointHalf i before| ≤ ↑DiskCovering.N25.Lower.B16.LensEnvelope.B := by
    norm_num [DiskCovering.N25.Lower.B16.LensEnvelope.B]
    exact hb
  have actual := (DiskCovering.N25.Lower.Energy.RadialPlane.sound checked Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le hp (by simpa only [abs_abs] using hb')).trans hl
  have h := mul_le_mul_of_nonneg_left (le_abs_self (P.endpointHalf i before))
    (by exact_mod_cast nonneg : (0:ℝ)≤(d.turnPrice:ℝ))
  linarith only [actual,h]

structure Sector where
  direction : ℚ
  x : ℚ
  y : ℚ
  lo : ℚ
  hi : ℚ
  first : ℚ
  last : ℚ
  deriving DecidableEq

def err : ℚ := 2/10^8

def Sector.check (s : Sector) : Bool :=
  decide (s.lo<s.hi ∧ -1/4≤s.lo-s.direction ∧ s.hi-s.direction≤1/4) &&
  Exact.Interval.RationalTrig50.checkCosPi (2*s.direction) ⟨s.x-err,s.x+err⟩ &&
  Exact.Interval.RationalTrig50.checkSinPi (2*s.direction) ⟨s.y-err,s.y+err⟩ &&
  Exact.Interval.RationalTrig50.checkCosPi (2*(s.lo-s.direction)) ⟨s.first,1+err⟩ &&
  Exact.Interval.RationalTrig50.checkCosPi (2*(s.hi-s.direction)) ⟨s.last,1+err⟩

private theorem rounded_product {a p : ℝ} (ha : |a|≤(err:ℝ)) (hp : |p|≤5) :
    a*p≤5*(err:ℝ) := by
  have h := mul_le_mul ha hp (abs_nonneg p) (show (0:ℝ)≤err by norm_num [err])
  rw [←abs_mul] at h
  exact (le_abs_self _).trans (by simpa only [mul_comm (err:ℝ) 5] using h)

theorem Sector.sound (s : Sector) (hc : s.check=true) {r θ r₀ : ℝ} {p : Point}
    (hpolar : p=polarPoint r (2*Real.pi*θ)) (hr : 0≤r) (hr₀ : r₀≤r)
    (box : |p.1|≤5 ∧ |p.2|≤5) (interval : (s.lo:ℝ)≤θ ∧ θ≤(s.hi:ℝ)) :
    -(s.x:ℝ)*p.1-(s.y:ℝ)*p.2+((min s.first s.last:ℚ):ℝ)*r+
    r₀*((s.first:ℝ)+((s.last:ℝ)-(s.first:ℝ))/((s.hi:ℝ)-(s.lo:ℝ))*(θ-(s.lo:ℝ))-
    ((min s.first s.last:ℚ):ℝ))≤32/10^8 := by
  simp only [Sector.check,Bool.and_eq_true] at hc
  obtain ⟨hlh,hlo,hhi⟩ := of_decide_eq_true hc.1.1.1.1
  have hx := Exact.Interval.RationalTrig50.checkCosPi_sound hc.1.1.1.2
  have hy := Exact.Interval.RationalTrig50.checkSinPi_sound hc.1.1.2
  have hfirst := (Exact.Interval.RationalTrig50.checkCosPi_sound hc.1.2).1
  have hlast := (Exact.Interval.RationalTrig50.checkCosPi_sound hc.2).1
  change ((s.x-err:ℚ):ℝ) ≤ Real.cos (Real.pi*((2*s.direction:ℚ):ℝ)) ∧
    Real.cos (Real.pi*((2*s.direction:ℚ):ℝ))≤((s.x+err:ℚ):ℝ) at hx
  change ((s.y-err:ℚ):ℝ) ≤ Real.sin (Real.pi*((2*s.direction:ℚ):ℝ)) ∧
    Real.sin (Real.pi*((2*s.direction:ℚ):ℝ))≤((s.y+err:ℚ):ℝ) at hy
  change (s.first:ℝ)≤Real.cos (Real.pi*((2*(s.lo-s.direction):ℚ):ℝ)) at hfirst
  change (s.last:ℝ)≤Real.cos (Real.pi*((2*(s.hi-s.direction):ℚ):ℝ)) at hlast
  push_cast at hx hy hfirst hlast
  have he (z : ℝ) : Real.pi*(2*z)=2*Real.pi*z := by ring
  rw [he] at hx hy hfirst hlast
  have xc : |Real.cos (2*Real.pi*(s.direction:ℝ))-(s.x:ℝ)|≤(err:ℝ) :=
    abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have yc : |Real.sin (2*Real.pi*(s.direction:ℝ))-(s.y:ℝ)|≤(err:ℝ) :=
    abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have hpos : (s.lo:ℝ)<s.hi := by exact_mod_cast hlh
  have hlo' : (-1/4 : ℝ) ≤ (s.lo : ℝ) - (s.direction : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hlo
    push_cast at h
    exact h
  have hhi' : (s.hi : ℝ) - (s.direction : ℝ) ≤ (1/4 : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hhi
    push_cast at h
    exact h
  have chord := DiskCovering.Energy.Analytic.PolarEnvelope.concave_chord_lower (DiskCovering.Energy.Analytic.PolarEnvelope.cosine_turn_concaveOn
    hlo' hhi') hpos interval hfirst hlast
  have bottom := (DiskCovering.Energy.Analytic.PolarEnvelope.interpolation_mem (y₀:=(s.first:ℝ)) (y₁:=(s.last:ℝ))
    hpos interval).1
  have share := mul_nonneg (sub_nonneg.mpr hr₀) (sub_nonneg.mpr bottom)
  have projected := mul_le_mul_of_nonneg_left chord hr
  have actual := DiskCovering.Energy.Analytic.PolarEnvelope.projection_identity hpolar (φ:=(s.direction:ℝ))
  have a := rounded_product xc box.1
  have b := rounded_product yc box.2
  push_cast
  norm_num [err] at a b
  nlinarith only [projected,share,actual,a,b]

end DiskCovering.N25.Lower.B16.Plane.Short
