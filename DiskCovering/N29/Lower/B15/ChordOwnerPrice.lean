module

public import DiskCovering.N29.Lower.B15.Four.ChordData
public import DiskCovering.N29.Lower.Classification.OwnerFootprint
public import DiskCovering.N29.Lower.Classification.OriginalShellMetrics
public import DiskCovering.Geometry.Rod.AngularWitness
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.Chord
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord (angles low lowOwner priced tree)
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.Radial (sqDist_swap)

open DiskCovering.N29.Lower.Classification.Eighteen Energy.SupportCapacity.SupportCapacityGeometry Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {d : Fin n → Point} {r : ℝ}

abbrev t (d : Fin n→Point) := DiskCovering.N29.Lower.Classification.EightPrice.radialAt DiskCovering.N29.Lower.Classification.ShellPrice.q d

theorem small (cap : r≤(Root.cap:ℝ)) : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*r≤1 := by
  norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q,Root.cap] at cap ⊢;linarith

theorem radiusDom (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {z} (hz : z∈positiveOwners d) :
    (((DiskCovering.N29.Lower.Classification.ShellPrice.q-1:ℚ):ℝ)≤t d z ∧ t d z≤(DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)) := by
  push_cast
  exact DiskCovering.N29.Lower.Classification.EightPrice.owner_domain_at (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q]) M (small cap) hz

theorem footprint (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) :
    Real.pi≤∑ z∈positiveOwners d,DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z) := by
  have h:=DiskCovering.N29.Lower.Classification.EightPrice.target_sum_at (R:=DiskCovering.N29.Lower.Classification.ShellPrice.q) (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q]) M (small cap)
  refine h.trans_eq (Finset.sum_congr rfl fun z _=>?_)
  unfold DiskCovering.N29.Lower.Classification.EightPrice.footprintAt DiskCovering.N29.Lower.Classification.TenInnerRadial.beta Geometry.Circle.CircleDiskCapacity.width DiskCovering.N29.Lower.Classification.ShellPrice.beta
  rw [div_mul_cancel₀ _ Real.pi_ne_zero]
  congr 1
  unfold t
  ring

/-- Two separate disk owners below the threshold leave too little actual
target circumference to obtain a cover. -/
theorem same_low (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=15) {x y} (hx : x∈positiveOwners d) (hy : y∈positiveOwners d)
    (X : t d x≤181/50) (Y : t d y≤181/50) : x=y := by
  by_contra ne
  have smallOwner {z} (own : z∈positiveOwners d) (v : t d z≤181/50) : DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z)≤114/1000 := by
    have lowBound := (radiusDom M cap own).1
    have lo : (351:ℝ)/100 ≤ t d z := by
      norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at lowBound
      linarith only [lowBound]
    refine (DiskCovering.N29.Lower.Classification.ShellPrice.Row.bounds low (t:=t d z)
      ⟨by simpa [lowOwner] using lo,by simpa [lowOwner] using v⟩).2.2.trans_eq ?_
    norm_num [lowOwner]
  have price (z) (own : z∈positiveOwners d) : DiskCovering.N29.Lower.Classification.ShellPrice.beta (t d z)≤
      2236/10000-(if z=x then 1096/10000 else 0)-(if z=y then 1096/10000 else 0) := by
    by_cases h : z=x
    · subst z;norm_num [ne];linarith only [smallOwner hx X]
    by_cases k : z=y
    · subst z;norm_num [h];linarith only [smallOwner hy Y]
    have full:=(tree.sound 7 (by norm_num) 0 (by decide) (radiusDom M cap own) priced).1
    norm_num [h,k,DiskCovering.N29.Lower.Classification.ShellPrice.angleCap] at full ⊢;exact full
  have sum:=Finset.sum_le_sum price
  simp [Finset.sum_sub_distrib,hx,hy,hb,nsmul_eq_mul] at sum
  linarith only [sum,footprint M cap,Real.pi_gt_d4]

/-- One actual exterior face supplies both endpoint distances to its owner
and the angular price of this edge at the original radius. -/
theorem face_carrier_price {mark : Fin n → Rim} (D : PhysicalDiagram d mark r)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap : ℝ)) {i j o : Fin n}
    (ho : o ∈ positiveOwners d) (face : ({i,j,o} : Finset (Fin n)) ∈ D.labels.1) :
    sqDist (d i) (d o) ≤ (2*r)^2 ∧ sqDist (d j) (d o) ≤ (2*r)^2 ∧
      Geometry.Basic.VectorAngle.angle (d i) (d j) / 2 ≤ DiskCovering.N29.Lower.Classification.ShellPrice.h (t d o) ∧
      Geometry.Basic.VectorAngle.angle (d i) (d j) < Real.pi := by
  have hr := cover_radius_pos M.covering
  have lo := (radiusDom M cap ho).1
  have two : 2 < t d o := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at lo; linarith
  obtain ⟨w,_,rods⟩ := D.face_rods M.covering face
  have wrod := (rods o (by simp)).1
  have rod := length_le_radius_of_sqDist_le hr.le wrod
  have tri := length_vsub_triangle (d o) w (0,0)
  rw [length_vsub_zero, length_vsub_zero] at tri
  have scaled := mul_le_mul_of_nonneg_right (small cap) (length_nonneg (d o))
  have reach : r*(t d o-1) ≤ length w := by
    dsimp [t,DiskCovering.N29.Lower.Classification.EightPrice.radialAt]
    nlinarith only [tri,rod,scaled]
  have far : r < length w := by nlinarith only [reach,mul_pos hr (sub_pos.mpr two)]
  have irod := (rods i (by simp)).1
  have jrod := (rods j (by simp)).1
  have u := Geometry.Rod.AngularWitness.common_witness_angle hr.le far irod jrod
  have radius : 0 < length w := hr.trans far
  have ratio : r/length w ≤ 1/(t d o-1) :=
    (div_le_div_iff₀ radius (by linarith)).mpr (by linarith only [reach])
  have h := Real.arcsin_le_arcsin ratio
  have step : Geometry.Basic.VectorAngle.angle (d i) (d j) / 2 ≤ DiskCovering.N29.Lower.Classification.ShellPrice.h (t d o) := by
    unfold DiskCovering.N29.Lower.Classification.ShellPrice.h
    linarith only [u,h]
  have short := Real.arcsin_lt_pi_div_two.mpr ((div_lt_one radius).mpr far)
  have dist {k : Fin n} (hk : sqDist (d k) w ≤ r^2) : sqDist (d k) (d o) ≤ (2*r)^2 := by
    have e := edgeLength_le_of_common_disk (w := w) (p := d k) (q := d o) hr.le
      (by rw [sqDist_swap w (d k)]; exact hk) (by rw [sqDist_swap w (d o)]; exact wrod)
    change sqNorm (vsub (d k) (d o)) ≤ _
    rw [← length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) e 2
  exact ⟨dist irod,dist jrod,step,by linarith only [u,short]⟩

theorem sharp {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=15) {i j} (hi : i∈shell Q (positiveOwners d) D.labels.1)
    (hj : j∈shell Q (positiveOwners d) D.labels.1) (edge : j∈neighbors D.labels.1 i) :
    Geometry.Basic.VectorAngle.angle (d i) (d j)≤139/100 := by
  let q:ℝ:=DiskCovering.N29.Lower.Classification.ShellPrice.q
  have q0 : 0<q:=by norm_num [q,DiskCovering.N29.Lower.Classification.ShellPrice.q]
  have qr : q*r≤1:=small cap
  let s:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength (d i) (d j)/2
  have reach : s≤r := by
    have H:=edge_length D M.covering edge
    change length (vsub (d i) (d j))/2≤r;linarith only [H]
  have radial {k} (mem : k∈shell Q (positiveOwners d) D.labels.1) : 151/100≤q*length (d k) := by
    have H:=mul_le_mul_of_nonneg_left (shell_lower D M.covering W mem) q0.le
    norm_num [q,DiskCovering.N29.Lower.Classification.ShellPrice.q] at H qr ⊢;linarith
  obtain ⟨_,x,hx,ex⟩:=Finset.mem_filter.mp hi
  obtain ⟨_,y,hy,ey⟩:=Finset.mem_filter.mp hj
  have rodX:=edge_length D M.covering (mem_neighbors.mpr ex)
  have rodY:=edge_length D M.covering (mem_neighbors.mpr ey)
  have higher {k z : Fin n} (far : 181/50≤t d z) (rod : length (vsub (d k) (d z))≤2*r) :
      162/100≤q*length (d k) := by
    have tri:=length_vsub_triangle (d z) (d k) (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (d z) (d k)] at tri
    have bound : length (d z) ≤ 2*r+length (d k) := by linarith only [tri,rod]
    have h:=mul_le_mul_of_nonneg_left bound q0.le
    change 181/50≤q*length (d z) at far
    linarith only [qr,h,far]
  have ratio (k : Fin n) (b : ℝ) (p : 0<b) (far : b≤q*length (d k)) :
      s/length (d k)≤1/b := by
    have pos : 0<length (d k) := by by_contra! bad;linarith only [p,far,mul_nonpos_of_nonneg_of_nonpos q0.le bad]
    have B:=mul_le_mul_of_nonneg_left reach p.le
    have H:=mul_le_mul_of_nonneg_left far M.covering.1
    have R:=mul_le_mul_of_nonneg_right qr pos.le
    apply (div_le_div_iff₀ pos p).mpr
    nlinarith only [B,H,R]
  have sep {k} (mem : k∈shell Q (positiveOwners d) D.labels.1) : r<length (d k) := by
    have h:=radial mem
    norm_num [q,DiskCovering.N29.Lower.Classification.ShellPrice.q] at qr h;linarith
  have a0:=Energy.SupportCapacity.SupportCapacityGeometry.angle_le_arcsin_endpoints (M.covering.1.trans_lt (sep hi))
    (M.covering.1.trans_lt (sep hj)) (reach.trans (sep hi).le) (reach.trans (sep hj).le)
  change Geometry.Basic.VectorAngle.angle _ _≤Real.arcsin (s/length (d i))+Real.arcsin (s/length (d j)) at a0
  have one (k) (mem : k∈shell Q (positiveOwners d) D.labels.1) : Real.arcsin (s/length (d k))≤724/1000 := by
    refine (Exact.Interval.InverseTrigUpper.asin_sound angles.1 ?_).trans_eq ?_
    · push_cast;exact ratio k _ (by norm_num) (radial mem)
    · norm_num
  have two {k z} (far : 181/50≤t d z) (rod : length (vsub (d k) (d z))≤2*r) :
      Real.arcsin (s/length (d k))≤666/1000 := by
    refine (Exact.Interval.InverseTrigUpper.asin_sound angles.2.1 ?_).trans_eq ?_
    · push_cast;exact ratio k _ (by norm_num) (higher far rod)
    · norm_num
  by_cases highX : 181/50≤t d x
  · linarith only [a0,two highX rodX,one j hj]
  by_cases highY : 181/50≤t d y
  · linarith only [a0,one i hi,two highY rodY]
  have same:=same_low M cap hb hx hy (le_of_not_ge highX) (le_of_not_ge highY)
  subst y
  have sq (k) (rod : length (vsub (d k) (d x))≤2*r) : sqDist (d k) (d x)≤(2*r)^2 := by
    change sqNorm (vsub (d k) (d x)) ≤ _
    rw [← length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) rod 2
  have dom:=(radiusDom M cap hx).1
  have zfar : 351/100≤q*length (d x) := by
    norm_num [q,t,DiskCovering.N29.Lower.Classification.EightPrice.radialAt,DiskCovering.N29.Lower.Classification.ShellPrice.q] at dom ⊢
    linarith only [dom]
  have far : 2*r<length (d x) := by norm_num [q,DiskCovering.N29.Lower.Classification.ShellPrice.q] at qr zfar;linarith
  have common:=Geometry.Rod.AngularWitness.common_witness_angle (by linarith only [M.covering.1] : 0≤2*r) far (sq i rodX) (sq j rodY)
  have arc:=Exact.Interval.InverseTrigUpper.asin_sound angles.2.2 (x:=2*r/length (d x)) (by
    push_cast
    apply (div_le_div_iff₀ (by linarith only [far,M.covering.1]) (by norm_num)).mpr
    have bound:=mul_le_mul_of_nonneg_right qr (length_nonneg (d x))
    have side:=mul_le_mul_of_nonneg_left zfar M.covering.1
    nlinarith only [bound,side])
  norm_num at arc;linarith only [common,arc]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.Chord
