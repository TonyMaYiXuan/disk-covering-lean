module

public import DiskCovering.N25.Lower.B15.ShellChord.Short
public import DiskCovering.N25.Lower.B16.Plane.Short.Radial

@[expose] public section

/-! A coordinate realization on one chart of the true SSS face and all
sixteen exterior halfsteps. No interior center is selected as a hub. -/

namespace DiskCovering.N25.B15.ShellChord.Physical

open Classification Classification.B16CandidateSource UnitDiskVoronoi SupportCapacity
open Chart B16.LensEnvelope PolarChordDistance
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)

noncomputable def radiusAt (h : Nat) : ℝ := length (node P h)/Chart.U

theorem witness_radial (i : Fin 8) :
    radialT Chart.U (P.arc i)-1≤length (P.outside i).witness/Chart.U := by
  have hw := SupportCapacityGeometry.boundary_face_witness_radial C.boundary
    (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos C.general_position.no_three
    (P.ownerIndex i) (P.outside i) (by rw [P.outside_vertices]; simp)
  exact (le_div_iff₀ Residual.Capacity.upper_pos).mpr (by simpa [Frame.arc,Chart.U,mul_comm] using hw)

theorem center_radial (i : Fin 8) :
    radialT Chart.U (P.arc i)-2≤P.endpointRadius i := by
  have hc := SupportCapacityGeometry.boundary_face_center_radial C.boundary
    (CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos C.general_position.no_three
    (P.ownerIndex i) (P.outside i) (by rw [P.outside_vertices]; simp)
    (P.shell i) (by rw [P.outside_vertices]; simp)
  exact (le_div_iff₀ Residual.Capacity.upper_pos).mpr (by simpa [Frame.arc,Chart.U,mul_comm] using hc)

theorem radial_minimum (i : Fin 8) : 1/Chart.U-1≤radialT Chart.U (P.arc i) := by
  have a := P.arc_physical i
  have hh := radialT_monotoneOn Residual.Capacity.upper_pos Residual.Capacity.upper_sq
    (show (0:ℝ)∈physicalDomain Chart.U from ⟨le_rfl,a.1.trans a.2⟩) a a.1
  have z : radialT Chart.U 0=1/Chart.U-1 := by
    simp only [radialT,outerRadius,radialRoot,mul_zero,Real.sin_zero,Real.cos_zero,
      zero_pow (by decide : 2≠0),sub_zero,Real.sqrt_sq Residual.Capacity.upper_pos.le]
    field_simp [ne_of_gt Residual.Capacity.upper_pos]
  simpa only [z,Frame.arc,Chart.U] using hh

theorem radius_min (h : Nat) : 1/Chart.U-(if h%2=0 then 3 else 2)≤radiusAt P h := by
  have t := radial_minimum P (shellSlot h)
  by_cases he : h%2=0
  · simp only [radiusAt,node,ite_eq_left he]
    have hc := center_radial P (shellSlot h)
    dsimp only [Frame.endpointRadius] at hc
    linarith only [hc,t]
  · simp only [radiusAt,node,ite_eq_right he]
    linarith only [witness_radial P (shellSlot h),t]

theorem face_mem (F : VoronoiFace C.center) : inUnitDisk F.witness :=
  (F.witness_mem C.general_position.no_three _ (F.labels_mem 0)).1

theorem node_mem (h : Nat) : inUnitDisk (node P h) := by
  by_cases he : h%2=0
  · rw [node, ite_eq_left he]
    exact (unitDisk_iff _).mpr (by nlinarith only [C.normalizedCover.radial_wall (P.shell (shellSlot h)), sq_nonneg ρ])
  · exact (by simpa only [node,ite_eq_right he] using face_mem (P.outside (shellSlot h)))

theorem radiusAt_bounds (h : Nat) : 0≤radiusAt P h ∧ radiusAt P h≤5 := by
  have hd := node_mem P h
  have hl : length (node P h)≤1 := length_le_of_sq_le (by norm_num)
    (by simpa [inUnitDisk,sqNorm,sqDist] using hd)
  exact ⟨div_nonneg (length_nonneg _) Residual.Capacity.upper_pos.le,
    (div_le_iff₀ Residual.Capacity.upper_pos).mpr (hl.trans (by
      norm_num [Chart.U,Residual.Capacity.upper,AngularCaps.upper]))⟩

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

theorem witness_plane (i : Fin 8) (d : RadialPlane.Certificate)
    (checked : RadialPlane.check B16.LensEnvelope.U B16.LensEnvelope.A B16.LensEnvelope.B d=true) :
    (d.intercept:ℝ)+(d.arcPrice:ℝ)*P.arc i+1≤length (P.outside i).witness/Chart.U := by
  have h := RadialPlane.profile_lower checked Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [B]) (P.arc_physical i)
  have hw := witness_radial P i
  dsimp only [Frame.arc, Chart.U] at hw ⊢
  change (d.intercept:ℝ)+(d.arcPrice:ℝ)*C.boundary.arcShare (P.ownerIndex i)+2 ≤ radialT Residual.Capacity.upper (C.boundary.arcShare (P.ownerIndex i)) at h
  linarith only [h,hw]

theorem shell_plane (i : Fin 8) (before : Bool) (d : RadialPlane.Certificate)
    (checked : RadialPlane.check B16.LensEnvelope.U B16.LensEnvelope.A B16.LensEnvelope.B d=true)
    (nonneg : 0≤d.turnPrice) :
    (d.intercept:ℝ)+(d.arcPrice:ℝ)*P.arc (Frame.incident i before)+
    (d.turnPrice:ℝ)*P.endpointHalf i before≤P.endpointRadius i := by
  obtain ⟨hp,hl,_,_,hb⟩ := P.endpoint_facts i before
  have actual := (RadialPlane.sound checked Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le hp (by norm_num [B]; simpa only [abs_abs] using hb)).trans hl
  have h := mul_le_mul_of_nonneg_left (le_abs_self (P.endpointHalf i before))
    (by exact_mod_cast nonneg : (0:ℝ)≤(d.turnPrice:ℝ))
  linarith only [actual,h]

theorem projected_limit  (k : Fin 7) (i : Fin 8) {g : ℝ}
    (hg : g≤SupportCapacity.F Residual.Capacity.upper (P.arc i)/2) :
    ((entry k).arcPrice:ℝ)*P.arc i+((entry k).turnPrice:ℝ)*g≤((entry k).limit:ℝ) := by
  have a := P.arc_box i
  fin_cases k
  · change ((1 : ℚ):ℝ)*P.arc i+(((11/5) : ℚ):ℝ)*g≤(((10298553/50000000) : ℚ):ℝ)
    have h3 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((171299/1000000) : ℚ):ℝ)-(((13/20) : ℚ):ℝ)*P.arc i := P.cap_price 3 i .F rfl
    have h4 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((96421/500000) : ℚ):ℝ)-((1 : ℚ):ℝ)*P.arc i := P.cap_price 4 i .F rfl
    push_cast at h3 h4 ⊢
    linarith only [hg,a.1,a.2,h3,h4]
  · change ((1 : ℚ):ℝ)*P.arc i+((3 : ℚ):ℝ)*g≤(((25848729/100000000) : ℚ):ℝ)
    have h3 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((171299/1000000) : ℚ):ℝ)-(((13/20) : ℚ):ℝ)*P.arc i := P.cap_price 3 i .F rfl
    have h4 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((96421/500000) : ℚ):ℝ)-((1 : ℚ):ℝ)*P.arc i := P.cap_price 4 i .F rfl
    push_cast at h3 h4 ⊢
    linarith only [hg,a.1,a.2,h3,h4]
  · change ((1 : ℚ):ℝ)*P.arc i+((4 : ℚ):ℝ)*g≤(((16413487/50000000) : ℚ):ℝ)
    have h2 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((80157/500000) : ℚ):ℝ)-(((21/50) : ℚ):ℝ)*P.arc i := P.cap_price 2 i .F rfl
    have h3 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((171299/1000000) : ℚ):ℝ)-(((13/20) : ℚ):ℝ)*P.arc i := P.cap_price 3 i .F rfl
    push_cast at h2 h3 ⊢
    linarith only [hg,a.1,a.2,h2,h3]
  · change (((17/10) : ℚ):ℝ)*P.arc i+(((8/5) : ℚ):ℝ)*g≤(((5485363/25000000) : ℚ):ℝ)
    have h5 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((7123/31250) : ℚ):ℝ)-(((3/2) : ℚ):ℝ)*P.arc i := P.cap_price 5 i .F rfl
    have h6 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((69957/250000) : ℚ):ℝ)-(((11/5) : ℚ):ℝ)*P.arc i := P.cap_price 6 i .F rfl
    push_cast at h5 h6 ⊢
    linarith only [hg,a.1,a.2,h5,h6]
  · change (((17/10) : ℚ):ℝ)*P.arc i+(((11/5) : ℚ):ℝ)*g≤(((12721809/50000000) : ℚ):ℝ)
    have h5 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((7123/31250) : ℚ):ℝ)-(((3/2) : ℚ):ℝ)*P.arc i := P.cap_price 5 i .F rfl
    have h6 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((69957/250000) : ℚ):ℝ)-(((11/5) : ℚ):ℝ)*P.arc i := P.cap_price 6 i .F rfl
    push_cast at h5 h6 ⊢
    linarith only [hg,a.1,a.2,h5,h6]
  · change (((5/2) : ℚ):ℝ)*P.arc i+((1 : ℚ):ℝ)*g≤(((12350167/50000000) : ℚ):ℝ)
    have h7 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((71129/200000) : ℚ):ℝ)-(((16/5) : ℚ):ℝ)*P.arc i := P.cap_price 7 i .F rfl
    push_cast at h7 ⊢
    linarith only [hg,a.1,a.2,h7]
  · change (((5/2) : ℚ):ℝ)*P.arc i+(((8/5) : ℚ):ℝ)*g≤(((13998349/50000000) : ℚ):ℝ)
    have h6 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((69957/250000) : ℚ):ℝ)-(((11/5) : ℚ):ℝ)*P.arc i := P.cap_price 6 i .F rfl
    have h7 : SupportCapacity.F Residual.Capacity.upper (P.arc i) ≤
        (((71129/200000) : ℚ):ℝ)-(((16/5) : ℚ):ℝ)*P.arc i := P.cap_price 7 i .F rfl
    push_cast at h6 h7 ⊢
    linarith only [hg,a.1,a.2,h6,h7]

theorem endpoint_price  (k : Fin 7) (i : Fin 8) (side : Bool) :
    Real.arcsin (1/P.endpointRadius i)/Real.pi≤((entry k).upper:ℝ)-
      (((entry k).arcPrice:ℝ)*P.arc (Frame.incident i side)+
       ((entry k).turnPrice:ℝ)*|P.endpointHalf i side|) := by
  obtain ⟨hp,hl,hs,hF,hg⟩ := P.endpoint_facts i side
  exact (entry k).sound (checked k) hp (by norm_num [B]; simpa only [abs_abs] using hg) hl hs (abs_nonneg _)
    (projected_limit P k _ hF)

theorem ear_price  (k : Fin 7) (i : Fin 8) (he : P.Ear i) (l r : Bool) :
    let j := nextShell (nextShell i)
    P.earPath i+((entry k).arcPrice:ℝ)/2*
      (P.arc (Frame.incident i l)+P.arc (Frame.incident j r))+
      ((entry k).turnPrice:ℝ)/2*(P.endpointHalf i l+P.endpointHalf j r) ≤ ((entry k).upper:ℝ) := by
  let j := nextShell (nextShell i)
  have h := (le_abs_self _).trans (P.ear_endpoint_turn i he)
  have first := endpoint_price P k i l
  have last := endpoint_price P k j r
  have pos : (0:ℝ)≤((entry k).turnPrice:ℝ) := by
    have chk := checked k
    simp only [Source.check,Bool.and_eq_true] at chk
    exact_mod_cast (of_decide_eq_true chk.1).2.1
  have a := mul_le_mul_of_nonneg_left (le_abs_self (P.endpointHalf i l)) pos
  have b := mul_le_mul_of_nonneg_left (le_abs_self (P.endpointHalf j r)) pos
  nlinarith only [h,first,last,a,b]

theorem radius_projection (t : ℝ) (h : Nat) (n : Point) (hn : sqNorm n≤1) :
    dot n (place P t (node P h))≤radiusAt P h := by
  calc
    _ ≤ length n*length (place P t (node P h)) := dot_le_length_mul _ _
    _ ≤ 1*length (place P t (node P h)) := mul_le_mul_of_nonneg_right
      (length_le_of_sq_le (by norm_num) (by simpa only [one_pow] using hn)) (length_nonneg _)
    _ = _ := by rw [one_mul,place_length]; rfl

noncomputable def earFace (he : P.Ear 0) : VoronoiFace C.center := (P.ear_face 0 he).choose

theorem earFace_rod (t : ℝ) (he : P.Ear 0) (v : Fin 8) (hv : v=0 ∨ v=1 ∨ v=2) :
    sqDist (place P t (earFace P he).witness) (place P t (C.center (P.shell v)))≤1 := by
  have hs := (P.ear_face 0 he).choose_spec
  change (earFace P he).val={P.shell 0,P.shell 1,P.shell 2} at hs
  have hm : P.shell v∈(earFace P he).val := by
    rw [hs]; rcases hv with rfl | rfl | rfl <;> simp
  rw [place_distance]
  exact (div_le_iff₀ (sq_pos_of_pos (show 0<Chart.U from Residual.Capacity.upper_pos))).mpr (by
    simpa using (earFace P he).witness_rod (CapacityGeometry.cover_upper C) C.general_position.no_three hm)

/-- Fix one similarity for all strips, all contraction stages and the original ear. -/
noncomputable def rotation : ℝ := (Chart.common_gauge P Finset.univ).choose

noncomputable def Z (he : P.Ear 0) (j : Nat) : Point := place P (rotation P)
  (if j<16 then node P j else (earFace P he).witness)

theorem Z_gauge (he : P.Ear 0) (j : Fin 16) :
    Z P he j.val=polarPoint (radiusAt P j.val) (2*Real.pi*theta P Finset.univ j.val) := by
  simpa only [Z,ite_eq_left j.isLt,rotation,radiusAt] using (Chart.common_gauge P Finset.univ).choose_spec j

theorem Z_box (he : P.Ear 0) (j : Nat) : |(Z P he j).1|≤5 ∧ |(Z P he j).2|≤5 := by
  apply Chart.box_of_inUnitDisk
  by_cases h : j<16
  · simpa only [ite_eq_left h] using node_mem P j
  · simpa only [ite_eq_right h] using face_mem (earFace P he)

theorem Z_next (he : P.Ear 0) (j : Fin 16) :
    sqDist (Z P he j.val) (Z P he ((j.val+1)%16))≤1 := by
  have eq : node P ((j.val+1)%16)=node P (j.val+1) := by
    fin_cases j <;> rfl
  simpa only [Z,ite_eq_left j.isLt,ite_eq_left (Nat.mod_lt _ (by decide : 0<16)),eq] using
    node_rod P (rotation P) j.val

theorem Z_ear (he : P.Ear 0) (j : Fin 8) (hj : j=0 ∨ j=1 ∨ j=2) :
    sqDist (Z P he 16) (Z P he (2*j.val))≤1 := by
  rcases hj with rfl | rfl | rfl
  · exact earFace_rod P (rotation P) he 0 (by decide)
  · exact earFace_rod P (rotation P) he 1 (by decide)
  · exact earFace_rod P (rotation P) he 2 (by decide)

theorem Z_projection (he : P.Ear 0) (j : Fin 16) (n : Point) (hn : sqNorm n≤1) :
    dot n (Z P he j.val)≤radiusAt P j.val := by
  simpa only [Z,ite_eq_left j.isLt] using radius_projection P (rotation P) j.val n hn

noncomputable abbrev point {d : Option (Fin 8)} (domain : P.Profile [0] d) (i : Nat) : Point :=
  Z P (domain.1 0 (by decide)) i

end
end DiskCovering.N25.B15.ShellChord.Physical
