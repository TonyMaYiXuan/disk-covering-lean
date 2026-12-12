module

public import DiskCovering.N23.Lower.Residual.R1.SevenFanTypes
public import DiskCovering.N23.Lower.Classification.FanBandGeometry
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongSound

@[expose] public section

/-! All twelve seven-root radial bands are evaluated on the original
shallow centers and original normal/port witnesses. The fan span and
internal owner arcs come from that same oriented annulus. -/
namespace DiskCovering.N23.Lower.Residual.R1.SevenFanGeometry
open Root (U U_pos gapCap upperRadiusQ)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Residual.R1.TwoFanSelection DiskCovering.N23.Lower.Residual.R1.SevenFanTypes DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D)

def arc (c : StarCharge (D:=D)) : ℝ := (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner P c)

def net (c : StarCharge (D:=D)) : ℝ :=
  match c with
  | .inl f => edgeView D D.chosenOriginStar f.val-(eta : ℝ)*edgePhase D D.chosenOriginStar f.val
  | .inr p => originalPort D D.chosenOriginStar (shell P) p.1 p.2-
      (eta : ℝ)*edgePhase D D.chosenOriginStar p.1.val/2

theorem radius_mem (i : Fin D.centralBoundary.size) :
    length (D.center (D.centralBoundary.vertex i))/U ∈ Set.Icc (1 : ℝ) 5 := by
  have hlo := D.fan_center_radius_lower i
  have hhi := D.center_radius_le_one (D.centralBoundary.vertex i)
  refine ⟨(le_div_iff₀ U_pos).mpr ?_,(div_le_iff₀ U_pos).mpr ?_⟩
  · simpa only [one_mul] using hlo.le
  · have hU : (1 : ℝ) < 5*U := by norm_num [U, upperRadiusQ]
    linarith only [hhi,hU]

theorem demand : 1 ≤ (∑ c : StarCharge (D:=D),net P c)+2*(eta : ℝ) := by
  have hv := Finset.sum_le_sum (fun f (_ : f∈(Finset.univ : Finset (PatchFace D D.chosenOriginStar))) =>
    original_ear_view D D.chosenOriginStar (shell P) f)
  have hview := edgeView_demand D D.chosenOriginStar (shell P)
  have hphase := edgePhase_budget D D.chosenOriginStar
  rw [sum_faces D D.chosenOriginStar] at hview hphase
  have hp := mul_le_mul_of_nonneg_left hphase (show (0 : ℝ) ≤ eta by norm_num [eta])
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [net,Fin.sum_univ_two,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.sum_div] at hv ⊢
  nlinarith only [hv,hview,hp]

theorem original_port_phase (f : PatchFace D D.chosenOriginStar) (k : Fin 2) :
    originalPort D D.chosenOriginStar (shell P) f k ≤
      DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort (arc P (.inr (f,k))) (edgePhase D D.chosenOriginStar f.val) := by
  have hs := r1_all_patches_short D D.chosenOriginStar P.boundary P.shell_card P.deep P.outside f
  exact DiskCovering.N23.Lower.Geometry.SharedEarPort.phase_bound (D.physical_arc _) (edgePhase_mem D D.chosenOriginStar f.val)
    (D.support_witness_shadow_radius _) (port_original_rods D D.chosenOriginStar (shell P) f hs k).1
    (port_original_rods D D.chosenOriginStar (shell P) f hs k).2

theorem original_port_endpoint (f : PatchFace D D.chosenOriginStar) (k : Fin 2)
    (i : Fin D.centralBoundary.size) (hi : D.centralBoundary.vertex i=other f.val k) :
    originalPort D D.chosenOriginStar (shell P) f k ≤
      DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal (arc P (.inr (f,k)))/2+
        Real.sin (Real.pi*edgePhase D D.chosenOriginStar f.val)*D.fanRadialAngle i/4 := by
  have hs := r1_all_patches_short D D.chosenOriginStar P.boundary P.shell_card P.deep P.outside f
  have h := DiskCovering.N23.Lower.Geometry.SharedEarPort.endpoint_bound (D.physical_arc _)
    (edgePhase_mem D D.chosenOriginStar f.val) (D.support_witness_shadow_radius _)
    (port_original_rods D D.chosenOriginStar (shell P) f hs k).1
    (port_original_rods D D.chosenOriginStar (shell P) f hs k).2
    (original_spoke_bounds D D.chosenOriginStar (shell P) (endpoint D D.chosenOriginStar f.val k)).1
  simpa only [originalPort,fanRadialAngle,hi,DiskCovering.N23.Lower.Geometry.SharedEarPort.radialAngle,arc,owner,chargeOwner,
    chargeEdge,portArc] using h

theorem original_port_tip (f : PatchFace D D.chosenOriginStar) (k : Fin 2)
    (i : Fin D.centralBoundary.size) (hi : D.centralBoundary.vertex i=earVertex D D.chosenOriginStar f) :
    originalPort D D.chosenOriginStar (shell P) f k ≤
      DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort (arc P (.inr (f,k))) (edgePhase D D.chosenOriginStar f.val)+
        (D.fanRadialAngle i-DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal (arc P (.inr (f,k))))/4 := by
  have hs := r1_all_patches_short D D.chosenOriginStar P.boundary P.shell_card P.deep P.outside f
  have hfar : U < length (D.center (earVertex D D.chosenOriginStar f)) := by
    rw [←hi]
    exact D.fan_center_radius_lower i
  have h := DiskCovering.N23.Lower.Geometry.SharedEarPort.tip_bound (D.physical_arc _)
    (edgePhase_mem D D.chosenOriginStar f.val) (D.support_witness_shadow_radius _)
    (port_original_rods D D.chosenOriginStar (shell P) f hs k).1
    (port_original_rods D D.chosenOriginStar (shell P) f hs k).2 hfar
  simpa only [originalPort,fanRadialAngle,hi,DiskCovering.N23.Lower.Geometry.SharedEarPort.radialAngle,arc,owner,chargeOwner,
    chargeEdge,portArc] using h

theorem normal_band_ratio {d : DiskCovering.N23.Lower.Geometry.FanBandCertificate.Certificate}
    (hd : DiskCovering.N23.Lower.Geometry.FanBandCertificate.check d=true) (hpos : ∀ k,0<D.fanLength k)
    (i : Fin D.centralBoundary.size) (f : NormalFace D D.chosenOriginStar)
    (hc : (Sum.inl f : StarCharge (D:=D))∈group P i)
    (hl : (d.lower : ℝ) ≤ length (D.center (D.centralBoundary.vertex i))/U) :
    (d.ratio : ℝ)*edgeView D D.chosenOriginStar f.val ≤ edgePhase D D.chosenOriginStar f.val := by
  have hgate := DiskCovering.N23.Lower.Geometry.FanBandCertificate.ratio_gate hd
  have hrad : U*(d.lower : ℝ) ≤ length (D.center (D.centralBoundary.vertex i)) := by
    have h := (le_div_iff₀ U_pos).mp hl
    simpa only [mul_comm] using h
  obtain ⟨k,hk⟩ := normal_endpoint P hpos i f hc
  have for_end (k l : Fin 2) (hne : k≠l) (hk : D.centralBoundary.vertex i=other f.val k) :
      (d.ratio : ℝ)*edgeView D D.chosenOriginStar f.val ≤ edgePhase D D.chosenOriginStar f.val := by
    have hcap := normal_capacity D D.chosenOriginStar f
    rw [edgeView_reorder D D.chosenOriginStar f.val k l hne] at hcap ⊢
    rw [hk] at hrad
    exact DiskCovering.N23.Lower.Geometry.NormalFanPhase.actual_ratio (D.physical_arc _) (edgePhase_mem D D.chosenOriginStar f.val)
      hcap (chord_phase_reorder D D.chosenOriginStar f.val k l hne) hrad
      hgate.1.le hgate.2.1 hgate.2.2
  fin_cases k
  · exact for_end 0 1 (by decide) hk
  · exact for_end 1 0 (by decide) hk

theorem radial_band_angle {d : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.Certificate}
    (hd : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check d=true) (i : Fin D.centralBoundary.size)
    (hl : (d.radius.lower : ℝ) ≤ length (D.center (D.centralBoundary.vertex i))/U) :
    D.fanRadialAngle i ≤ (d.angle : ℝ) := by
  have h := DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.angle_bound hd (radius_mem (D:=D) i).1 hl
  have he : 1/(length (D.center (D.centralBoundary.vertex i))/U)=
      U/length (D.center (D.centralBoundary.vertex i)) := by
    field_simp [U_pos.ne',(U_pos.trans (D.fan_center_radius_lower i)).ne']
  rw [he] at h
  exact h

theorem endpoint_price {d : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.Certificate}
    (hd : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check d=true) (hpos : ∀ k,0<D.fanLength k)
    (f : PatchFace D D.chosenOriginStar) (hunique : ∀ g : PatchFace D D.chosenOriginStar,g=f)
    (i : Fin D.centralBoundary.size) (hk : d.kind=DiskCovering.N23.Lower.Residual.R1.SevenFanTypes.kind f i)
    (hl : (d.radius.lower : ℝ) ≤ length (D.center (D.centralBoundary.vertex i))/U)
    (c : StarCharge (D:=D)) (hc : c∈group P i) :
    net P c+((arcPrice : ℝ)+(d.localPrice : ℝ))*arc P c ≤
      DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.endpointCost d (normalFlag c) := by
  cases c with
  | inl g =>
    have hne : d.kind≠.T := by rw [hk]; exact normal_kind_ne_tip P hpos f i g hc
    have hratio := normal_band_ratio P (DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.components hd).1 hpos i g hc hl
    exact DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.normal_bound hd hne (D.physical_arc _)
      (edgePhase_mem D D.chosenOriginStar g.val) (normal_capacity D D.chosenOriginStar g) hratio
  | inr p =>
    obtain ⟨g,k⟩ := p
    rw [hunique g] at hc ⊢
    have hne : d.kind≠.N := by rw [hk]; exact port_kind_ne_normal P hpos f i k hc
    apply DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.port_bound hd hne (D.physical_arc _)
      (edgePhase_mem D D.chosenOriginStar f.val) (original_port_phase P f k)
    · intro hM
      have htype := kind_endpoint f i (hk.symm.trans hM)
      have hother := ((port_mem_group P hpos i f k).mp hc).resolve_right htype.1
      have hraw := original_port_endpoint P f k i hother
      have ha := radial_band_angle hd i hl
      have hsine : 0 ≤ Real.sin (Real.pi*edgePhase D D.chosenOriginStar f.val) :=
        Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le (edgePhase_mem D D.chosenOriginStar f.val).1)
          (by nlinarith only [Real.pi_pos,(edgePhase_mem D D.chosenOriginStar f.val).2])
      have hm := mul_le_mul_of_nonneg_left ha hsine
      simp only [arc] at hraw
      linarith only [hraw,hm]
    · intro hT
      have htip := (kind_tip f i).mp (hk.symm.trans hT)
      have hraw := original_port_tip P f k i htip
      have ha := radial_band_angle hd i hl
      simp only [arc] at hraw
      linarith only [hraw,ha]

theorem group_arc (hpos : ∀ k,0<D.fanLength k) (i : Fin D.centralBoundary.size) :
    (∑ c∈group P i,arc P c)=(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (previous D.centralBoundary i))+
      (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner i) := by
  have hb := Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.chargeEdge_bijective D D.chosenOriginStar (shell P)
    (P.full_charge.trans P.rim.symm)
  have hi : (group P i).image (edge P)={previous D.centralBoundary i,i} := by
    ext e
    constructor
    · intro he
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp he
      rcases (mem_group_iff_edge P hpos i c).mp hc with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
    · intro he
      obtain ⟨c,hc⟩ := hb.2 e
      refine Finset.mem_image.mpr ⟨c,?_,hc⟩
      apply (mem_group_iff_edge P hpos i c).mpr
      change chargeEdge D D.chosenOriginStar (shell P) c = _ ∨
        chargeEdge D D.chosenOriginStar (shell P) c = _
      rw [hc]
      exact (Finset.mem_insert.mp he).imp_right Finset.mem_singleton.mp
  calc
    _ = ∑ e∈(group P i).image (edge P),(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner e) := by
      rw [Finset.sum_image (fun a _ b _ (h : edge P a = edge P b) => hb.1 h)]
      rfl
    _ = _ := by rw [hi,Finset.sum_pair (D.previous_ne_self i)]

theorem group_bound {d : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.Certificate}
    (hd : DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.check d=true) (hpos : ∀ k,0<D.fanLength k)
    (f : PatchFace D D.chosenOriginStar) (hunique : ∀ g : PatchFace D D.chosenOriginStar,g=f)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=3)
    (hk : d.kind=DiskCovering.N23.Lower.Residual.R1.SevenFanTypes.kind f i)
    (hband : (d.radius.lower : ℝ) ≤ length (D.center (D.centralBoundary.vertex i))/U ∧
      length (D.center (D.centralBoundary.vertex i))/U ≤ (d.radius.upper : ℝ)) :
    (∑ c∈group P i,net P c)+(outerPrice : ℝ)*D.threeFanArc P.outside i+
      (arcPrice : ℝ)*(∑ c∈group P i,arc P c) ≤ (d.bound : ℝ) := by
  have hg := D.actual_three_fan_band (DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.components hd).1
    P.boundary P.outside P.caps i hi hband.2
  apply DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.cluster_bound hd (group P i) normalFlag
    (group_card P hpos i) (by rw [hk]; exact group_normal_count P hpos f hunique i)
    (arc P) (net P) hg.1 hg.2
  · rw [group_arc P hpos]
    exact D.three_step_arc_decomposition P.outside i hi
  · exact endpoint_price P hd hpos f hunique i hk hband.1

theorem fan_resource (hpos : ∀ k,0<D.fanLength k)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    1-2*(gapCap : ℝ) ≤ D.threeFanArc P.outside i+D.threeFanArc P.outside j+
      ∑ c∈outside P i j,arc P c := by
  have h := shadow_subset_arc_resource D D.chosenOriginStar (shell P)
    (D.support_injective_of_positive_fans P.outside P.caps hpos)
    (outside P i j) (D.threeFanPairOwners P.outside i j) (outside_cluster_disjoint P i j)
  rw [outside_card P hpos i j hne hi hj,
    D.threeFanPairOwners_card P.boundary P.outside P.caps hpos i j hne hi hj,
    D.threeFanPairOwners_arc P.boundary P.outside P.caps hpos i j hne hi hj] at h
  simp only [P.boundary] at h
  norm_num only [Nat.cast_ofNat] at h
  simp only [arc, owner]
  linarith only [h]

end
end DiskCovering.N23.Lower.Residual.R1.SevenFanGeometry
