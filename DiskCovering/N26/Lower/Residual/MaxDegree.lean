module

public import DiskCovering.N26.Lower.Residual.StarSeventeen
public import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.N26.Lower.Residual.StarSeventeen
meta import DiskCovering.Exact.Interval.RationalTrig50

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiPositiveStar Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

/-- When a deep vertex is adjacent to every other interior site, the original
central block contains the complete interior. All original hats are allowed. -/
theorem full_of_max {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    {z : Fin D.m} (hz : z∈deepSites D.center)
    (hm : (neighbors D.center z).card+1=(interiorSites D.center).card) :
    originalBlock A.root=interiorSites D.center := by
  have inQ := A.deep hz
  have off := (Finset.mem_sdiff.mp hz).2
  have sub : insert z (neighbors D.center z) ⊆ originalBlock A.root := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact inQ
    · exact block_deep_neighbors A.root (deep_bypass D.normalizedCover) inQ off (mem_neighbors.mp hi)
  have nz : z∉neighbors D.center z := fun h => (mem_neighbors.mp h).1 rfl
  have sz := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem nz,hm] at sz
  exact Finset.eq_of_subset_of_card_le (originalBlock_subset A.root) sz

theorem paired_regular {n : Nat} {c : Fin n → Point} {r : ℝ} {z : Fin n}
    (h : NormalizedCover c r) (hp : PrivateWitnesses c r) (hz : z∈deepSites c) (hr : r≤workingUpper)
    (d : Nat) (hd : (neighbors c z).card=d) (six : 6≤d) :
    (∑ f∈pairedFaces h hp hz,area f)/workingUpper^2 ≤ 2*(d:ℝ)*height (2*Real.pi/d) := by
  let a := 2*Real.pi/d
  have pos : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have dsix : (6:ℝ)≤d := by exact_mod_cast six
  have ha : a∈Set.Icc (0:ℝ) (Real.pi/3) := by
    constructor
    · dsimp [a]; positivity
    · apply (div_le_iff₀ pos).2
      nlinarith only [mul_le_mul_of_nonneg_left dsix Real.pi_pos.le]
  have cx := Real.antitoneOn_cos (show a∈Set.Icc 0 Real.pi from ⟨ha.1,by linarith [ha.2,Real.pi_pos]⟩)
    (show Real.pi/3∈Set.Icc (0:ℝ) Real.pi by constructor <;> linarith [Real.pi_pos]) ha.2
  rw [Real.cos_pi_div_three] at cx
  have sg : 0≤slope a := by
    dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.slope]
    nlinarith only [mul_nonneg (by linarith : 0≤Real.cos a-1/2) (by linarith : 0≤Real.cos a+1)]
  have hi := mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  have count := (incident_card_eq_neighbor_card h hi).trans hd
  have tilt : (∑ f : IncidentFace c z,(faceAngle f-a))=0 := by
    rw [Finset.sum_sub_distrib,angle_sum_eq_two_pi h hi,Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul]
    dsimp [a]
    field_simp [pos.ne']
    ring
  have fees := Finset.sum_le_sum (s:=Finset.univ) (fun (f : IncidentFace c z) _ =>
    pair_support h hr f (partner h hp hz f).incident (partner h hp hz f).shared ha sg)
  have zero : (∑ f : IncidentFace c z, 2*Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a*(faceAngle f-a))=0 := by
    rw [←Finset.mul_sum,tilt,mul_zero]
  have feeSum : (∑ f : IncidentFace c z, (2*height a +
      2*Geometry.UnitDiskVoronoi.VoronoiStarArea.slope a*(faceAngle f-a))) = 2*(d:ℝ)*height a := by
    rw [Finset.sum_add_distrib,zero,add_zero,Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul]
    ring
  rw [paired_sum]
  change (∑ f : IncidentFace c z, (area f.val + area (partner h hp hz f).incident.val)) /
    workingUpper^2 ≤ 2*(d:ℝ)*height a
  rwa [←Finset.sum_div,feeSum] at fees

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem trig_high :
    Exact.Interval.RationalTrig50.checkSmallSinPi (2/9) ⟨0,642788/10^6⟩=true ∧
    Exact.Interval.RationalTrig50.checkSmallCosPi (2/9) ⟨0,766045/10^6⟩=true ∧
    Exact.Interval.RationalTrig50.checkSmallSinPi (2/10) ⟨0,587786/10^6⟩=true ∧
    Exact.Interval.RationalTrig50.checkSmallCosPi (2/10) ⟨0,809018/10^6⟩=true := by native_decide

private theorem high_gap (b d : Nat) (h : (b=15 ∧ d=10) ∨ (b=16 ∧ d=9)) :
    2*(d:ℝ)*height (2*Real.pi/d) < 2*Real.pi*(6249799/1000000)-(b:ℝ)*(1167/1000) := by
  have bound (x u v : ℝ) (su : Real.sin x≤u) (cv : Real.cos x≤v) (hu : 0≤u) :
      height x≤u*(1+v) := by
    unfold height
    exact mul_le_mul su (by linarith) (by linarith [Real.neg_one_le_cos x]) hu
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have sn := (Exact.Interval.RationalTrig50.checkSmallSinPi_sound trig_high.2.2.1).2
    have cs := (Exact.Interval.RationalTrig50.checkSmallCosPi_sound trig_high.2.2.2).2
    norm_num at sn cs
    have bh := bound _ _ _ sn cs (by norm_num)
    norm_num
    ring_nf at bh ⊢
    linarith only [bh,Real.pi_gt_d20]
  · have sn := (Exact.Interval.RationalTrig50.checkSmallSinPi_sound trig_high.1).2
    have cs := (Exact.Interval.RationalTrig50.checkSmallCosPi_sound trig_high.2.1).2
    norm_num at sn cs
    have bh := bound _ _ _ sn cs (by norm_num)
    norm_num
    ring_nf at bh ⊢
    linarith only [bh,Real.pi_gt_d20]

/-- The full ninefold star at B16 and the full tenfold star at B15 cannot
occur in any competitor, for any placement of original outer caps. -/
theorem max_degree_excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (hm : D.m=26) {z : Fin D.m} (hz : z∈deepSites D.center)
    (branch : (D.B=15 ∧ (neighbors D.center z).card=10) ∨
      (D.B=16 ∧ (neighbors D.center z).card=9)) : False := by
  obtain ⟨A⟩ := frame_of_competitor D cap
  let d := (neighbors D.center z).card
  have count := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at count
  have hfull := full_of_max D A hz (by omega)
  have lower := full_pool_lower D cap A (by omega) hfull
  have equal : pairedFaces A.diagram.normalized D.prepared.private_points hz=pool A := by
    apply Finset.eq_of_subset_of_card_le (paired_in_pool A hfull _ hz)
    rw [paired_card]
    have size := pool_exact A
    rw [hfull] at size
    omega
  have upper := paired_regular A.diagram.normalized D.prepared.private_points hz (D.rho_lt.le.trans cap)
    d rfl (by dsimp [d]; omega)
  rw [equal] at upper
  exact (not_lt_of_ge (lower.trans upper)) (high_gap D.B d branch)

end
end DiskCovering.N26.Lower.Residual.Star
