module

public import DiskCovering.N24.Lower.B15.Radial.SevenPhysical
meta import DiskCovering.N24.Lower.B15.Radial.SevenPhysical

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (dot_self length length_sq)
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.SignedAngle
open Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Rod.AngularWitness DiskCovering.Geometry.Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section

private theorem incident_aperture {x w : Point} (hd : sqDist x w≤comparisonRadius^2)
    (hwall : wall≤length w) : |value x w|≤201/400 := by
  have u : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have hsep : comparisonRadius<length w :=
    (show comparisonRadius<wall by norm_num [wall,comparisonRadius,comparisonQ]).trans_le hwall
  let a := Real.arcsin (comparisonRadius/length w)
  have a0 : 0≤a := by simpa [a] using Real.arcsin_le_arcsin (div_nonneg u.le (u.trans hsep).le)
  have cap := cap_pair (endpoint_length_pos u.le hsep hd) (u.trans hsep) (u.trans hsep)
    a0 (Real.arcsin_le_pi_div_two _) (show (0:ℝ)≤0 by rfl) (by linarith [Real.pi_pos] : 0≤Real.pi/2)
    (rod_projection u.le hsep hd) (by rw [Real.cos_zero,mul_one,←sq,dot_self,length_sq])
  have rat : comparisonRadius/length w≤tau := div_le_div_of_nonneg_left u.le wall_pos hwall
  have t : Exact.Interval.RationalTrig.checkSinRadian (201/400) (245301651/509396698) 1=true := by native_decide
  have sc : tau≤Real.sin (201/400) := by
    convert (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ t).1 using 1 <;>
      norm_num [tau,wall,comparisonRadius,comparisonQ]
  have h := Real.arcsin_le_arcsin (rat.trans sc)
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])] at h
  rw [abs_value]
  linarith

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {root : InteriorVertex D.center} (P : Data D.center (originalBlock root))

/-- All seven exterior witnesses advance in the same direction. The
adjacent angular increments are bounded on both sides before relabelling. -/
theorem seven_witness_gaps (h7 : P.size=7) (hu : D.rho≤comparisonRadius) (hb : D.B=15)
    (hd : deepSites D.center⊆originalBlock root) (i : Fin P.size) :
    467/1000 ≤ value (witness D P i) (witness D P (finRotate P.size i)) ∧
    value (witness D P i) (witness D P (finRotate P.size i)) ≤ 201/200 := by
  let S := shell D P
  let W := witness D P
  let N := finRotate P.size
  have wall_ (k : Fin P.size) : wall≤length (W k) := by dsimp [wall]; linarith [(lengths D P k).1]
  have u : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have wfar (k) : comparisonRadius<length (W k) :=
    (show comparisonRadius<wall by norm_num [wall,comparisonRadius,comparisonQ]).trans_le (wall_ k)
  have sfar (k) : comparisonRadius<length (S k) := by linarith [(lengths D P k).2,comparison_lt_quarter]
  have rod (k) : sqDist (W k) (S k)≤comparisonRadius^2 ∧
      sqDist (W k) (S (N k))≤comparisonRadius^2 :=
    ⟨(outside_rods D P k).1.trans (pow_le_pow_left₀ D.radius_nonneg hu 2),
      (outside_rods D P k).2.1.trans (pow_le_pow_left₀ D.radius_nonneg hu 2)⟩
  have left (k) : |value (S k) (W k)|≤201/400 :=
    incident_aperture (by rw [sqDist_swap]; exact (rod k).1) (wall_ k)
  have right (k) : |value (W k) (S (N k))|≤201/400 := by
    rw [abs_value,angle_symm,←abs_value]
    exact incident_aperture (by rw [sqDist_swap]; exact (rod k).2) (wall_ k)
  have cut (k) : value (S k) (W k)+value (W k) (S (N k))=value (S k) (S (N k)) := by
    apply value_add_of_halfPlane (w:=W k)
    · exact dot_pos_of_common_disk u.le (sfar _) (rod k).1
    · apply dot_pos_of_common_disk u.le (wfar k)
      simpa [sqDist] using sq_nonneg comparisonRadius
    · exact dot_pos_of_common_disk u.le (sfar _) (rod k).2
  have mid : value (W i) (S (N i))+value (S (N i)) (W (N i))=value (W i) (W (N i)) := by
    apply value_add_of_halfPlane (w:=S (N i))
    · apply dot_pos_of_common_disk u.le (wfar i); rw [sqDist_swap]; exact (rod i).2
    · apply dot_pos_of_common_disk u.le (sfar (N i))
      simpa [sqDist] using sq_nonneg comparisonRadius
    · apply dot_pos_of_common_disk u.le (wfar (N i)); rw [sqDist_swap]; exact (rod (N i)).1
  have gl (j) : 92/125≤value (S j) (S (N j)) := seven_gap D P h7 hu hb hd j
  change _≤value (W i) (W (N i)) ∧ value (W i) (W (N i))≤_
  constructor
  · linarith only [mid,cut i,cut (N i),gl i,gl (N i),
      (abs_le.mp (left i)).2,(abs_le.mp (right (N i))).2]
  · linarith only [mid,(abs_le.mp (right i)).2,(abs_le.mp (left (N i))).2]

/-- Reindexing the physical twenty-rod packet preserves unit winding
and transports the bounds through its actual cyclic bijection. -/
theorem seven_angular_domain (h7 : P.size=7) (hu : D.rho≤comparisonRadius) (hb : D.B=15)
    (hd : deepSites D.center⊆originalBlock root) (Z : SevenRods D P) :
    let g := fun i => value (witness D P (Z.rim i)) (witness D P (Z.rim (finRotate 7 i)))
    (∀ i,467/1000≤g i ∧ g i≤201/200) ∧ (∑ i,g i)=2*Real.pi := by
  let g (i : Fin 7) := value (witness D P (Z.rim i)) (witness D P (Z.rim (finRotate 7 i)))
  change (∀ i,467/1000≤g i ∧ g i≤201/200) ∧ (∑ i,g i)=2*Real.pi
  constructor
  · intro i; dsimp only [g]; rw [Z.step]; exact seven_witness_gaps D P h7 hu hb hd _
  · have ht : (∑ i,g i/(2*Real.pi))=1 := by
      dsimp only [g]
      simp_rw [Z.step]
      exact (Equiv.sum_comp Z.rim (gap D P)).trans (witness_sum D P hu hd)
    rw [←Finset.sum_div,div_eq_iff (by positivity : 2*Real.pi≠0)] at ht
    simpa using ht

end
end DiskCovering.N24.Lower.B15.Radial
