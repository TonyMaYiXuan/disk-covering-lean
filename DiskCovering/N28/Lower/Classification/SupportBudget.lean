module

public import DiskCovering.N28.Lower.Classification.ActualWord
public import DiskCovering.N28.Lower.Classification.OwnerJensen
public import DiskCovering.Energy.SupportCapacity.PolygonRayCover
public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
public import DiskCovering.Geometry.CentralPatch.CentralPatchLink

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.ActualCentral
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (dot length length_sq length_vsub_triangle sqNorm)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def Frame.fiber (a : Fin C.count) := Finset.univ.filter (fun i => A.supportOwner i = a)
def Frame.multiplicity (a : Fin C.count) := (A.fiber a).card

private def chosen {a : Fin C.count} (h : A.multiplicity a = 1) :=
  (Finset.card_eq_one.mp h).choose

private theorem belongs (i : Fin A.rim.size) : i ∈ A.fiber (A.supportOwner i) := by
  simp [Frame.fiber]

private theorem chosen_eq {i : Fin A.rim.size} (h : A.multiplicity (A.supportOwner i)=1) :
    chosen A h = i := by
  have hm := belongs A i
  rw [(Finset.card_eq_one.mp h).choose_spec] at hm
  exact (Finset.mem_singleton.mp hm).symm

private def disk (a : Fin C.count) : Point :=
  if h : A.multiplicity a = 1 then (A.rim.outsideFace (chosen A h)).witness else d (C.owner a)

private def rad (a : Fin C.count) : ℝ :=
  if A.multiplicity a=0 then 0 else if A.multiplicity a=1 then upperRadius else 2*upperRadius

theorem leg (hc : NormalizedCover d upperRadius) (i : Fin A.rim.size)
    (j : Fin n) (hj : j∈(A.rim.outsideFace i).val) :
    sqDist (d j) (A.rim.outsideFace i).witness ≤ upperRadius^2 := by
  rw [sqDist_swap]
  exact cell_distance_le hc.covering ((A.rim.outsideFace i).witness_mem hc.no_three_collinear _ hj)

private theorem support_leg (hc : NormalizedCover d upperRadius) (i : Fin A.rim.size) :
    sqDist (d (C.owner (A.supportOwner i))) (A.rim.outsideFace i).witness ≤ upperRadius^2 := by
  apply leg A hc
  rw [A.supportOwner_eq,A.rim.outside_vertices]
  simp

theorem witness_far (hc : NormalizedCover d upperRadius) (i : Fin A.rim.size) :
    length (d (C.owner (A.supportOwner i))) - upperRadius ≤ length (A.rim.outsideFace i).witness := by
  have h := length_vsub_triangle (d (C.owner (A.supportOwner i))) (A.rim.outsideFace i).witness (0,0)
  rw [length_vsub_zero,length_vsub_zero] at h
  have hleg := length_le_radius_of_sqDist_le hc.covering.1 (support_leg A hc i)
  linarith

private theorem chosen_owner {a : Fin C.count} (h : A.multiplicity a=1) :
    A.supportOwner (chosen A h)=a := by
  have hm : chosen A h ∈ A.fiber a := by rw [(Finset.card_eq_one.mp h).choose_spec]; simp [chosen]
  exact (Finset.mem_filter.mp hm).2

private theorem misses_origin (hc : NormalizedCover d upperRadius) (a : Fin C.count) :
    rad A a < length (disk A a) := by
  have hfar := boundary_center_far hc.covering (C.owner_boundary a)
  have hsmall : upperRadius < 1/4 := by norm_num [upperRadius,upperRadiusQ]
  by_cases hs : A.multiplicity a=1
  · have hw := witness_far A hc (chosen A hs)
    rw [chosen_owner A hs] at hw
    simp [rad,disk,hs]
    linarith
  · by_cases hz : A.multiplicity a=0 <;> simp [rad,disk,hs,hz] <;> linarith

private theorem endpoints (hc : NormalizedCover d upperRadius) (i : Fin A.rim.size)
    (v : Fin n) (hv : v = A.rim.vertex i ∨ v = A.rim.vertex (finRotate A.rim.size i)) :
    sqDist (d v) (disk A (A.supportOwner i)) ≤ rad A (A.supportOwner i)^2 := by
  have hp : A.multiplicity (A.supportOwner i) ≠ 0 :=
    Nat.ne_of_gt (Finset.card_pos.mpr ⟨i,belongs A i⟩)
  have hleg := leg A hc i v (by rw [A.rim.outside_vertices]; rcases hv with rfl|rfl <;> simp)
  by_cases hs : A.multiplicity (A.supportOwner i)=1
  · simpa [rad,disk,hp,hs,chosen_eq A hs] using hleg
  · have h := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hleg (support_leg A hc i)
    simp only [disk,rad,ite_eq_right hp,dite_eq_right hs,ite_eq_right hs]
    nlinarith

theorem shell_pos (hc : NormalizedCover d upperRadius) (i : Fin A.rim.size) :
    0 < length (d (A.rim.vertex i)) := by
  have h := shell_far hc.covering (Finset.mem_inter.mp (A.rim.vertex_mem i)).2
  have hu : upperRadius < 1/4 := by norm_num [upperRadius,upperRadiusQ]
  linarith

private theorem short (hc : NormalizedCover d upperRadius) (i : Fin A.rim.size) :
    signedIncrement (d (A.rim.vertex i)) (d (A.rim.vertex (finRotate A.rim.size i))) < Real.pi := by
  let p := d (A.rim.vertex i)
  let q := d (A.rim.vertex (finRotate A.rim.size i))
  have hleg (v : Fin A.rim.size) (hv : v=i ∨ v=finRotate A.rim.size i) :
      sqDist (d (A.rim.vertex v)) (A.rim.outsideFace i).witness ≤ upperRadius^2 :=
    leg A hc _ _ (by rw [A.rim.outside_vertices]; rcases hv with rfl|rfl <;> simp)
  have hdist := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (hleg i (Or.inl rfl)) (hleg _ (Or.inr rfl))
  change sqDist p q ≤ _ at hdist
  have heq : sqDist p q = length p ^ 2 + length q ^ 2 - 2*dot p q := by
    rw [length_sq,length_sq]; unfold sqDist sqNorm dot; ring
  have hrad (j : Fin A.rim.size) : (1-3*upperRadius)^2 ≤ length (d (A.rim.vertex j))^2 :=
    pow_le_pow_left₀ (by norm_num [upperRadius,upperRadiusQ])
      (shell_far hc.covering (Finset.mem_inter.mp (A.rim.vertex_mem j)).2) 2
  have hn : 4*upperRadius^2 < 2*(1-3*upperRadius)^2 := by norm_num [upperRadius,upperRadiusQ]
  have hp : 0 < dot p q := by
    rw [heq] at hdist
    have h1 : (1-3*upperRadius)^2 ≤ length p^2 := hrad i
    have h2 : (1-3*upperRadius)^2 ≤ length q^2 := hrad _
    linarith
  have hlt : Geometry.Basic.VectorAngle.angle p q < Real.pi/2 :=
    Real.arccos_lt_pi_div_two.mpr (div_pos hp (mul_pos (shell_pos A hc i) (shell_pos A hc _)))
  exact (signedIncrement_le_angle (shell_pos A hc i) (shell_pos A hc _)).trans_lt
    (hlt.trans (by linarith [Real.pi_pos]))

def Frame.halfWidth (a : Fin C.count) : ℝ :=
  if A.multiplicity a=0 then 0 else if A.multiplicity a=1 then
    Real.arcsin (upperRadius/(length (d (C.owner a))-upperRadius))
    else Real.arcsin (2*upperRadius/length (d (C.owner a)))

/-- Exterior faces have only original boundary sites or shell sites, so
their angle increments telescope to the same winding on the central rim. -/
theorem Frame.shell_turn_one (hu : σ < upperRadius) :
    (∑ i : Fin A.rim.size, Geometry.Basic.SignedAngle.turn (d (A.rim.vertex i))
      (d (A.rim.vertex (finRotate A.rim.size i)))) = 1 := by
  have h := A.diagram.normalized
  have hquarter : σ < 1/4 := hu.trans (by norm_num [upperRadius,upperRadiusQ])
  apply Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one h A.diagram.radius_lt_half C
    (originalBlock_subset A.root) A.rim
  intro f hf i hi
  by_cases hO : i∈unitBoundaryCells d
  · have hfar := boundary_center_far h.covering hO
    linarith
  by_cases hS : i∈shellSites d
  · have hfar := shell_far h.covering hS
    linarith
  have hD := A.deep (show i ∈ deepSites d from Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr hO,hS⟩)
  exact ((Finset.mem_filter.mp hf).2 (Geometry.CentralPatch.CentralPatchLink.deep_face_subset h A.root hD hS f hi)).elim

/-- Angular union over the true supporters, including disconnected sets of shell
edges. Every owner contributes one disk cone, independently of its multiplicity. -/
theorem Frame.capacity (hu : σ < upperRadius) (hc : NormalizedCover d upperRadius) :
    Real.pi ≤ ∑ a, A.halfWidth a := by
  let ix (t : ℕ) : Fin A.rim.size := ⟨t%A.rim.size,Nat.mod_lt _ (by have := A.eight; omega)⟩
  let p := fun t => d (A.rim.vertex (ix t))
  have ns (t : ℕ) : ix (t+1)=finRotate A.rim.size (ix t) := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    simp only [ix,Nat.mod_add_mod]
  have hval (i : Fin A.rim.size) : ix i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hturn := A.shell_turn_one hu
  have hs : (∑ i : Fin A.rim.size, signedIncrement (p i.val) (p (i.val+1)))=2*Real.pi := by
    calc
      _ = ∑ i : Fin A.rim.size, (2*Real.pi)*Geometry.Basic.SignedAngle.turn (d (A.rim.vertex i))
          (d (A.rim.vertex (finRotate A.rim.size i))) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [p,ns,hval,←signed_value_eq_increment (shell_pos A hc i) (shell_pos A hc _),
          Geometry.Basic.SignedAngle.turn]
        field_simp [Real.pi_ne_zero]
      _ = _ := by rw [←Finset.mul_sum,hturn,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun t => signedIncrement (p t) (p (t+1))) A.rim.size] at hs
  have HB := Energy.SupportCapacity.PolygonRayCover.one_le_sum_widths p (fun t => A.supportOwner (ix t)) (disk A) (rad A)
    A.rim.size (by have := A.eight; omega) (fun t _ => shell_pos A hc (ix t)) hs.ge
    (fun t _ => by simpa only [p,ns] using short A hc (ix t))
    (fun a => by unfold rad; split_ifs <;> norm_num [upperRadius,upperRadiusQ])
    (misses_origin A hc)
    (fun i _ => endpoints A hc (ix i) _ (Or.inl rfl))
    (fun i _ => by simpa only [p,ns] using endpoints A hc (ix i) _ (Or.inr rfl))
  have term (a : Fin C.count) :
      Geometry.CentralPatch.DiskRayCone.width (disk A a) (rad A a) * Real.pi ≤ A.halfWidth a := by
    unfold Geometry.CentralPatch.DiskRayCone.width Geometry.CentralPatch.DiskRayCone.aperture
    rw [div_mul_cancel₀ _ Real.pi_ne_zero]
    by_cases hz : A.multiplicity a=0
    · simp [rad,hz,Frame.halfWidth]
    by_cases ho : A.multiplicity a=1
    · simp only [rad,Frame.halfWidth,ite_eq_right hz,ite_eq_left ho,disk,dite_eq_left ho]
      have hfar := witness_far A hc (chosen A ho)
      rw [chosen_owner A ho] at hfar
      have hown := boundary_center_far hc.covering (C.owner_boundary a)
      have hb : upperRadius < 1/4 := by norm_num [upperRadius,upperRadiusQ]
      apply Real.arcsin_le_arcsin
      exact div_le_div_of_nonneg_left hc.covering.1 (by linarith only [hown,hb]) hfar
    · simp [Frame.halfWidth,rad,disk,hz,ho]
  calc
    Real.pi ≤ (∑ a, Geometry.CentralPatch.DiskRayCone.width (disk A a) (rad A a))*Real.pi := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right HB Real.pi_pos.le
    _ ≤ _ := by rw [Finset.sum_mul]; exact Finset.sum_le_sum (fun a _ => term a)

end
end DiskCovering.N28.Lower.Classification.ActualCentral
