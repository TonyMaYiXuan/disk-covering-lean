module

public import DiskCovering.N24.Lower.Minimality.B15SevenShell
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive
public import DiskCovering.Geometry.Radial.DiskRadialShadow
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N24.Lower.Minimality.B15SevenShell
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
meta import DiskCovering.Geometry.Radial.DiskRadialShadow

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius comparison_lt_quarter)
open Geometry.Radial (RadialStrictVoronoiCover radialProjectionAt radialProjectionAt_nonexpansive radialProjectionAt_ray sqDist_swap sqDist_vsmul)
open Geometry.Basic (length length_vsub_swap vsmul)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.CentralPatch.CentralPatchBoundary Geometry.UnitDiskVoronoi.VoronoiPatchWinding Geometry.Basic.SignedAngle Energy.SupportCapacity.SupportCapacityGeometry Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section

def wall : ℝ := 1-2*comparisonRadius
def tau : ℝ := comparisonRadius/wall
def project (p : Point) := vsmul (1/wall) (radialProjectionAt wall p)

theorem wall_pos : 0<wall := by norm_num [wall,comparisonRadius,comparisonQ]
theorem tau_pos : 0<tau := by norm_num [tau,wall,comparisonRadius,comparisonQ]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {root : InteriorVertex D.center} (P : Data D.center (originalBlock root))

def shell (i : Fin P.size) : Point := D.center (P.vertex i)
def witness (i : Fin P.size) : Point := (P.outsideFace i).witness
def gap (i : Fin P.size) : ℝ := turn (witness D P i) (witness D P (finRotate P.size i))

/-- Both rods at a rim edge have exactly the same original IIO witness, as
does the owner rod, even when one owner supports more than one rim edge. -/
theorem outside_rods (i : Fin P.size) :
    sqDist (witness D P i) (shell D P i) ≤ D.rho^2 ∧
    sqDist (witness D P i) (shell D P (finRotate P.size i)) ≤ D.rho^2 ∧
    sqDist (witness D P i) (D.center (P.support i)) ≤ D.rho^2 := by
  have z (j) (hj : j∈(P.outsideFace i).val) :
      sqDist (witness D P i) (D.center j) ≤ D.rho^2 :=
    cell_distance_le D.covering ((P.outsideFace i).witness_mem D.normalizedCover.no_three_collinear j hj)
  refine ⟨z _ ?_,z _ ?_,z _ ?_⟩ <;> rw [P.outside_vertices] <;> simp

theorem lengths (i : Fin P.size) :
    1-2*D.rho≤length (witness D P i) ∧ 1-3*D.rho≤length (shell D P i) := by
  have h := outside_rods D P i
  have hs := boundary_center_far D.covering (P.support_outer i)
  have hlen := length_le_radius_of_sqDist_le D.radius_nonneg h.2.2
  have ud : 1-2*D.rho ≤ length (witness D P i) := by
    have ht := length_lower_of_near hs (by simpa only [length_vsub_swap] using hlen)
    linarith
  have ht := length_lower_of_near ud (length_le_radius_of_sqDist_le D.radius_nonneg h.1)
  exact ⟨ud,by linarith⟩

theorem rim_sum (hu : D.rho≤comparisonRadius) (hdeep : deepSites D.center⊆originalBlock root) :
    (∑ i,turn (shell D P i) (shell D P (finRotate P.size i)))=1 := by
  apply central_boundary_turn_one D.normalizedCover D.rho_half D.boundary (originalBlock_subset root) P
  intro f hf i hi
  by_cases ho : i∈unitBoundaryCells D.center
  · linarith [boundary_center_far D.covering ho,comparison_lt_quarter]
  by_cases hs : i∈shellSites D.center
  · linarith [shell_far D.covering hs,comparison_lt_quarter]
  have hdeepi : i∈deepSites D.center := Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr ho,hs⟩
  exact False.elim ((Finset.mem_filter.mp hf).2
    (Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover root (hdeep hdeepi) hs f hi))

/-- Replace every original shell side by its two IIO rods, then recombine
the rods at the next shell site. Both replacements occur in genuine disks
disjoint from the origin. -/
theorem witness_sum (hu : D.rho≤comparisonRadius) (hdeep : deepSites D.center⊆originalBlock root) :
    ∑ i, gap D P i=1 := by
  let S := shell D P
  let W := witness D P
  let N := finRotate P.size
  have fs (i : Fin P.size) : D.rho<length (S i) := by
    linarith [(lengths D P i).2,comparison_lt_quarter]
  have fw (i : Fin P.size) : D.rho<length (W i) := by
    linarith [(lengths D P i).1,comparison_lt_quarter]
  have aa (i : Fin P.size) :
      turn (S i) (W i)+turn (W i) (S (N i))=turn (S i) (S (N i)) := by
    have a := outside_rods D P i
    apply turn_add_of_halfPlane (w:=W i)
    · exact dot_pos_of_common_disk D.radius_nonneg (fs i) a.1
    · apply dot_pos_of_common_disk D.radius_nonneg (fw i); simpa [sqDist] using sq_nonneg D.rho
    · exact dot_pos_of_common_disk D.radius_nonneg (fs (N i)) a.2.1
  have bb (i : Fin P.size) :
      turn (W i) (S (N i))+turn (S (N i)) (W (N i))=turn (W i) (W (N i)) := by
    apply turn_add_of_halfPlane (w:=S (N i))
    · apply dot_pos_of_common_disk D.radius_nonneg (fw i)
      rw [sqDist_swap]; exact (outside_rods D P i).2.1
    · apply dot_pos_of_common_disk D.radius_nonneg (fs (N i)); simpa [sqDist] using sq_nonneg D.rho
    · apply dot_pos_of_common_disk D.radius_nonneg (fw (N i))
      rw [sqDist_swap]; exact (outside_rods D P (N i)).1
  have he := rim_sum D P hu hdeep
  change (∑ i,turn (S i) (S (N i)))=1 at he
  change (∑ i,turn (W i) (W (N i)))=1
  calc
    _ = ∑ i,(turn (W i) (S (N i))+turn (S (N i)) (W (N i))) := Finset.sum_congr rfl (fun i _ => (bb i).symm)
    _ = (∑ i,turn (W i) (S (N i))) + ∑ i,turn (S i) (W i) := by
      rw [Finset.sum_add_distrib]
      congr 1
      exact Equiv.sum_comp N (fun j => turn (S j) (W j))
    _ = ∑ i,turn (S i) (S (N i)) := by
      rw [add_comm,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => aa i)
    _ = 1 := he

theorem gap_abs (hu : D.rho≤comparisonRadius) (i : Fin P.size) : |gap D P i|≤4/25 := by
  let j := finRotate P.size i
  let x := witness D P i
  let y := witness D P j
  have wx : wall≤length x := by unfold wall; linarith [(lengths D P i).1]
  have wy : wall≤length y := by unfold wall; linarith [(lengths D P j).1]
  have hp : sqDist (shell D P j) x≤D.rho^2 := by rw [sqDist_swap]; exact (outside_rods D P i).2.1
  have hq : sqDist (shell D P j) y≤D.rho^2 := by rw [sqDist_swap]; exact (outside_rods D P j).1
  have chord := edgeLength_le_of_common_disk D.radius_nonneg hp hq
  have sc : comparisonRadius≤wall := by norm_num [comparisonRadius,comparisonQ,wall]
  have ang := angle_le_arcsin_endpoints (wall_pos.trans_le wx) (wall_pos.trans_le wy)
    (show edgeLength x y/2≤length x by linarith)
    (show edgeLength x y/2≤length y by linarith)
  have wt (t : ℝ) (ht : wall≤t) : (edgeLength x y/2)/t ≤ tau := by
    apply (div_le_iff₀ (wall_pos.trans_le ht)).mpr
    have z := mul_le_mul_of_nonneg_left ht tau_pos.le
    have hw : tau*wall=comparisonRadius := by unfold tau; field_simp [wall_pos.ne']
    linarith
  have hcheck : Exact.Interval.RationalTrig.checkSinTurn (2/25) (245301651/509396698) 1=true := by native_decide
  have ht := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hcheck).1
  have lt : tau≤Real.sin (4*Real.pi/25) := by
    convert ht using 1 <;> norm_num [tau,wall,comparisonRadius,comparisonQ]; ring_nf
  have asin : Real.arcsin tau≤4*Real.pi/25 := by
    have z := Real.arcsin_le_arcsin lt
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at z
  rw [gap,Geometry.Basic.SignedAngle.abs_turn]
  apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
  linarith [Real.arcsin_le_arcsin (wt _ wx),Real.arcsin_le_arcsin (wt _ wy)]

theorem project_rod (hu : D.rho≤comparisonRadius) {p q : Point} (h : sqDist p q≤D.rho^2) :
    sqDist (project p) (project q)≤tau^2 := by
  unfold project tau
  rw [sqDist_vsmul]
  calc
    _ ≤ (1/wall)^2*D.rho^2 := mul_le_mul_of_nonneg_left
      ((radialProjectionAt_nonexpansive wall_pos p q).trans h) (sq_nonneg _)
    _ ≤ (1/wall)^2*comparisonRadius^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ D.radius_nonneg hu 2) (sq_nonneg _)
    _ = _ := by ring

theorem projected_face (hu : D.rho≤comparisonRadius) (f : VoronoiFace D.center) {v : Fin D.m}
    (hv : v∈f.val) : sqDist (project f.witness) (project (D.center v))≤tau^2 :=
  project_rod D hu (cell_distance_le D.covering (f.witness_mem D.normalizedCover.no_three_collinear _ hv))

theorem project_witness (hu : D.rho≤comparisonRadius) (i : Fin P.size) (θ : ℝ)
    (hv : witness D P i = polarPoint (length (witness D P i)) θ) :
    project (witness D P i)=polarPoint 1 θ := by
  let u := polarPoint 1 θ
  have hh : witness D P i=vsmul (length (witness D P i)) u := by simpa [u,polarPoint,vsmul] using hv
  have hL : wall≤length (witness D P i) := by unfold wall; linarith [(lengths D P i).1]
  have hp : radialProjectionAt wall (witness D P i)=vsmul wall u := by
    conv_lhs => rw [hh]
    exact radialProjectionAt_ray wall_pos hL (by simp [u,sqNorm_polarPoint])
  unfold project
  rw [hp]
  dsimp [vsmul,u]
  apply Prod.ext <;> field_simp [wall_pos.ne']

/-- The common signed simplex applies directly to these eight original
IIO witnesses; a negative gap is retained in the equality. -/
theorem eight_simplex (hu : D.rho≤comparisonRadius) (hdeep : deepSites D.center⊆originalBlock root)
    (h8 : P.size=8) :
    ∃ x : Fin P.size → ℝ, (∀ i,0≤x i) ∧ ∑ i,x i=1 ∧
      ∀ i,gap D P i=4/25-(7/25)*x i := by
  let x := fun i => (4/25-gap D P i)/(7/25)
  refine ⟨x,?_,?_,?_⟩
  · intro i; exact div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (gap_abs D P hu i))) (by norm_num)
  · dsimp [x]
    rw [←Finset.sum_div,Finset.sum_sub_distrib,witness_sum D P hu hdeep]
    norm_num [h8]
  · intro i
    dsimp [x]
    ring

end
end DiskCovering.N24.Lower.B15.Radial
