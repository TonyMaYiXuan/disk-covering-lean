module

public import DiskCovering.Geometry.CentralPatch.AffineCarrier
public import DiskCovering.N28.Lower.B17.ActualRoutes
public import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenCarrier
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (PreparedCover length_sq sqNorm unitDisk_iff)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Classification.ActualCentral
open B16.LowDegree.DeepPayment (patch)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem saturated (h17 : C.count=17) (h10 : A.rim.size=10) :
    originalBlock A.root=interiorSites d ∧ deepSites d={A.root.val} := by
  obtain ⟨full,types⟩|⟨_,_,_,types⟩:=DiskCovering.N28.Lower.B17.ActualRoutes.block_types A h17
  · have sz : (deepSites d).card=1 := by rcases types with h|h|h <;> omega
    have root : A.root.val∈deepSites d:=Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
    exact ⟨full,Finset.eq_singleton_iff_unique_mem.mpr ⟨root,fun _ hv=>Finset.card_le_one_iff.mp sz.le hv root⟩⟩
  · rcases types with h|h <;> omega

def prepared (hp : PrivateWitnesses d σ) : PreparedCover 28 σ where
  m := 28
  positive := by decide
  within_budget := le_rfl
  center := d
  cover := A.diagram.normalized.covering
  private_points := hp
  normalized i := (unitDisk_iff _).mpr (by
    have h:=A.diagram.normalized.radial_wall i
    linarith [sq_nonneg σ])
  general_position := ⟨A.diagram.normalized.distinct,A.diagram.normalized.no_three_collinear,
    A.diagram.normalized.no_four_cocircular,A.diagram.normalized.no_boundary_circumcenter⟩

/-- Actual DSS face, its two distinct shell sites, and its exact origin coordinates. -/
structure Cell where
  face : VoronoiFace d
  inPatch : face∈patch A
  x : Fin 28
  y : Fin 28
  xShell : x∈shellSites d
  yShell : y∈shellSites d
  distinct : x≠y
  vertices : face.val={A.root.val,x,y}
  u : ℝ
  v : ℝ
  u_nonneg : 0≤u
  v_nonneg : 0≤v
  mass : u+v≤1/2
  fst : (1-u-v)*(d A.root.val).1+u*(d x).1+v*(d y).1=0
  snd : (1-u-v)*(d A.root.val).2+u*(d x).2+v*(d y).2=0

private theorem far (hn : NormalizedCover d upperRadius) {i : Fin 28} (h : i∈shellSites d) :
    2*upperRadius^2≤sqDist (0,0) (d i) :=by
  have lo:=shell_far hn.covering h
  have sq:=pow_le_pow_left₀ (show 0≤1-3*upperRadius by norm_num [upperRadius,upperRadiusQ]) lo 2
  rw [length_sq] at sq
  have sep : 2*upperRadius^2≤(1-3*upperRadius)^2:=by norm_num [upperRadius,upperRadiusQ]
  simpa [sqDist,sqNorm] using sep.trans sq

/-- The carrier is closed. A boundary origin or an origin equal to the deep
site is included by the same finite convex-hull argument. -/
theorem actual (h17 : C.count=17) (h10 : A.rim.size=10) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) : Nonempty (Cell A) :=by
  let P:=prepared A hp
  obtain ⟨Q,D⟩:=TenCarrier.saturated A h17 h10
  obtain ⟨f,⟨H⟩,inner⟩:=Geometry.CentralPatch.AffineCarrier.origin_inner_face P
    (hu.trans (by norm_num [upperRadius,upperRadiusQ]))
  have zi (j : Fin 3) : f.labels j∈interiorSites d:=
    mem_interiorSites.mpr (inner _ (f.labels_mem j))
  have shell (j : Fin 3) (off : f.labels j≠A.root.val) : f.labels j∈shellSites d:=by
    by_contra missed
    have hm: f.labels j∈deepSites d := Finset.mem_sdiff.mpr ⟨zi j,missed⟩
    rw [D] at hm
    exact off (Finset.mem_singleton.mp hm)
  have ene : (∑ j,H.weight j * sqDist (0,0) (d (f.labels j))) ≤ upperRadius^2:=by
    change H.energy≤upperRadius^2
    rw [H.own_witness_energy]
    have small:=Geometry.Basic.ActualFaceSupport.faceSquareRadius_le P f
    have positive:=A.diagram.normalized.covering.1
    have rsmall:=pow_le_pow_left₀ positive hu.le 2
    have hdist : 0 ≤ sqDist (0,0) (P.faceWitness f) := by
      unfold sqDist
      positivity
    linarith only [small,rsmall,hdist]
  have U:0<upperRadius^2:=sq_pos_of_pos (by norm_num [upperRadius,upperRadiusQ])
  have atRoot : ∃ j : Fin 3,f.labels j=A.root.val :=by
    by_contra! none
    have lower := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin 3) _=>
      mul_le_mul_of_nonneg_left (far hn (shell j (none j))) (H.nonnegative j))
    rw [←Finset.sum_mul,H.sum_one,one_mul] at lower
    linarith
  obtain ⟨j,rj⟩:=atRoot
  let a:=j+1
  let b:=j+2
  have sep:(j≠a ∧ j≠b ∧ a≠b):=by fin_cases j <;> decide
  have xa:=shell a (fun e=>sep.1 (f.labels.injective (rj.trans e.symm)))
  have yb:=shell b (fun e=>sep.2.1 (f.labels.injective (rj.trans e.symm)))
  have cycle (g : Fin 3 → ℝ) : (∑ t,g t)=g j+g a+g b :=by
    fin_cases j <;> simp [a,b,Fin.sum_univ_succ] <;> ring
  have m:=H.sum_one
  have x:=H.x_coordinate
  have y:=H.y_coordinate
  rw [cycle] at m x y ene
  change H.weight j*(d (f.labels j)).1+H.weight a*(d (f.labels a)).1+H.weight b*(d (f.labels b)).1=0 at x
  change H.weight j*(d (f.labels j)).2+H.weight a*(d (f.labels a)).2+H.weight b*(d (f.labels b)).2=0 at y
  rw [rj] at x y
  have wj : H.weight j=1-H.weight a-H.weight b:=by linarith
  rw [wj] at x y
  refine ⟨⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i hi=>Q.symm ▸ mem_interiorSites.mpr (inner i hi)⟩,
    f.labels a,f.labels b,xa,yb,f.labels.injective.ne sep.2.2,?_,H.weight a,H.weight b,
    H.nonnegative a,H.nonnegative b,?_,x,y⟩⟩
  · rw [←rj]
    exact Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three A.diagram.normalized f
      (f.labels.injective.ne sep.1) (f.labels.injective.ne sep.2.1) (f.labels.injective.ne sep.2.2)
      (f.labels_mem j) (f.labels_mem a) (f.labels_mem b)
  · have la:=mul_le_mul_of_nonneg_left (far hn xa) (H.nonnegative a)
    have lb:=mul_le_mul_of_nonneg_left (far hn yb) (H.nonnegative b)
    have hdist : 0 ≤ sqDist (0,0) (d (f.labels j)) := by
      unfold sqDist
      positivity
    have nonneg := mul_nonneg (H.nonnegative j) hdist
    have le : (H.weight a+H.weight b)*(2*upperRadius^2) ≤ (1/2)*(2*upperRadius^2) := by
      nlinarith only [ene,la,lb,nonneg]
    exact le_of_mul_le_mul_right le (by linarith)

end
end DiskCovering.N28.Lower.B17.K10.TenCarrier
