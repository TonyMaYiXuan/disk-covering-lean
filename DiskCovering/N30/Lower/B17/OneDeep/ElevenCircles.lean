module

public import DiskCovering.N30.Lower.B17.OneDeep.ElevenRim
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.Eleven
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_vsub_triangle sqNorm sqNorm_scale unitDisk_iff vsmul)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

def radii : Fin 5→ℝ := ![53/20,11/4,29/10,31/10,67/20]
def weight : Fin 5→ℝ := ![28107583/100000000,60270643/100000000,4552731/12500000,
  6302709/12500000,13256011/100000000]
def beta (q t : ℝ) : ℝ := Real.pi*DiskCovering.Geometry.Circle.CircleDiskCapacity.capacity q t
def phi (t : ℝ) : ℝ := ∑ j,weight j*beta (radii j) t

theorem radius_spec (j : Fin 5) : 1+E<radii j ∧ radii j*upperRadius≤1 ∧ 0≤weight j := by
  fin_cases j <;> norm_num [radii,weight,E,upperRadius,upperRadiusQ]

variable {ρ : ℝ} (M : StrictModel ρ) {z : Fin M.diagram.m}

theorem off_pos (single : deepSites M.diagram.center={z}) {i : Fin M.diagram.m} (ne : i≠z) :
    0<length (scaledSite M.diagram i) := by
  let D:=M.diagram
  rw [scaled_length]
  apply div_pos _ u_pos
  have rad:=D.rho_lt.trans radius_lt_upperRadius
  have small : upperRadius<1/3 := by norm_num [upperRadius,upperRadiusQ]
  by_cases outer : i∈unitBoundaryCells D.center
  · linarith only [boundary_center_far D.covering outer,rad,small]
  · have shell : i∈shellSites D.center:=by
      by_contra h
      have dep : i∈deepSites M.diagram.center:=Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr outer,h⟩
      exact ne (by simpa only [single,Finset.mem_singleton] using dep)
    linarith only [shell_far D.covering shell,rad,small]

theorem circle_payment (single : deepSites M.diagram.center={z}) {q : ℝ}
    (far : 1+E<q) (wall : q*upperRadius≤1) :
    Real.pi≤∑ i∈Finset.univ.erase z,beta q (length (scaledSite M.diagram i)) := by
  let D:=M.diagram
  let O:=Finset.univ.erase z
  let C (i : O):=scaledSite D i.val
  have qpos : 0<q:=by
    have h:0<E:=by norm_num [E]
    linarith only [h,far]
  have glued (p : Point) (hp : sqNorm p=q^2) : ∃ i : O,sqDist p (C i)≤1^2 := by
    have target : inUnitDisk (vsmul upperRadius p) := by
      rw [unitDisk_iff,sqNorm_scale,hp,←mul_pow,mul_comm upperRadius q]
      simpa only [one_pow] using pow_le_pow_left₀ (mul_nonneg qpos.le u_pos.le) wall 2
    obtain ⟨i,h⟩:=D.covering.2 _ target
    have back : vsmul upperRadius (scaledSite D i)=D.center i := by
      ext <;> dsimp [scaledSite,vsmul] <;> field_simp [u_pos.ne']
    have bound : sqDist p (scaledSite D i)≤1^2 := by
      rw [←back,sqDist_scale] at h
      have cap:=pow_le_pow_left₀ D.radius_nonneg (D.rho_lt.trans radius_lt_upperRadius).le 2
      exact (mul_le_mul_iff_right₀ (sq_pos_of_pos u_pos)).mp (by simpa using h.trans cap)
    have ne : i≠z := by
      intro eq
      subst i
      have len : length p=q:=by simp [length,hp,Real.sqrt_sq_eq_abs,abs_of_pos qpos]
      have near:=length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤1) bound
      have tri:=length_vsub_triangle p (scaledSite D z) (0,0)
      rw [length_vsub_zero,length_vsub_zero,len] at tri
      linarith only [tri,z_bound M single,far,near]
    exact ⟨⟨i,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩,bound⟩
  have full:=DiskCovering.Geometry.Circle.CircleDiskCapacity.one_le_sum_widths C q 1 qpos (fun i=>off_pos M single (Finset.mem_erase.mp i.property).1) glued
  have paid:=mul_le_mul_of_nonneg_left full Real.pi_pos.le
  rw [mul_one,Finset.mul_sum] at paid
  calc Real.pi≤∑ i : O,beta q (length (scaledSite D i.val)):=paid
       _ = _ := (Finset.sum_subtype O (fun _=>Iff.rfl) (fun i => beta q (length (scaledSite D i)))).symm

theorem five_circles (single : deepSites M.diagram.center={z}) :
    (∑ j,weight j)*Real.pi≤∑ i∈Finset.univ.erase z,phi (length (scaledSite M.diagram i)) := by
  have pay (j : Fin 5) := mul_le_mul_of_nonneg_left
    (circle_payment M single (radius_spec j).1 (radius_spec j).2.1) (radius_spec j).2.2
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>pay j)
  simp only [Finset.mul_sum] at total
  rw [Finset.sum_mul]
  exact total.trans_eq Finset.sum_comm

end
end DiskCovering.N30.Lower.B17.OneDeep.Eleven
