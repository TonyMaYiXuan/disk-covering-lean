module

public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

/-! The sharp lower bound for the norm of a disk centre covering the two
endpoints of a given short responsibility arc. This starts from the two
actual endpoint rods; no assumed angle of the centre enters. -/
namespace DiskCovering.N14.Lower.Geometry.BoundaryFootprint
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length length_sq sqDist_eq sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

theorem endpoint_sum (o : Point) (mid a : ℝ) :
    sqDist (boundaryPoint (mid-a/2)) o+sqDist (boundaryPoint (mid+a/2)) o =
      2*sqNorm o+2-4*Real.cos (Real.pi*a)*dot (boundaryPoint mid) o := by
  have hm : 2*Real.pi*(mid-a/2)=2*Real.pi*mid-Real.pi*a := by ring
  have hp : 2*Real.pi*(mid+a/2)=2*Real.pi*mid+Real.pi*a := by ring
  rw [sqDist_eq,sqDist_eq,boundaryPoint_sqNorm,boundaryPoint_sqNorm]
  simp only [dot,boundaryPoint,hm,hp,Real.cos_sub,Real.cos_add,Real.sin_sub,Real.sin_add]
  ring

theorem norm_lower (o : Point) (mid a U : ℝ)
    (ha0 : 0≤a) (ha1 : a≤1/2)
    (hl : sqDist (boundaryPoint (mid-a/2)) o≤U^2)
    (hr : sqDist (boundaryPoint (mid+a/2)) o≤U^2) :
    0≤U^2-(Real.sin (Real.pi*a))^2 ∧
      Real.cos (Real.pi*a)-Real.sqrt (U^2-(Real.sin (Real.pi*a))^2) ≤ length o := by
  have hc : 0≤Real.cos (Real.pi*a) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩
  have hd := dot_le_length_mul (boundaryPoint mid) o
  have hm : length (boundaryPoint mid)=1 := by simp [length,boundaryPoint_sqNorm]
  rw [hm,one_mul] at hd
  have hmul := mul_le_mul_of_nonneg_left hd hc
  have hs := endpoint_sum o mid a
  have hlen := length_sq o
  have htrig := Real.cos_sq_add_sin_sq (Real.pi*a)
  have hquad : (length o-Real.cos (Real.pi*a))^2 ≤ U^2-(Real.sin (Real.pi*a))^2 := by
    nlinarith only [hl,hr,hs,hlen,htrig,hmul]
  have hrad : 0≤U^2-(Real.sin (Real.pi*a))^2 := (sq_nonneg _).trans hquad
  have hsqrt := Real.sq_sqrt hrad
  have hsqrt0 := Real.sqrt_nonneg (U^2-(Real.sin (Real.pi*a))^2)
  refine ⟨hrad,?_⟩
  nlinarith only [hquad,hsqrt,hsqrt0]

theorem norm_lower_endpoints (o : Point) (lo hi U : ℝ)
    (ha0 : lo≤hi) (ha1 : hi-lo≤1/2)
    (hl : sqDist (boundaryPoint lo) o≤U^2)
    (hr : sqDist (boundaryPoint hi) o≤U^2) :
    Real.cos (Real.pi*(hi-lo))-
      Real.sqrt (U^2-(Real.sin (Real.pi*(hi-lo)))^2) ≤ length o := by
  apply (norm_lower o ((lo+hi)/2) (hi-lo) U (sub_nonneg.mpr ha0) ha1 ?_ ?_).2
  · simpa only [show (lo+hi)/2-(hi-lo)/2=lo by ring] using hl
  · simpa only [show (lo+hi)/2+(hi-lo)/2=hi by ring] using hr

end
end DiskCovering.N14.Lower.Geometry.BoundaryFootprint
