module

public import DiskCovering.N14.Upper.Mesh
public import DiskCovering.N14.Upper.LocalCoverage
meta import DiskCovering.N14.Upper.Mesh
meta import DiskCovering.N14.Upper.LocalCoverage

@[expose] public section
namespace DiskCovering.N14.Upper
open Root (chartVariable)
open Geometry.Basic (cross sector_triangle_or_cap vsmul vsub)
open Geometry.Circle (CircularCap)
open Geometry.Rod (orient)
open Root.PolynomialSemantics
open Root.Realization
open Geometry.Rod.MeshCertificate

private def tenPoints (A B C D E : ℝ) (i : Fin 10) : Point :=
  match i.val with
  | 0 => (A,B) | 1 => (C,D) | 2 => (0,E) | 3 => (-C,D) | 4 => (-A,B)
  | 5 => (-A,-B) | 6 => (-C,-D) | 7 => (0,-E) | 8 => (C,-D) | _ => (A,-B)

private def next (i : Fin 10) : Fin 10 := ⟨(i.val+1)%10, Nat.mod_lt _ (by norm_num)⟩

/-- A pointwise full-plane cone classification. The literal D2 arrangement,
rather than adjacent determinants alone, prevents extra turns. -/
private theorem ten_sectors (A B C D E : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B) (hE : 0 ≤ E)
    (p : Point) : ∃ i : Fin 10,
    0 ≤ cross (tenPoints A B C D E i) p ∧
    0 ≤ cross p (tenPoints A B C D E (next i)) := by
  by_cases hx : 0 ≤ p.1
  · by_cases hy : 0 ≤ p.2
    · by_cases h0 : cross (tenPoints A B C D E 0) p ≤ 0
      · refine ⟨9, ?_⟩
        norm_num [tenPoints, next, cross] at h0 ⊢
        constructor <;> nlinarith [mul_nonneg hA hy, mul_nonneg _hB hx]
      · by_cases h1 : cross (tenPoints A B C D E 1) p ≤ 0
        · refine ⟨0, ?_⟩
          norm_num [tenPoints, next, cross] at h0 h1 ⊢
          constructor <;> linarith
        · refine ⟨1, ?_⟩
          norm_num [tenPoints, next, cross] at h1 ⊢
          constructor <;> nlinarith [mul_nonneg hE hx]
    · have hy' : p.2 ≤ 0 := le_of_not_ge hy
      by_cases h8 : cross (tenPoints A B C D E 8) p ≤ 0
      · refine ⟨7, ?_⟩
        norm_num [tenPoints, next, cross] at h8 ⊢
        constructor <;> nlinarith [mul_nonneg hE hx]
      · by_cases h9 : cross (tenPoints A B C D E 9) p ≤ 0
        · refine ⟨8, ?_⟩
          norm_num [tenPoints, next, cross] at h8 h9 ⊢
          constructor <;> linarith
        · refine ⟨9, ?_⟩
          norm_num [tenPoints, next, cross] at h9 ⊢
          constructor <;> nlinarith [mul_nonneg _hB hx, mul_nonpos_of_nonneg_of_nonpos hA hy']
  · have hx' : p.1 ≤ 0 := le_of_not_ge hx
    by_cases hy : 0 ≤ p.2
    · by_cases h3 : cross (tenPoints A B C D E 3) p ≤ 0
      · refine ⟨2, ?_⟩
        norm_num [tenPoints, next, cross] at h3 ⊢
        constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hE hx']
      · by_cases h4 : cross (tenPoints A B C D E 4) p ≤ 0
        · refine ⟨3, ?_⟩
          norm_num [tenPoints, next, cross] at h3 h4 ⊢
          constructor <;> linarith
        · refine ⟨4, ?_⟩
          norm_num [tenPoints, next, cross] at h4 ⊢
          constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos _hB hx',mul_nonneg hA hy]
    · have hy' : p.2 ≤ 0 := le_of_not_ge hy
      by_cases h5 : cross (tenPoints A B C D E 5) p ≤ 0
      · refine ⟨4, ?_⟩
        norm_num [tenPoints, next, cross] at h5 ⊢
        constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hA hy',
          mul_nonpos_of_nonneg_of_nonpos _hB hx']
      · by_cases h6 : cross (tenPoints A B C D E 6) p ≤ 0
        · refine ⟨5, ?_⟩
          norm_num [tenPoints, next, cross] at h5 h6 ⊢
          constructor <;> linarith
        · refine ⟨6, ?_⟩
          norm_num [tenPoints, next, cross] at h6 ⊢
          constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hE hx']

private noncomputable def A : ℝ := radius * Real.sqrt chartVariable * Root.Program.c.eval chartVariable
private noncomputable def B : ℝ := radius
private noncomputable def C : ℝ := radius * Real.sqrt chartVariable * (Root.Program.u+Root.Program.a).eval chartVariable
private noncomputable def D : ℝ := radius * (Root.Program.v+1-Root.Program.b).eval chartVariable
private noncomputable def E : ℝ := radius * Root.Program.inverseRadius.eval chartVariable

private theorem anchor_model (i : Fin 10) : actualPoint i.val = tenPoints A B C D E i := by
  fin_cases i <;>
    apply Prod.ext <;>
    norm_num [tenPoints, A, B, C, D, E, actualPoint, framePoint, coefficientPoint,
      Root.Program.point, Root.Program.points, Expr.eval, vsmul] <;>
    ring_nf

 theorem origin_point : actualPoint 32 = (0,0) := by
  simp [actualPoint, framePoint, coefficientPoint, Root.Program.point, Root.Program.points,
    Expr.eval, vsmul]

private theorem model_signs_check : checkLower 0 [Root.Program.c, Root.Program.inverseRadius] = true := by
  native_decide

 theorem anchor_sectors (p : Point) : ∃ i : Fin 10,
    0 ≤ cross (actualPoint i.val) p ∧
    0 ≤ cross p (actualPoint ((i.val+1)%10)) := by
  have hc : 0 < Root.Program.c.eval chartVariable := by
    simpa only [Rat.cast_zero] using checkLower_sound 0 _ model_signs_check _ (by simp)
  have hR : 0 < Root.Program.inverseRadius.eval chartVariable := by
    simpa only [Rat.cast_zero] using checkLower_sound 0 _ model_signs_check _ (by simp)
  have hA : 0 ≤ A := (mul_pos (mul_pos Root.radius_pos Root.chartVariable_sqrt_pos) hc).le
  have hB : 0 ≤ B := Root.radius_pos.le
  have hE : 0 ≤ E := (mul_pos Root.radius_pos hR).le
  obtain ⟨i, hi⟩ := ten_sectors A B C D E hA hB hE p
  refine ⟨i, ?_⟩
  rw [← anchor_model i, ← anchor_model (next i)] at hi
  exact hi

def adjacentExpressions : List Expr := (List.range 10).map fun i => orientationExpr 32 i ((i+1)%10)

 theorem adjacent_positive_check : checkLower 0 adjacentExpressions = true := by native_decide

 theorem adjacent_cross_positive (i : Fin 10) :
    0 < cross (actualPoint i.val) (actualPoint ((i.val+1)%10)) := by
  have he : orientationExpr 32 i.val ((i.val+1)%10) ∈ adjacentExpressions :=
    List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
  have h : 0 < (orientationExpr 32 i.val ((i.val+1)%10)).eval chartVariable := by
    simpa only [Rat.cast_zero] using checkLower_sound 0 adjacentExpressions adjacent_positive_check _ he
  have ho := orientation_positive h
  simpa [origin_point, orient, cross, vsub] using ho

 theorem regions (p : Point) (hp : inUnitDisk p) :
    Contains actualPoint Input.initialFaces p ∨
    ∃ i : Fin 10, CircularCap (actualPoint i.val) (actualPoint ((i.val+1)%10)) p := by
  obtain ⟨i, hleft, hright⟩ := anchor_sectors p
  have hj : ((i.val+1)%10) < 10 := Nat.mod_lt _ (by norm_num)
  obtain h | h := sector_triangle_or_cap (anchor_sqNorm i) (anchor_sqNorm ⟨_,hj⟩)
    hp (adjacent_cross_positive i) hleft hright
  · left
    refine ⟨(Geometry.Rod.MeshCertificate.Face.mk 32 i.val ((i.val+1)%10)).normalize, ?_, ?_⟩
    · fin_cases i <;> decide +kernel
    · rw [Geometry.Rod.MeshCertificate.Face.contains_normalize]
      simpa only [Geometry.Rod.MeshCertificate.Face.Contains, origin_point] using h
  · exact Or.inr ⟨i,h⟩

end DiskCovering.N14.Upper
