module

public import DiskCovering.N14.Upper.GeometryInput
public import DiskCovering.Geometry.Basic.TriangleCoverage
public import DiskCovering.N14.Configuration
meta import DiskCovering.N14.Upper.GeometryInput
meta import DiskCovering.Geometry.Basic.TriangleCoverage
meta import DiskCovering.N14.Configuration

@[expose] public section
namespace DiskCovering.N14.Upper
open Root (chartVariable)
open Geometry.Basic (InTriangle common_witness_covers disk_contains_barycentric vsmul)
open Geometry.Circle (CircularCap)
open Root.PolynomialSemantics
open Root.Realization

 theorem witness_equalities_check :
    checkIdentities Root.Input.chartPolynomial witnessEqualities Input.witnessQuotients = true := by
  native_decide

 theorem witness_margins_check : checkLower 0 witnessMargins = true := by native_decide

 theorem witness_distance (i j : ℕ) :
    sqDist (witnessPoint i) (actualPoint (10+j)) =
      radius^2 * (witnessSquaredDistance i j).eval chartVariable := by
  calc
    _ = radius^2 * sqDist
        (Real.sqrt chartVariable*(witness i).1.eval chartVariable,
          (witness i).2.eval chartVariable)
        (framePoint (10+j)) := by
      dsimp [witnessPoint, actualPoint, vsmul, sqDist]
      ring
    _ = _ := by
      rw [show framePoint (10+j) =
        (Real.sqrt chartVariable*(Root.Program.point (10+j)).1.eval chartVariable,
          (Root.Program.point (10+j)).2.eval chartVariable) from rfl]
      rw [squaredDistance_frame]; rfl

 theorem witness_bound (i : Fin 16) (j : ℕ) (hj : j ∈ centerFace i.val) :
    sqDist (witnessPoint i.val) (actualPoint (10+j)) ≤ radius^2 := by
  have hd : (witnessSquaredDistance i.val j).eval chartVariable ≤ 1 := by
    by_cases hi : i.val = 4 ∨ i.val = 11
    · have hm : 1-witnessSquaredDistance i.val j ∈ witnessMargins := by
        apply List.mem_flatMap.mpr
        refine ⟨i.val, ?_, List.mem_map.mpr ⟨j,hj,rfl⟩⟩
        simpa using hi
      have hp := checkLower_sound 0 witnessMargins witness_margins_check _ hm
      replace hp : (0 : ℝ) < 1-(witnessSquaredDistance i.val j).eval chartVariable := by
        simpa [Expr.eval] using hp
      linarith
    · have he : witnessSquaredDistance i.val j-1 ∈ witnessEqualities := by
        apply List.mem_flatMap.mpr
        refine ⟨i.val, ?_, List.mem_map.mpr ⟨j,hj,rfl⟩⟩
        apply List.mem_filter.mpr
        exact ⟨List.mem_range.mpr i.isLt, by simpa only [decide_eq_true_eq] using not_or.mp hi⟩
      have hz := checkIdentities_sound Root.chartPolynomial_zero _ _ witness_equalities_check _ he
      replace hz : (witnessSquaredDistance i.val j).eval chartVariable-1=0 := by
        simpa [Expr.eval] using hz
      linarith
  rw [witness_distance]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (sq_nonneg radius)

 theorem centerPoint_eq (i : Fin 14) : actualPoint (10+i.val) = DiskCovering.N14.centers i :=
  actualPoint_node ⟨10+i.val, by omega⟩

 theorem center_triangle_covered (j : Fin 16) (a b c : Fin 14)
    (ha : a.val ∈ centerFace j.val) (hb : b.val ∈ centerFace j.val)
    (hc : c.val ∈ centerFace j.val) (p : Point)
    (hp : InTriangle (actualPoint (10+a.val)) (actualPoint (10+b.val))
      (actualPoint (10+c.val)) p) : ∃ i, sqDist p (DiskCovering.N14.centers i) ≤ radius^2 := by
  rw [centerPoint_eq a, centerPoint_eq b, centerPoint_eq c] at hp
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  have hbound : ∀ i : Fin 3, sqDist (witnessPoint j.val) (![DiskCovering.N14.centers a,DiskCovering.N14.centers b,DiskCovering.N14.centers c] i) ≤ radius^2 := by
    intro i
    fin_cases i
    · simpa [centerPoint_eq a] using witness_bound j a.val ha
    · simpa [centerPoint_eq b] using witness_bound j b.val hb
    · simpa [centerPoint_eq c] using witness_bound j c.val hc
  obtain ⟨i, _, hi⟩ := common_witness_covers Finset.univ w
    ![DiskCovering.N14.centers a,DiskCovering.N14.centers b,DiskCovering.N14.centers c] (witnessPoint j.val) p radius
    (fun i _ => hw i) (by simpa using hs) (by simpa using hx) (by simpa using hy)
    (fun i _ => hbound i)
  refine ⟨![a,b,c] i, ?_⟩
  fin_cases i <;> simpa using hi

 theorem owner_rod (i : Fin 10) :
    sqDist (actualPoint i.val) (actualPoint (10+i.val)) = radius^2 := by
  exact active_rods_sq (i.val, 10+i.val) (by fin_cases i <;> decide +kernel)

 theorem next_owner_rod (i : Fin 10) :
    sqDist (actualPoint i.val) (actualPoint (10+(i.val+1)%10)) = radius^2 := by
  exact active_rods_sq (i.val, 10+(i.val+1)%10) (by fin_cases i <;> decide +kernel)

 theorem previous_owner_rod (i : Fin 10) :
    sqDist (actualPoint ((i.val+9)%10)) (actualPoint (10+i.val)) = radius^2 := by
  exact active_rods_sq ((i.val+9)%10, 10+i.val) (by fin_cases i <;> decide +kernel)

 theorem owner_triangle_covered (i : Fin 10) (p : Point)
    (hp : InTriangle (actualPoint ((i.val+9)%10)) (actualPoint i.val)
      (actualPoint (10+i.val)) p) : ∃ j, sqDist p (DiskCovering.N14.centers j) ≤ radius^2 := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  have hbound : ∀ k : Fin 3,
      sqDist (![actualPoint ((i.val+9)%10),actualPoint i.val,actualPoint (10+i.val)] k)
        (actualPoint (10+i.val)) ≤ radius^2 := by
    intro k
    fin_cases k
    · exact (previous_owner_rod i).le
    · exact (owner_rod i).le
    · simpa [sqDist] using sq_nonneg radius
  refine ⟨⟨i.val, by omega⟩, ?_⟩
  rw [← centerPoint_eq (⟨i.val, by omega⟩ : Fin 14)]
  exact disk_contains_barycentric w
    ![actualPoint ((i.val+9)%10),actualPoint i.val,actualPoint (10+i.val)]
    p (actualPoint (10+i.val)) radius hw hs hx hy hbound

 theorem switching_triangle_covered (i : Fin 10) (p : Point)
    (hp : InTriangle (actualPoint (10+i.val)) (actualPoint (10+(i.val+1)%10))
      (actualPoint i.val) p) : ∃ j, sqDist p (DiskCovering.N14.centers j) ≤ radius^2 := by
  obtain h | h := Geometry.Basic.switching_triangle_covered
    (owner_rod i).le (next_owner_rod i).le hp
  · exact ⟨⟨i.val, by omega⟩, by simpa only [centerPoint_eq (⟨i.val, by omega⟩ : Fin 14)] using h⟩
  · exact ⟨⟨(i.val+1)%10, by omega⟩, by simpa only [centerPoint_eq (⟨(i.val+1)%10, by omega⟩ : Fin 14)] using h⟩

 theorem cap_covered (i : Fin 10) (p : Point)
    (hp : CircularCap (actualPoint i.val) (actualPoint ((i.val+1)%10)) p) :
    ∃ j, sqDist p (DiskCovering.N14.centers j) ≤ radius^2 := by
  let j : Fin 10 := ⟨(i.val+1)%10, Nat.mod_lt _ (by norm_num)⟩
  have hr : radius^2 < 1 := by
    have hp := Root.radius_pos
    have hu := Root.radius_lt_one_third
    nlinarith
  have h := Geometry.Circle.CircularCap.distance_le (anchor_sqNorm i) (anchor_sqNorm j) hr
    (next_owner_rod i).le (owner_rod j).le hp
  refine ⟨⟨j.val, by omega⟩, ?_⟩
  rw [← centerPoint_eq (⟨j.val, by omega⟩ : Fin 14)]
  exact h

end DiskCovering.N14.Upper
