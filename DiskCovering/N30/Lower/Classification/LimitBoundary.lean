module

public import DiskCovering.N30.Lower.Classification.LimitFaces
public import DiskCovering.N30.Lower.Classification.FaceRodCover

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.LimitDiagram
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Filter DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Topology Classical
noncomputable section
variable {m : ℕ} {R : ℝ}

def ownerCount (D : Diagram m R) : Fin (m+1) :=
  ⟨D.val.B,Nat.lt_succ_of_lt D.val.boundary_count_lt_budget⟩

theorem ownerCount_eq {D E : Diagram m R} (he : shape D = shape E) : ownerCount D = ownerCount E := by
  have bound (a b : Diagram m R) (hs : shape a = shape b) : a.val.B ≤ b.val.B := by
    by_contra! hh
    let j : Fin m := ⟨b.val.B,b.val.boundary_count_lt_budget⟩
    have h := congrArg (fun T : Shape m => (T.2 j).isSome) hs
    simp [shape,ownerPair,j,hh] at h
  exact Fin.ext (le_antisymm (bound D E he) (bound E D he.symm))

def idx (b : Fin (m+1)) (i : Fin b.val) : Fin m := ⟨i.val,by have := i.isLt; have := b.isLt; omega⟩

def wedge (b : Fin (m+1)) (p : Slot m → Point) (i : Fin b.val) : ℝ :=
  cross (pin p (idx b i)) (pin p (idx b (finRotate b.val i)))

def circulation (b : Fin (m+1)) (p : Slot m → Point) : ℝ := ∑ i, wedge b p i

theorem sample_wedge (D : Diagram m R) (i : Fin D.val.B) :
    4*Energy.Analytic.RadialStrictVoronoiCover.arc D.val (D.val.boundary.next i) ≤ wedge (ownerCount D) (points D) i := by
  let j := D.val.boundary.next i
  have h0 := Energy.Analytic.RadialStrictVoronoiCover.arc_pos D.val j
  have hhalf := D.val.halfArc_lt_pi_div_six j
  rw [Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D.val] at hhalf
  have ht : 0 ≤ 2*Real.pi*Energy.Analytic.RadialStrictVoronoiCover.arc D.val j := by positivity
  have hle := Real.mul_le_sin ht (by linarith only [hhalf,Real.pi_pos] : 2*Real.pi*Energy.Analytic.RadialStrictVoronoiCover.arc D.val j ≤ Real.pi/2)
  have hm : 2/Real.pi * (2*Real.pi*Energy.Analytic.RadialStrictVoronoiCover.arc D.val j) = 4*Energy.Analytic.RadialStrictVoronoiCover.arc D.val j := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hm] at hle
  have hw : wedge (ownerCount D) (points D) i =
      cross (D.val.boundary.switch i) (D.val.boundary.switch j) := by
    have hidx (k : Fin D.val.B) : pin (points D) (idx (ownerCount D) k) = D.val.boundary.switch k := by
      simp [pin,points,idx,ownerCount,k.isLt]
    change cross (pin (points D) (idx (ownerCount D) i))
      (pin (points D) (idx (ownerCount D) (finRotate D.val.B i))) = _
    rw [hidx i, hidx (finRotate D.val.B i),
      show j = finRotate D.val.B i from DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.val.boundary i]
  rw [hw,D.val.boundary.switch_eq_next_start i]
  change 4*Energy.Analytic.RadialStrictVoronoiCover.arc D.val j ≤ cross (boundaryPoint (D.val.boundary.turns j.castSucc))
    (boundaryPoint (D.val.boundary.turns j.succ))
  convert hle using 1
  unfold cross boundaryPoint Energy.Analytic.RadialStrictVoronoiCover.arc
  rw [mul_sub,Real.sin_sub]
  ring

theorem four_le_circulation (D : Diagram m R) : 4 ≤ circulation (ownerCount D) (points D) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => sample_wedge D i
  rw [←Finset.mul_sum] at hh
  have hc : (∑ i, Energy.Analytic.RadialStrictVoronoiCover.arc D.val (D.val.boundary.next i)) = 1 := by
    simp_rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.val.boundary]
    rw [Equiv.sum_comp,Energy.Analytic.RadialStrictVoronoiCover.arc_sum D.val]
  rw [hc, mul_one] at hh
  change 4 ≤ ∑ i, wedge (ownerCount D) (points D) i
  exact hh

/-- The labelled closed minimum retains cyclic order. Collapsed switches are
allowed; a total determinant of at least four prevents total collapse. -/
theorem limit_boundary_order {ρ : ℝ} (M : StrictModel ρ) :
    let b := ownerCount (M.trace 0)
    (∀ i, 0 ≤ wedge b M.positions i) ∧ 4 ≤ circulation b M.positions ∧
      ∃ i, 0 < wedge b M.positions i := by
  let b := ownerCount (M.trace 0)
  have same (k : ℕ) : ownerCount (M.trace k) = b := ownerCount_eq (M.frozen k)
  have allpos (k : ℕ) : ∀ i : Fin b.val, 0 ≤ wedge b (points (M.trace k)) i := by
    rw [←same k]
    intro i
    exact (mul_nonneg (by norm_num) ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos (M.trace k).val) _).le).trans (sample_wedge _ i)
  have pos (i : Fin b.val) : 0 ≤ wedge b M.positions i := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (((show Continuous (fun p : Slot M.count → Point => wedge b p i) by
      fun_prop [wedge,pin,cross]).tendsto _).comp M.trace_points) (fun k => allpos k i)
  have mass : 4 ≤ circulation b M.positions := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (((show Continuous (circulation b) by
      unfold circulation; fun_prop [wedge,pin,cross]).tendsto _).comp M.trace_points)
    (fun k => same k ▸ four_le_circulation (M.trace k))
  refine ⟨pos,mass,?_⟩
  by_contra! hz
  have hsum : circulation b M.positions = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hz i) (pos i)
  linarith

end
end DiskCovering.N30.Lower.Classification.LimitDiagram
