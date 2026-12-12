module

public import DiskCovering.N30.Lower.B15.PositiveCells.EndLegs

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (dot sqNorm vsmul)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.LimitDiagram Classification.MinimumStress
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Filter
open scoped BigOperators Classical Topology
noncomputable section

variable {m : ℕ} {R : ℝ}

/-- Assigned half-arc from a switch to its successor. The continuous formula
makes sense on every trace, including before switch separation is proved. -/
def halfGap (b : Fin (m+1)) (p : Slot m → Point) (i : Fin b.val) : ℝ :=
  Real.arccos (dot (pin p (idx b i)) (pin p (idx b (finRotate b.val i))))/2

private theorem gap_sample (D : Diagram m R) (i : Fin D.val.B) :
    halfGap (ownerCount D) (points D) i = D.val.halfArc (D.val.boundary.next i) := by
  let j:=D.val.boundary.next i
  have pin_at (k : Fin D.val.B) : pin (points D) (idx (ownerCount D) k) = D.val.boundary.switch k := by
    simp [pin,points,idx,ownerCount,k.isLt]
  have he : dot (D.val.boundary.switch i) (D.val.boundary.switch j)=Real.cos (2*D.val.halfArc j) := by
    rw [D.val.boundary.switch_eq_next_start i]
    change dot (boundaryPoint (D.val.boundary.turns j.castSucc)) (boundaryPoint (D.val.boundary.turns j.succ))=_
    rw [boundaryPoint_dot,Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D.val, ←Real.cos_neg]
    congr 1
    unfold Energy.Analytic.RadialStrictVoronoiCover.arc
    ring
  have hw : halfGap (ownerCount D) (points D) i =
      Real.arccos (dot (D.val.boundary.switch i) (D.val.boundary.switch j))/2 := by
    change Real.arccos (dot (pin (points D) (idx (ownerCount D) i))
      (pin (points D) (idx (ownerCount D) (finRotate D.val.B i))))/2 = _
    rw [pin_at i,pin_at (finRotate D.val.B i),←DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.val.boundary i]
  rw [hw,he,Real.arccos_cos (by linarith [D.val.halfArc_pos j] : 0≤2*D.val.halfArc j)
    (by linarith [D.val.halfArc_lt_pi_div_six j,Real.pi_pos] : 2*D.val.halfArc j≤Real.pi)]
  ring

variable {ρ : ℝ} (M : StrictModel ρ)

def assignedArc (i : Fin (original M).val.B) : ℝ :=
  halfGap (ownerCount (original M)) M.positions i

/-- Each individual and the sum pass to the same global minimizer. These
are the actual responsibilities, including those of unloaded owners. -/
theorem assigned_budget :
    (∑ i,assignedArc M i)=Real.pi ∧ ∀ i, 0≤assignedArc M i ∧
      assignedArc M i≤Real.arcsin (optimalRadius M.count) := by
  let b:=ownerCount (original M)
  have same (k : ℕ) : ownerCount (M.trace k)=b := ownerCount_eq (M.frozen k)
  have sample_sum (k : ℕ) : (∑ i : Fin b.val,halfGap b (points (M.trace k)) i)=Real.pi := by
    rw [←same k]
    have hsum : (∑ i : Fin (M.trace k).val.B,halfGap (ownerCount (M.trace k)) (points (M.trace k)) i)=Real.pi := by
      simp_rw [gap_sample,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (M.trace k).val.boundary]
      rw [Equiv.sum_comp,(M.trace k).val.halfArc_sum]
    exact hsum
  have sample_cap (k : ℕ) : ∀ i : Fin b.val, halfGap b (points (M.trace k)) i≤Real.arcsin (M.trace k).val.rho := by
    rw [←same k]
    have hcap (i : Fin (M.trace k).val.B) : halfGap (ownerCount (M.trace k)) (points (M.trace k)) i≤Real.arcsin (M.trace k).val.rho := by
      rw [gap_sample]
      let D:=(M.trace k).val
      let j:=D.boundary.next i
      apply (Real.le_arcsin_iff_sin_le' ⟨by linarith [D.halfArc_pos j,Real.pi_pos],
        by linarith [D.halfArc_lt_pi_div_six j,Real.pi_pos]⟩).mpr
      exact D.halfArc_sine_le _
    exact hcap
  have c (i : Fin b.val) : Continuous (fun p : Slot M.count → Point => halfGap b p i) := by
    fun_prop [halfGap,pin,dot]
  have cs : Continuous (fun p : Slot M.count → Point => ∑ i : Fin b.val, halfGap b p i) := by
    fun_prop [halfGap,pin,dot]
  have lim:=((cs.tendsto _).comp M.trace_points)
  refine ⟨tendsto_nhds_unique lim (tendsto_const_nhds.congr (fun k => (sample_sum k).symm)),?_⟩
  intro i
  exact ⟨div_nonneg (Real.arccos_nonneg _) (by norm_num),
    le_of_tendsto_of_tendsto' (((c i).tendsto _).comp M.trace_points)
      ((Real.continuous_arcsin.tendsto _).comp M.trace_minimum) (fun k => sample_cap k i)⟩

theorem assigned_cosine (i : Fin (original M).val.B) :
    let s:=scaled M
    dot (s.q i) (s.q ((original M).val.boundary.next i))=
      s.Q^2*Real.cos (2*assignedArc M i) := by
  let b:=ownerCount (original M)
  let p:=pin M.positions (idx b i)
  let q:=pin M.positions (idx b (finRotate b.val i))
  have unit (j : Fin (original M).val.B) : sqNorm (pin M.positions (idx b j))=1 :=
    (limit_switch M _ _ _ (original_switch M j)).1
  have hp : sqNorm p=1:=unit i
  have hq : sqNorm q=1:=unit _
  have low : -1≤dot p q := by
    dsimp [sqNorm,dot] at hp hq ⊢
    nlinarith only [hp,hq,sq_nonneg (p.1+q.1),sq_nonneg (p.2+q.2)]
  have hi : dot p q≤1 := by
    dsimp [sqNorm,dot] at hp hq ⊢
    nlinarith only [hp,hq,sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]
  rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (original M).val.boundary]
  change dot (vsmul (Q M) p) (vsmul (Q M) q)= (Q M)^2*Real.cos (2*(Real.arccos (dot p q)/2))
  rw [show 2*(Real.arccos (dot p q)/2)=Real.arccos (dot p q) by ring,Real.cos_arccos low hi]
  dsimp [dot,vsmul]; ring

end
end DiskCovering.N30.Lower.B15.PositiveCells
