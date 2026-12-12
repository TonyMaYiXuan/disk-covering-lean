module

public import DiskCovering.N23.Lower.Classification.EarRimPorts
public import DiskCovering.N23.Lower.Classification.OriginEarChordDistance
public import DiskCovering.N23.Lower.Geometry.EarTriangleJointEnvelope
public import DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget
public import DiskCovering.Geometry.Basic.TriangleChordAngles

@[expose] public section

/-! The original nonroot partner of a patch face is one physical ear
triangle. Its two rim edges use their original support owners and its
third edge is the original patch chord. Thus the two rim E bounds and
the patch common-chord bound share three phases whose sum is at most
one. The ear site is not substituted for a patch endpoint. This file
provides an actual geometric consumer of the joint price identity; it
does not assert that any chosen numerical price excludes a parent case.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length_vsub_swap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Geometry.EarJointEnvelope DiskCovering.N23.Lower.Geometry.EarTriangleJointEnvelope
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- The phase of an actual side of the original partner triangle. -/
def earRimPhase (f : PatchFace D S) (j : Fin 2) : ℝ :=
  phaseOf (D.center (other f.val j)) (D.center (earVertex D S f))

theorem earRimPhase_mem (f : PatchFace D S) (j : Fin 2) :
    earRimPhase D S f j∈Set.Icc (0 : ℝ) (1/2) := by
  exact DiskCovering.Geometry.Basic.TriangleChordAngles.phase_mem U_pos _ _

private theorem ear_other_ne (f : PatchFace D S) (j : Fin 2) :
    other f.val j≠earVertex D S f := by
  fin_cases j
  · exact (earVertex_spec D S f).2.1
  · exact (earVertex_spec D S f).2.2

theorem phaseOf_swap (p q : Point) : phaseOf p q=phaseOf q p := by
  unfold phaseOf edgeLength
  rw [length_vsub_swap]

theorem viewShare_swap (p q : Point) : viewShare p q=viewShare q p := by
  unfold viewShare
  rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm]

/-- Both original port edges are genuine rim edges incident to this
same ear. No independently chosen supporting face is used here. -/
theorem full_charge_ear_rim_capacity (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card)
    (hshell : ShellNeighbors D S) (f : PatchFace D S) (j : Fin 2) :
    viewShare (D.center (other f.val j)) (D.center (earVertex D S f))≤
      E U (portArc D S hshell (f.val,j)) (earRimPhase D S f j) := by
  obtain ⟨j₀,j₁,hne,h₀,h₁⟩ := full_charge_ear_ports D S hz hfull hshell f
  have hj : j=j₀ ∨ j=j₁ := by omega
  let i := earIndex D S hz f
  let prev := (finRotate D.centralBoundary.size).symm i
  have hnext : finRotate D.centralBoundary.size prev=i :=
    (finRotate D.centralBoundary.size).apply_symm_apply i
  have hi : D.centralBoundary.vertex i=earVertex D S f := earIndex_eq D S hz f
  change portEdge D S hshell f.val j₀=prev at h₀
  change portEdge D S hshell f.val j₁=i at h₁
  rcases hj with hj | hj
  · subst j
    have hend := port_incident D S hshell f.val j₀
    rw [h₀,hnext] at hend
    have he : other f.val j₀=D.centralBoundary.vertex prev :=
      hend.resolve_right (fun h => ear_other_ne D S f j₀ (h.trans hi))
    have h := rim_E D S prev
    rw [hnext,hi,←he] at h
    simpa only [earRimPhase,portArc,h₀] using h
  · subst j
    have hend := port_incident D S hshell f.val j₁
    rw [h₁] at hend
    have he : other f.val j₁=
        D.centralBoundary.vertex (finRotate D.centralBoundary.size i) :=
      hend.resolve_left (fun h => ear_other_ne D S f j₁ (h.trans hi))
    have h := rim_E D S i
    rw [hi,←he,viewShare_swap (D.center (earVertex D S f)),
      phaseOf_swap (D.center (earVertex D S f))] at h
    simpa only [earRimPhase,portArc,h₁] using h

/-- This phase budget is supplied by the equal-distance witness of the
same original ear triangle. It remains valid for obtuse triangles. -/
theorem ear_triangle_phase_budget (f : PatchFace D S) :
    earRimPhase D S f 0+earRimPhase D S f 1+edgePhase D S f.val≤1 := by
  let g := (partner D S f).val
  have hA : other f.val 0∈g.val := partner_left D S f
  have hB : other f.val 1∈g.val := partner_right D S f
  have hT : earVertex D S f∈g.val := (earVertex_spec D S f).1
  have hr : D.rho^2≤U^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr D.rho_lt.le)
      (show 0≤U+D.rho by linarith [U_pos,D.radius_nonneg])
    nlinarith only [hm]
  have h := Energy.SupportCapacity.CircumcircleChordBudget.three_chords U_pos
    (D.witness_equal_distance g hA hT) (D.witness_equal_distance g hA hB)
    ((D.witness_rods g hA).trans hr)
  rw [length_vsub_swap (D.center (earVertex D S f)) (D.center (other f.val 1)),
    length_vsub_swap (D.center (other f.val 1)) (D.center (other f.val 0))] at h
  have hd := div_le_div_of_nonneg_right h Real.pi_pos.le
  rw [div_self Real.pi_ne_zero] at hd
  simpa only [earRimPhase,phaseOf,edgeLength,edgePhase,oppositeLength,add_div] using hd

theorem ear_triangle_phase_budget_reorder (f : PatchFace D S)
    (j k : Fin 2) (hjk : j≠k) :
    earRimPhase D S f j+earRimPhase D S f k+edgePhase D S f.val≤1 := by
  have h := ear_triangle_phase_budget D S f
  fin_cases j <;> fin_cases k
  · exact (hjk rfl).elim
  · exact h
  · change earRimPhase D S f 1+earRimPhase D S f 0+edgePhase D S f.val≤1
    simpa only [add_comm (earRimPhase D S f 0) (earRimPhase D S f 1)] using h
  · exact (hjk rfl).elim

theorem viewShare_triangle (p q t : Point) :
    viewShare p q≤viewShare p t+viewShare t q := by
  have h : DiskCovering.Geometry.Basic.VectorAngle.angle p q≤DiskCovering.Geometry.Basic.VectorAngle.angle p t+DiskCovering.Geometry.Basic.VectorAngle.angle t q := by
    simp only [Energy.SupportCapacity.CircumcircleChordBudget.angle_eq_inner]
    exact InnerProductGeometry.angle_le_angle_add_angle _ _ _
  have hd := div_le_div_of_nonneg_right h (by positivity : 0≤2*Real.pi)
  simpa only [viewShare,add_div] using hd

/-- The P view is bounded by the two original E rim capacities through
the actual ear site. The two raw owner arcs are retained. -/
theorem full_charge_ear_two_E (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card)
    (hshell : ShellNeighbors D S) (f : PatchFace D S)
    (j k : Fin 2) (hjk : j≠k) :
    edgeView D S f.val≤
      E U (portArc D S hshell (f.val,j)) (earRimPhase D S f j)+
      E U (portArc D S hshell (f.val,k)) (earRimPhase D S f k) := by
  have h := viewShare_triangle (D.center (other f.val j))
    (D.center (other f.val k)) (D.center (earVertex D S f))
  rw [viewShare_swap (D.center (earVertex D S f))] at h
  rw [edgeView_reorder D S f.val j k hjk]
  exact h.trans (add_le_add (full_charge_ear_rim_capacity D S hz hfull hshell f j)
    (full_charge_ear_rim_capacity D S hz hfull hshell f k))

private theorem original_common_patch_reorder (hshell : ShellNeighbors D S)
    (f : PatchFace D S) (j k : Fin 2) (hjk : j≠k) :
    edgeView D S f.val≤commonChord (pairedArc D S hshell (f.val,j))
      (pairedArc D S hshell (f.val,k)) (edgePhase D S f.val) := by
  rw [edgeView_reorder D S f.val j k hjk]
  exact DiskCovering.N23.Lower.Geometry.EarJointGeometry.viewShare_le_commonChord
    (pairedArc_mem D S hshell (f.val,j)) (pairedArc_mem D S hshell (f.val,k))
    (paired_radius D S hshell (f.val,j)) (paired_radius D S hshell (f.val,k))
    (chord_phase_reorder D S f.val j k hjk)

/-- A fully actual outlet for ear-triangle pricing. Raw E support arcs
and paired P radial arcs are distinct inputs, all bound to the original
ports. The only price hypotheses are explicit numerical inequalities and
the stated algebraic balance; no new geometric goal is assumed. -/
theorem full_charge_ear_joint_priced (hz : D.centralDeep.card=1)
    (hfull : Fintype.card (Charge D S)=D.centralShell.card)
    (hshell : ShellNeighbors D S) (f : PatchFace D S)
    (j k : Fin 2) (hjk : j≠k)
    {weight rimPrice patchPrice starPrice : ℝ}
    (hweight : weight∈Set.Icc (0 : ℝ) 1)
    (hrim : rimPrice∈Set.Icc (0 : ℝ) (3/10))
    (hpatch : patchPrice∈Set.Icc (0 : ℝ) (3/10))
    (hbalance : (1-weight)*patchPrice=starPrice+weight*rimPrice) :
    edgeView D S f.val≤
      DiskCovering.N23.Lower.Geometry.EarTriangleJointEnvelope.capacity weight rimPrice patchPrice
        (portArc D S hshell (f.val,j)) (portArc D S hshell (f.val,k))
        (pairedArc D S hshell (f.val,j)) (pairedArc D S hshell (f.val,k))+
      starPrice*edgePhase D S f.val := by
  exact DiskCovering.N23.Lower.Geometry.EarTriangleJointEnvelope.joint_price_bound hweight hrim hpatch hbalance
    (portArc_mem D S hshell (f.val,j)) (portArc_mem D S hshell (f.val,k))
    (pairedArc_mem D S hshell (f.val,j)) (pairedArc_mem D S hshell (f.val,k))
    (earRimPhase_mem D S f j) (earRimPhase_mem D S f k) (edgePhase_mem D S f.val)
    (ear_triangle_phase_budget_reorder D S f j k hjk)
    (full_charge_ear_two_E D S hz hfull hshell f j k hjk)
    (original_common_patch_reorder D S hshell f j k hjk)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
