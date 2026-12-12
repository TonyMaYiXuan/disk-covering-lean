module

public import DiskCovering.N23.Lower.Classification.OriginEarPorts
public import DiskCovering.N23.Lower.Geometry.EarChordDistance

@[expose] public section

/-! The endpoint-distance theorem is consumed by the same actual face,
the same paired support owners and the same chord phase as the existing
origin-ear budget.  A second interface accepts any proved stronger
radial lower bounds at those original endpoints, including a common
shallow-site bound obtained from an original cap cluster. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_vsub_swap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Geometry.EarJointEnvelope DiskCovering.N23.Lower.Geometry.EarChordDistance
open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

private theorem full_chord_phase (f : Face D S) :
    Real.sin (Real.pi*edgePhase D S f)=
      edgeLength (D.center (other f 0)) (D.center (other f 1))/(2*U) := by
  have hm := normalized_chord_mem D.normalizedCover U_pos D.rho_lt.le f
  unfold edgePhase
  rw [show Real.pi*(Real.arcsin (oppositeLength f/(2*U))/Real.pi)=
    Real.arcsin (oppositeLength f/(2*U)) by field_simp [Real.pi_ne_zero]]
  rw [Real.sin_arcsin (by linarith [hm.1]) hm.2]
  rfl

theorem edgeView_reorder (f : Face D S) (j k : Fin 2) (hjk : j≠k) :
    edgeView D S f=viewShare (D.center (other f j)) (D.center (other f k)) := by
  fin_cases j <;> fin_cases k
  · exact (hjk rfl).elim
  · rfl
  · exact congrArg (fun θ : ℝ => θ/(2*Real.pi))
      (DiskCovering.Geometry.Basic.VectorAngle.angle_symm (D.center (other f 0)) (D.center (other f 1)))
  · exact (hjk rfl).elim

theorem chord_phase_reorder (f : Face D S) (j k : Fin 2) (hjk : j≠k) :
    Real.sin (Real.pi*edgePhase D S f)=
      edgeLength (D.center (other f j)) (D.center (other f k))/(2*U) := by
  have h := full_chord_phase D S f
  fin_cases j <;> fin_cases k
  · exact (hjk rfl).elim
  · exact h
  · exact h.trans (congrArg (fun d : ℝ => d/(2*U))
      (length_vsub_swap (D.center (other f 0)) (D.center (other f 1))))
  · exact (hjk rfl).elim

/-- Any two proved positive radial lower bounds can be used.  They are
attached to the two original endpoint identities; no new pair of
points, chord, phase or common origin is supplied by the caller. -/
theorem patch_capacity_of_radial_bounds (f : Face D S) {a b : ℝ}
    (ha : 0<a) (hb : 0<b)
    (hp : U*a≤length (D.center (other f 0)))
    (hq : U*b≤length (D.center (other f 1))) :
    edgeView D S f≤radialChordAngle a b
      (2*Real.sin (Real.pi*edgePhase D S f))/(2*Real.pi) := by
  have hr : 0<U := U_pos
  have hd : edgeLength (D.center (other f 0)) (D.center (other f 1))=
      U*(2*Real.sin (Real.pi*edgePhase D S f)) := by
    rw [full_chord_phase D S f]
    field_simp [hr.ne']
  have h := angle_le_radialChordAngle (mul_pos hr ha) (mul_pos hr hb) hp hq hd.le
  rw [radialChordAngle_scale hr ha hb] at h
  exact div_le_div_of_nonneg_right h (by positivity : 0≤2*Real.pi)

/-- The stronger common-shallow radius can be attached to either one
of the two actual ports, without transporting it to a different point. -/
theorem patch_capacity_of_radial_bounds_reorder (f : Face D S)
    (j k : Fin 2) (hjk : j≠k) {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hp : U*a≤length (D.center (other f j)))
    (hq : U*b≤length (D.center (other f k))) :
    edgeView D S f≤radialChordAngle a b
      (2*Real.sin (Real.pi*edgePhase D S f))/(2*Real.pi) := by
  fin_cases j <;> fin_cases k
  · exact (hjk rfl).elim
  · exact patch_capacity_of_radial_bounds D S f ha hb hp hq
  · have h := patch_capacity_of_radial_bounds D S f hb ha hq hp
    rw [radialChordAngle_symm b a] at h
    exact h
  · exact (hjk rfl).elim

/-- The complete unequal-radii chord bound for the actual paired
arcs, before the original face phase is maximized or priced. -/
theorem full_patch_capacity (hz : ShellNeighbors D S) (f : Face D S) :
    edgeView D S f≤fullChord (pairedArc D S hz (f,0))
      (pairedArc D S hz (f,1)) (edgePhase D S f) := by
  exact viewShare_le_fullChord
    (pairedArc_mem D S hz (f,0)) (pairedArc_mem D S hz (f,1))
    (paired_radius D S hz (f,0)) (paired_radius D S hz (f,1))
    (full_chord_phase D S f)

/-- Both existing geometric bounds can be retained simultaneously. -/
theorem min_common_full_patch_capacity (hz : ShellNeighbors D S) (f : Face D S) :
    edgeView D S f≤min
      (commonChord (pairedArc D S hz (f,0)) (pairedArc D S hz (f,1)) (edgePhase D S f))
      (fullChord (pairedArc D S hz (f,0)) (pairedArc D S hz (f,1)) (edgePhase D S f)) := by
  exact viewShare_le_min_common_full
    (pairedArc_mem D S hz (f,0)) (pairedArc_mem D S hz (f,1))
    (paired_radius D S hz (f,0)) (paired_radius D S hz (f,1))
    (full_chord_phase D S f)

/-- Incoming/outgoing port order only permutes the two original
endpoint constraints.  It does not reflect their physical vectors. -/
theorem full_patch_capacity_reorder (hz : ShellNeighbors D S) (f : Face D S)
    (j k : Fin 2) (hjk : j≠k) :
    edgeView D S f≤fullChord (pairedArc D S hz (f,j))
      (pairedArc D S hz (f,k)) (edgePhase D S f) := by
  have h := full_patch_capacity D S hz f
  fin_cases j <;> fin_cases k
  · exact (hjk rfl).elim
  · exact h
  · rw [fullChord_symm]
    exact h
  · exact (hjk rfl).elim

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
