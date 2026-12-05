module

public import DiskCovering.N15.Root.Radius
public import DiskCovering.Geometry.Basic.Rotation

@[expose] public section

/-!
The radius and all displayed geometric data come from one and the same
148-coordinate source root.  The public frame is the rotation aligning
labelled center 1 with the positive x axis, exactly as specified by
`configuration/critical/definition.json`.  No coordinate is independently
selected from an interval or from a projection polynomial.
-/
namespace DiskCovering.N15

theorem labelled_direction_nonzero (z : Root.Vector) (hz : Root.RootSpec z) :
    0 < sqNorm (Root.center z 1) := by
  have hl := (hz.2 22).1
  have hm : (0 : ℝ) < Root.midpoint 22 - 1 / 10 ^ 80 := by
    norm_num [Root.midpoint, Root.centerNumerators, Root.centerDenominator, List.getD]
  have hx : 0 < z 22 := lt_of_lt_of_le hm hl
  norm_num [Root.center, Root.node, Root.extend, sqNorm]
  have h22 : z (⟨22, by decide⟩ : Fin 148) = z 22 := rfl
  have h23 : z (⟨23, by decide⟩ : Fin 148) = z 23 := rfl
  simpa only [h22, h23] using
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg (z 23))

noncomputable def publicRotation (z : Root.Vector) (hz : Root.RootSpec z) : Rotation :=
  Rotation.align (Root.center z 1) (labelled_direction_nonzero z hz)

noncomputable def centersAt (z : Root.Vector) (hz : Root.RootSpec z) : Fin 15 → Point :=
  fun i => (publicRotation z hz).apply (Root.center z i)

noncomputable def anchorsAt (z : Root.Vector) (hz : Root.RootSpec z) : Fin 11 → Point :=
  fun i => (publicRotation z hz).apply (Root.anchor z i)

noncomputable def witnessesAt (z : Root.Vector) (hz : Root.RootSpec z) : Fin 13 → Point :=
  fun i => (publicRotation z hz).apply (Root.witness z i)

theorem public_center_one (z : Root.Vector) (hz : Root.RootSpec z) :
    centersAt z hz 1 = (Real.sqrt (sqNorm (Root.center z 1)), 0) :=
  Rotation.align_axis _ _

theorem public_centers_distance (z : Root.Vector) (hz : Root.RootSpec z)
    (i j : Fin 15) :
    sqDist (centersAt z hz i) (centersAt z hz j) =
      sqDist (Root.center z i) (Root.center z j) :=
  (publicRotation z hz).sqDist_apply _ _

theorem public_anchors_unit (z : Root.Vector) (hz : Root.RootSpec z) (i : Fin 11) :
    sqDist (anchorsAt z hz i) (0, 0) = 1 := by
  have h := (publicRotation z hz).sqNorm_apply (Root.anchor z i)
  have ha := Root.anchors_unit z hz i
  have ha' : sqNorm (Root.anchor z i) = 1 := by
    simpa [sqNorm, sqDist] using ha
  simpa [anchorsAt, sqNorm, sqDist] using h.trans ha'

theorem covers_public_iff_source (z : Root.Vector) (hz : Root.RootSpec z) :
    covers 15 (centersAt z hz) (rootRadius z) ↔
      covers 15 (Root.center z) (rootRadius z) :=
  (publicRotation z hz).covers_apply _ _

noncomputable def sourceCenters : Fin 15 → Point := Root.center Root.rootPoint
noncomputable def sourceAnchors : Fin 11 → Point := Root.anchor Root.rootPoint
noncomputable def sourceWitnesses : Fin 13 → Point := Root.witness Root.rootPoint

/-- Every public point is transported by this one fixed root-dependent
rotation.  The labels and the radius remain those of the same source root. -/
noncomputable def centers : Fin 15 → Point := centersAt Root.rootPoint Root.rootPoint_spec
noncomputable def anchors : Fin 11 → Point := anchorsAt Root.rootPoint Root.rootPoint_spec
noncomputable def witnesses : Fin 13 → Point := witnessesAt Root.rootPoint Root.rootPoint_spec

end DiskCovering.N15
