module

public import DiskCovering.N19.Lower.Residual.HalfRowSemantics
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

@[expose] public section

/-!
From the actual normalized half configuration to every original model row.
The inputs here are the true rods, the fixed-chord lune, the sector of the
actual third vertex, and the original support-capacity bounds.  All interval
and redundant trace conclusions are derived, not assumed as row validity.
-/

namespace DiskCovering.N19.Lower.Residual.Hexagon.HalfRealization
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.Hexagon.SourceModel DiskCovering.N19.Lower.Residual.Hexagon.GramDual DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics
open scoped BigOperators
noncomputable section

def vectors (r s phi : ℝ) (v p q t : Point) : Fin 9 → Point :=
  DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors (u r) (w s phi) (z r s phi) v p q t

/-- All geometric hypotheses have their literal meaning on the same seven
planar points.  The actual-role adapter proves these from the original
faces and owner witnesses; there is no feasibility or PSD premise. -/
structure Physical (input : Input) (lines : Array CapacityLine)
    (r s phi : ℝ) (v p q t : Point) (cap : Fin 3 → ℝ) : Prop where
  rBox : DiskCovering.Exact.Interval.Contains (DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate.rBox input) r
  sBox : DiskCovering.Exact.Interval.Contains (DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate.sBox input) s
  phiBox : (input.boxLower 2 : ℝ) ≤ phi ∧ phi ≤ (input.boxUpper 2 : ℝ)
  chord : sqDist (w s phi) (u r) ≤ 4
  cover : sqDist v (z r s phi) ≤ 1
  outside : 1 ≤ sqDist v (DiskCovering.Geometry.Circle.FixedChordLune.upper (u r) (w s phi))
  lower : (3 / 5 : ℝ) ≤ length v
  sector : ∃ theta : ℝ, (sectorLower input : ℝ) ≤ theta ∧
    theta ≤ (sectorUpper input : ℝ) ∧ v = vsmul (length v) (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint theta)
  up : sqDist (u r) p ≤ 1
  pq : sqDist p q ≤ 4
  qv : sqDist q v ≤ 1
  vt : sqDist v t ≤ 1
  wt : sqDist (w s phi) t ≤ 1
  equalDistance : sqDist v t = sqDist (w s phi) t
  supportLower : ∀ j, (64 / 25 : ℝ) ≤ sqNorm (vectors r s phi v p q t (support j))
  capacity : ∀ j line, line ∈ lines → cap j ≤
    (line.slope : ℝ) * sqNorm (vectors r s phi v p q t (support j)) + (line.intercept : ℝ)

/-- The same actual half geometry before selecting a finite source box.
The sector is stated in intrinsic turns, so a closed partition leaf can
be selected afterwards without changing any point, witness, or capacity. -/
structure Geometry (lines : Array CapacityLine)
    (r s phi : ℝ) (v p q t : Point) (cap : Fin 3 → ℝ) : Prop where
  chord : sqDist (w s phi) (u r) ≤ 4
  cover : sqDist v (z r s phi) ≤ 1
  outside : 1 ≤ sqDist v (DiskCovering.Geometry.Circle.FixedChordLune.upper (u r) (w s phi))
  lower : (3 / 5 : ℝ) ≤ length v
  sector : ∃ theta : ℝ, 0 ≤ theta ∧ phi - 43 / 200 ≤ theta ∧
    theta ≤ phi ∧ theta ≤ 43 / 100 ∧
    v = vsmul (length v) (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint theta)
  up : sqDist (u r) p ≤ 1
  pq : sqDist p q ≤ 4
  qv : sqDist q v ≤ 1
  vt : sqDist v t ≤ 1
  wt : sqDist (w s phi) t ≤ 1
  equalDistance : sqDist v t = sqDist (w s phi) t
  supportLower : ∀ j, (64 / 25 : ℝ) ≤ sqNorm (vectors r s phi v p q t (support j))
  capacity : ∀ j line, line ∈ lines → cap j ≤
    (line.slope : ℝ) * sqNorm (vectors r s phi v p q t (support j)) + (line.intercept : ℝ)

theorem Geometry.physical {input : Input} {lines : Array CapacityLine}
    {r s phi : ℝ} {v p q t : Point} {cap : Fin 3 → ℝ}
    (h : Geometry lines r s phi v p q t cap)
    (hr : DiskCovering.Exact.Interval.Contains (DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate.rBox input) r)
    (hs : DiskCovering.Exact.Interval.Contains (DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate.sBox input) s)
    (hp : (input.boxLower 2 : ℝ) ≤ phi ∧ phi ≤ (input.boxUpper 2 : ℝ)) :
    Physical input lines r s phi v p q t cap := by
  refine ⟨hr, hs, hp, h.chord, h.cover, h.outside, h.lower, ?_,
    h.up, h.pq, h.qv, h.vt, h.wt, h.equalDistance, h.supportLower, h.capacity⟩
  obtain ⟨theta, hzero, hgap, hphi, hupper, hv⟩ := h.sector
  refine ⟨theta, ?_, ?_, hv⟩
  · change ((max 0 (input.boxLower 2 - 43 / 200) : ℚ) : ℝ) ≤ theta
    push_cast
    exact max_le hzero (by linarith [hp.1])
  · change theta ≤ ((min (input.boxUpper 2) (43 / 100) : ℚ) : ℝ)
    push_cast
    exact le_min (hphi.trans hp.2) hupper

private theorem norm_after_rod {x y : Point} {B : ℝ}
    (hB : 0 ≤ B) (hy : sqNorm y ≤ B ^ 2) (hxy : sqDist x y ≤ 1) :
    sqNorm x ≤ (B + 1) ^ 2 := by
  have hylen := length_le_of_sq_le hB hy
  have hdist : length (vsub x y) ≤ 1 := length_le_of_sq_le (by norm_num) (by
    simpa only [sqNorm, vsub, sqDist, one_pow] using hxy)
  have ht := length_vsub_triangle x y (0, 0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero, DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at ht
  have hx : length x ≤ B + 1 := by linarith
  rw [← length_sq]
  exact (sq_le_sq₀ (length_nonneg _) (by linarith)).mpr hx

theorem geometric_facts {input : Input} {g : GeometryData} {certificate : Certificate}
    {lines : Array CapacityLine} {r s phi : ℝ} {v p q t : Point} {cap : Fin 3 → ℝ}
    (hc : DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate.check input g certificate = true)
    (h : Physical input lines r s phi v p q t cap) :
    DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.GeometricFacts g lines (vectors r s phi v p q t) cap := by
  have hf : DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate.Facts input g certificate := of_decide_eq_true hc
  have hg := DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.geometry_sound g hf.2.1
  obtain ⟨hcoordOrder, hnormOrder, hn, hcpos, hc1, hplow, hprojection,
    htan, htanc, hvmax, hznorm, hrupper, hsupper, _hr25, _hv25, _hs25⟩ := hg
  have hgeom := DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate.geometry_sound hc h.rBox h.sBox h.phiBox h.chord
  have hbox := of_decide_eq_true hf.1
  change g.rUpper = input.boxUpper 0 ∧ g.sUpper = input.boxUpper 1 ∧
    g.coordinateLower 0 0 = input.boxLower 0 ∧ g.coordinateUpper 0 0 = input.boxUpper 0 ∧
    g.coordinateLower 0 1 = 0 ∧ g.coordinateUpper 0 1 = 0 ∧
    g.normLower 0 = (input.boxLower 0) ^ 2 ∧ g.normUpper 0 = (input.boxUpper 0) ^ 2 ∧
    g.normLower 1 = (input.boxLower 1) ^ 2 ∧ g.normUpper 1 = (input.boxUpper 1) ^ 2 at hbox
  have hru : g.normUpper 0 = g.rUpper ^ 2 := by rw [hbox.1]; exact hbox.2.2.2.2.2.2.2.1
  have hsu : g.normUpper 1 = g.sUpper ^ 2 := by rw [hbox.2.1]; exact hbox.2.2.2.2.2.2.2.2.2
  have huNorm : sqNorm (u r) ≤ (g.rUpper : ℝ) ^ 2 := by
    have hh := (hgeom.norm 0).2
    simpa only [normBox, coordinates, Matrix.cons_val_zero, hru, Rat.cast_pow] using hh
  have hwNorm : sqNorm (w s phi) ≤ (g.sUpper : ℝ) ^ 2 := by
    have hh := (hgeom.norm 1).2
    simpa [normBox, coordinates, hsu, Rat.cast_pow] using hh
  have hzNorm : sqNorm (z r s phi) ≤ ((g.vNormUpper : ℝ) - 1) ^ 2 := by
    have hh := (hgeom.norm 2).2
    have hu : (g.normUpper 2 : ℝ) ≤ ((g.vNormUpper : ℝ) - 1) ^ 2 := by exact_mod_cast hznorm
    exact hh.trans hu
  have hvmaxR : (1 : ℝ) ≤ g.vNormUpper := by exact_mod_cast hvmax
  have hvNorm : sqNorm v ≤ (g.vNormUpper : ℝ) ^ 2 := by
    have hh := norm_after_rod (by linarith : 0 ≤ (g.vNormUpper : ℝ) - 1) hzNorm h.cover
    simpa only [sub_add_cancel] using hh
  have hpNorm := norm_after_rod (show (0 : ℝ) ≤ g.rUpper by exact_mod_cast hrupper)
    huNorm (by simpa only [sqDist_swap] using h.up)
  have hqNorm := norm_after_rod (by linarith : (0 : ℝ) ≤ g.vNormUpper) hvNorm h.qv
  have htNorm := norm_after_rod (show (0 : ℝ) ≤ g.sUpper by exact_mod_cast hsupper)
    hwNorm (by simpa only [sqDist_swap] using h.wt)
  obtain ⟨theta, hlo, hhi, hvpolar⟩ := h.sector
  have hcR : (0 : ℝ) < g.cosineLower := by exact_mod_cast hcpos
  have hcone : (g.cosineLower : ℝ) * length v ≤ dot (normal g) v := by
    have hh := mul_le_mul_of_nonneg_left (hgeom.sector theta hlo hhi) (length_nonneg v)
    conv_rhs => rw [hvpolar]
    dsimp [dot, vsmul] at hh ⊢
    nlinarith
  have hplowR : (g.projectionLower : ℝ) = (3 / 5 : ℝ) * (g.cosineLower : ℝ) := by
    have hh := congrArg (fun x : ℚ => (x : ℝ)) hplow
    norm_num only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hh
    exact hh
  have hprojLower : (g.projectionLower : ℝ) ≤ dot (normal g) v := by
    rw [hplowR]
    nlinarith [mul_le_mul_of_nonneg_left h.lower hcR.le]
  have hnLength : length (normal g) = 1 := by
    have hs := length_sq (normal g)
    rw [hgeom.unitNormal] at hs
    nlinarith [length_nonneg (normal g)]
  have hprojUpper : dot (normal g) v ≤ (g.projectionUpper : ℝ) :=
    (DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.projection_upper _ _ _ hnLength h.cover).trans hgeom.projectionUpper
  have hside := DiskCovering.N19.Lower.Geometry.PolarSector.cone_sides hgeom.unitNormal hcR
    (show (0 : ℝ) ≤ g.tangentUpper by exact_mod_cast htan)
    (show 1 - (g.cosineLower : ℝ) ^ 2 ≤
      (g.tangentUpper : ℝ) ^ 2 * (g.cosineLower : ℝ) ^ 2 by exact_mod_cast htanc) hcone
  have hsector := DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sector_norm_row (normal g) v hcR.le hcone hprojLower hprojUpper
  have hunit := DiskCovering.Geometry.Circle.FixedChordLune.unit_endpoints hgeom.chordPositive h.chord
  refine ⟨rfl, rfl, ?_, ?_, hgeom.uw, ?_, ?_, ?_, h.equalDistance, ?_, ?_,
    hprojLower, hprojUpper, hside, hsector, h.supportLower, ?_, h.capacity⟩
  · intro j axis
    have hh := hgeom.coordinate j axis
    fin_cases j <;> fin_cases axis <;>
      simpa [coordinates, vectors, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors, node] using hh
  · intro j
    have hh := hgeom.norm j
    fin_cases j <;> simpa [coordinates, vectors, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors, node] using hh
  · simpa [vectors, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors, z, sqDist_swap] using hunit.1
  · simpa [vectors, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors, z, sqDist_swap] using hunit.2.1
  · intro i
    fin_cases i
    · simpa [rodLeft, rodRight, rodBound, vectors, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors,
        sqDist_swap] using h.cover
    · simpa [rodLeft, rodRight, rodBound, vectors, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors] using h.up
    · simpa [rodLeft, rodRight, rodBound, vectors, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors] using h.pq
    · simpa [rodLeft, rodRight, rodBound, vectors, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors] using h.qv
    · simpa [rodLeft, rodRight, rodBound, vectors, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors] using h.vt
    · simpa [rodLeft, rodRight, rodBound, vectors, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors] using h.wt
  · simpa [vectors, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors, z,
      DiskCovering.Geometry.Circle.FixedChordLune.upper_eq_opposite] using h.outside
  · rw [← length_sq]
    exact (sq_le_sq₀ (by norm_num) (length_nonneg v)).mpr h.lower
  · intro i
    have hzUpper : sqNorm (z r s phi) ≤ (g.normUpper 2 : ℝ) := by
      simpa [normBox, coordinates] using (hgeom.norm 2).2
    fin_cases i <;> norm_num [traceUpper, vectors, DiskCovering.N19.Lower.Residual.Hexagon.RowSemantics.sourceVectors, sqNorm]
    all_goals first
      | exact huNorm
      | exact hwNorm
      | exact hzUpper
      | exact hvNorm
      | exact hpNorm
      | exact hqNorm
      | exact htNorm

/-- The complete original half relaxation is feasible for the same real
geometry.  Both checks are pure rational checks; all physical premises
are listed in `Physical` and are discharged by the actual-role adapter. -/
theorem build_sound {input : Input} {g : GeometryData} {certificate : Certificate}
    {lines : Array CapacityLine} {plan : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.Plan}
    (hc : DiskCovering.N19.Lower.Residual.Hexagon.HalfGeometryCertificate.check input g certificate = true)
    (hrows : DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.check input.rows g lines plan = true)
    {r s phi : ℝ} {v p q t : Point} {cap : Fin 3 → ℝ}
    (h : Physical input lines r s phi v p q t cap) :
    Feasible input.problem (vectors r s phi v p q t) cap :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfRowSemantics.build_sound hrows (geometric_facts hc h) input.kind.objective

end
end DiskCovering.N19.Lower.Residual.Hexagon.HalfRealization
