module

public import DiskCovering.Geometry.Radial.RadialNormalization
public import DiskCovering.Geometry.UnitDiskVoronoi.Faces
public import DiskCovering.Geometry.Basic.Projection

@[expose] public section

/-!
Radial truncation of a fixed cap acts on test points. The normalized
centers, their cell labels and the entire original face-witness table
are shared with the input cover.
-/
namespace DiskCovering.Geometry.Radial.CapRadialTransport
open DiskCovering.Geometry.Basic (blend dot dot_scale_right length sqNorm sqNorm_scale unitDisk_iff vadd vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open DiskCovering.Geometry.Circle (CircularCap exists_blend_of_chord unit_pair_chord_level)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization

/-- Cut a ray on the chord line of the cap. -/
noncomputable def chordFactor (a b x : Point) : ℝ :=
  dot (vadd a b) a / dot (vadd a b) x

noncomputable def chordPoint (a b x : Point) : Point := vsmul (chordFactor a b x) x

theorem factor_bounds {a b x : Point} (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hn : 0 < sqNorm (vadd a b)) (hx : CircularCap a b x) :
    0 < chordFactor a b x ∧ chordFactor a b x ≤ 1 := by
  have hlevel : 0 < dot (vadd a b) a := by rw [unit_pair_chord_level ha hb]; positivity
  have hden := hlevel.trans_le hx.2
  exact ⟨div_pos hlevel hden, (div_le_one hden).mpr hx.2⟩

theorem radial_segment_cap {a b x : Point} {t : ℝ} (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hn : 0 < sqNorm (vadd a b)) (hx : CircularCap a b x)
    (ht0 : chordFactor a b x ≤ t) (ht1 : t ≤ 1) : CircularCap a b (vsmul t x) := by
  have hlevel : 0 < dot (vadd a b) a := by rw [unit_pair_chord_level ha hb]; positivity
  have hden := hlevel.trans_le hx.2
  have ht : 0 ≤ t := ((factor_bounds ha hb hn hx).1.trans_le ht0).le
  refine ⟨(unitDisk_iff _).mpr ?_, ?_⟩
  · rw [sqNorm_scale]
    have htsq := pow_le_pow_left₀ ht ht1 2
    have hx' := (unitDisk_iff _).mp hx.1
    nlinarith only [htsq, mul_le_mul_of_nonneg_left hx' (sq_nonneg t)]
  · rw [dot_scale_right, mul_comm t]
    simpa [chordFactor, mul_comm] using (div_le_iff₀ hden).mp ht0

theorem chordPoint_on_segment {a b x : Point} (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hab : a ≠ b) (hn : 0 < sqNorm (vadd a b)) (hx : CircularCap a b x) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ chordPoint a b x = blend t a b := by
  have hfactor := factor_bounds ha hb hn hx
  have hcap := radial_segment_cap ha hb hn hx le_rfl hfactor.2
  refine exists_blend_of_chord ha hb hab hn hcap.1 ?_
  have hlevel : 0 < dot (vadd a b) a := by rw [unit_pair_chord_level ha hb]; positivity
  have hd := hlevel.trans_le hx.2
  unfold chordPoint chordFactor
  rw [dot_scale_right]
  field_simp [hd.ne']

theorem cap_transport {n : ℕ} {c : Fin n → Point} {U₀ : ℝ}
    (h : NormalizedCover c U₀) (hU : U₀ ^ 2 < 1) (owner : Fin n)
    {a b x : Point} (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hn : 0 < sqNorm (vadd a b)) (hca : VoronoiCell c owner a) (hcb : VoronoiCell c owner b)
    (hx : CircularCap a b x) {t : ℝ} (ht0 : chordFactor a b x ≤ t) (ht1 : t ≤ 1) :
    VoronoiCell c owner (vsmul t x) ∧ sqDist (vsmul t x) (c owner) ≤ U₀ ^ 2 := by
  have hcell := radial_cell_contains_cap h.covering hU (fun i => (h.radial_wall i).le)
    owner ha hb hca hcb (radial_segment_cap ha hb hn hx ht0 ht1)
  exact ⟨hcell, cell_distance_le h.covering hcell⟩

theorem transport_with_original_faces {n : ℕ} {c : Fin n → Point} {U₀ : ℝ}
    (h : NormalizedCover c U₀) (hU : U₀ ^ 2 < 1) (owner : Fin n)
    {a b : Point} (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hn : 0 < sqNorm (vadd a b)) (hca : VoronoiCell c owner a) (hcb : VoronoiCell c owner b) :
    (∀ x, CircularCap a b x → ∀ t, chordFactor a b x ≤ t → t ≤ 1 →
      VoronoiCell c owner (vsmul t x) ∧ sqDist (vsmul t x) (c owner) ≤ U₀ ^ 2) ∧
    (∀ f : VoronoiFace c, sqNorm f.witness < 1 ∧
      ∀ i ∈ f.val, length (vsub f.witness (c i)) ≤ U₀) :=
  ⟨fun _ hx _ ht0 ht1 => cap_transport h hU owner ha hb hn hca hcb hx ht0 ht1,
    fun f => f.witness_rods h.covering h.no_three_collinear h.no_four_cocircular
      h.no_boundary_circumcenter⟩

/-- Select a fixed cap-normalization radius for an arbitrary strict cover.
The original face table of the resulting normalized placement is then
available with that very placement and radius throughout truncation. -/
theorem prepare_fixed {n : ℕ} {c : Fin n → Point} {r U₀ : ℝ}
    (hc : covers n c r) (hr : r < U₀) (hU₀ : U₀ < 1) :
    ∃ σ : ℝ, ∃ d : Fin n → Point,
      r < σ ∧ σ < U₀ ∧ covers n d σ ∧ NormalizedCover d U₀ ∧
      ∀ f : VoronoiFace d, sqNorm f.witness < 1 ∧
        ∀ i ∈ f.val, length (vsub f.witness (d i)) ≤ U₀ := by
  obtain ⟨σ, d, hs, ht, hd, hn⟩ := strict_cover_has_fixed_radial_general_position hc hr hU₀
  exact ⟨σ, d, hs, ht, hd, hn, fun f => f.witness_rods hn.covering hn.no_three_collinear
    hn.no_four_cocircular hn.no_boundary_circumcenter⟩

end DiskCovering.Geometry.Radial.CapRadialTransport
