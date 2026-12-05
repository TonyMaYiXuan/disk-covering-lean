module

public import DiskCovering.N24.Lower.B15.Circle.SixGuardRods
meta import DiskCovering.N24.Lower.B15.Circle.SixGuardRods

@[expose] public section

namespace DiskCovering.N24.B15.Circle.SixGuardRadius
open SupportCapacity SupportCapacityGeometry UnitDiskVoronoi RadialNormalization
open Radial.DirectPrice PolarChordDistance
noncomputable section

def cut := Real.sqrt (1-comparisonRadius^2)
def clip (p : Point) := vsmul (1/comparisonRadius) (radialProjectionAt cut p)
def normRadius (p : Point) := min (length p) cut/comparisonRadius
private theorem upos : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
private theorem cpos : 0<cut := Real.sqrt_pos.mpr (by norm_num [comparisonRadius,comparisonQ])

theorem length_clip (p : Point) : length (clip p)=normRadius p := by
  have hu := upos
  rw [clip,length_vsmul_nonneg _ _ (by positivity),Radial.projected_length_at cpos,normRadius]
  ring

theorem polar {p : Point} (t : ℝ) (hp : p=polarPoint (length p) t) :
    clip p=polarPoint (normRadius p) t := by
  have h := Radial.clip_polar_at cpos t hp
  rw [Radial.projected_length_at cpos] at h
  unfold clip
  rw [h]
  apply Prod.ext <;> dsimp [vsmul,polarPoint,normRadius] <;> ring

theorem rods {u : ℝ} (h : 0≤u) (hu : u≤comparisonRadius) {p q : Point}
    (hd : sqDist p q≤u^2) : sqDist (clip p) (clip q)≤1 := by
  rw [clip,clip,sqDist_vsmul]
  have hi := (radialProjectionAt_nonexpansive cpos p q).trans
    (hd.trans (pow_le_pow_left₀ h hu 2))
  calc
    _ ≤ (1/comparisonRadius)^2*comparisonRadius^2 := mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _ = 1 := by field_simp [upos.ne']

private theorem fits : ∀ k : Bin,
    0≤1+tmin k ∧ (comparisonQ*(1+tmin k))^2≤1-comparisonQ^2 := by native_decide

theorem actual {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (hu : D.rho≤comparisonRadius)
    (j : Fin D.B) :
    ∃ k : Bin, (low k:ℝ)≤D.arc j ∧ D.arc j≤(high k:ℝ) ∧
      1+(tmin k:ℝ)≤normRadius (D.center (D.boundary.owner j)) ∧
      normRadius (D.center (D.boundary.owner j))≤cut/comparisonRadius := by
  have dom := Radial.arc_domain D hu j
  obtain ⟨k,hk⟩ := choose_bin dom
  have grid := grid_floor dom k hk
  obtain ⟨hp,hm⟩ := boundary_arc_endpoint_bounds D.boundary (covers_mono_radius D.covering hu) j
  have lower := arc_center_norm (boundaryPoint_sqNorm _) hp hm
  have rad : 1+(tmin k:ℝ)≤outerRadius comparisonRadius (D.arc j)/comparisonRadius := by
    change (tmin k:ℝ)≤outerRadius comparisonRadius (D.arc j)/comparisonRadius-1 at grid
    linarith
  have bound : comparisonRadius*(1+(tmin k:ℝ))≤cut := by
    have e : (comparisonRadius*(1+(tmin k:ℝ)))^2≤1-comparisonRadius^2 := by
      have rational : (((comparisonQ*(1+tmin k))^2:ℚ):ℝ) ≤ ((1-comparisonQ^2:ℚ):ℝ) := by
        exact_mod_cast (fits k).2
      simpa only [comparisonRadius,Rat.cast_pow,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_one] using rational
    have h0 : 0≤comparisonRadius*(1+(tmin k:ℝ)) := mul_nonneg upos.le (by exact_mod_cast (fits k).1)
    apply (sq_le_sq₀ h0 cpos.le).mp
    rw [cut,Real.sq_sqrt (by norm_num [comparisonRadius,comparisonQ])]
    exact e
  refine ⟨k,hk.1,hk.2,?_,div_le_div_of_nonneg_right (min_le_right _ _) upos.le⟩
  apply (le_div_iff₀ upos).mpr
  apply le_min ((le_div_iff₀ upos).mp rad |>.trans lower)
  simpa [mul_comm] using bound

end
end DiskCovering.N24.B15.Circle.SixGuardRadius
