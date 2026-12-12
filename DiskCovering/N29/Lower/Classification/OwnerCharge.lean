module

public import DiskCovering.N29.Lower.Classification.OverlapPrice
public import DiskCovering.N29.Lower.Classification.AutonomousBlock
public import DiskCovering.Geometry.Radial.BoundaryCenterWinding

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.Overlap
open Geometry.Basic (cross dot length length_nonneg length_sq sqDist_eq sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

theorem foot_exists {q D : ℝ} (hq : 1 < q) (hl : q-1 ≤ D) (hu : D^2 ≤ q^2-1) :
    Nonempty (Foot q D) := by
  let c := (q^2+1-D^2)/(2*q)
  have hq0 : 0 < q := by linarith
  have hD : 0 < D := by linarith
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by positivity)
  have hc1 : c ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*q)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ D+(q-1) by linarith)]
  have hsq : 0 ≤ 1-c^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (show 0 ≤ 1+c by linarith)]
  let s := Real.sqrt (1-c^2)
  have hsu : s^2 = 1-c^2 := Real.sq_sqrt hsq
  have he : 2*q*c = q^2+1-D^2 := by dsimp [c]; field_simp
  exact ⟨⟨c,s,hc0,Real.sqrt_nonneg _,by linarith,by nlinarith⟩⟩

private theorem footprint_angle {q : ℝ} {u c : Point} (hq : 1 < q) (hu : sqNorm u = 1)
    (hc : 0 < length c) (hrod : q^2*sqDist u c ≤ 1) (F : Foot q (q*length c)) :
    Geometry.Basic.VectorAngle.angle u c ≤ F.beta := by
  have hq0 : 0 < q := by linarith
  have hunit : length u = 1 := by nlinarith [length_sq u,length_nonneg u]
  have hgram := Geometry.Basic.VectorAngle.gram u c
  rw [hunit,one_mul] at hgram
  have htr := (F.trig hq (mul_pos hq0 hc)).1
  have hdot : 2*q*(q-F.c) ≤ 2*q^2*dot u c := by
    rw [sqDist_eq,hu,← length_sq c] at hrod
    nlinarith only [F.metric,F.unit,hrod]
  have hcos : q-F.c ≤ q*dot u c := by
    apply (le_of_mul_le_mul_left _ (show 0 < 2*q by positivity))
    nlinarith only [hdot]
  rw [hgram,← mul_assoc,← htr] at hcos
  have hle := le_of_mul_le_mul_left hcos (mul_pos hq0 hc)
  by_contra! hh
  have hbeta : 0 ≤ F.beta := by
    apply Real.arctan_nonneg.mpr
    have hc1 : F.c ≤ 1 := by nlinarith [F.unit,F.c0,sq_nonneg F.s]
    exact div_nonneg F.s0 (by linarith)
  exact (not_lt_of_ge hle) (Real.cos_lt_cos_of_nonneg_of_le_pi hbeta (Geometry.Basic.VectorAngle.angle_mem_Icc u c).2 hh)

/-- Lower bound for the actual oriented owner-polygon shoelace sum at a
fixed working radius. This uses the original signed turn through each
handover, including the last-to-first step. -/
theorem price_sum {n : ℕ} {d : Fin n → Point} {ρ q p c : ℝ}
    (h : NormalizedCover d ρ) (C : BoundaryCycle d) (hq : 1 < q) (hρ : ρ < 1/2)
    (hinv : q*ρ = 1) (hp : q^2-1 ≤ p)
    (prices : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → -c ≤ phi q p t) :
    2*p*Real.pi - (2*c+1)*C.count ≤
      q^2 * ∑ i, cross (d (C.owner i)) (d (C.owner (C.next i))) := by
  classical
  let z := fun i => d (C.owner i)
  let D := fun i => q*length (z i)
  let Δ := fun i => Geometry.Basic.SignedAngle.value (z i) (z (C.next i))
  have hq0 : 0 < q := by linarith
  have hsq : q^2*ρ^2 = 1 := by rw [← mul_pow,hinv]; norm_num
  have hfar (i) : q-1 ≤ D i := by
    have hmem : C.owner i ∈ unitBoundaryCells d := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.switch i,C.switch_unit i,(C.switch_cells i).1⟩
    have hf := mul_le_mul_of_nonneg_left (boundary_center_far h.covering hmem) hq0.le
    dsimp [D,z]
    nlinarith only [hinv,hf]
  have hwall (i) : (D i)^2 ≤ q^2-1 := by
    have hb := mul_le_mul_of_nonneg_left (h.radial_wall (C.owner i)).le (sq_nonneg q)
    dsimp [D,z]; rw [mul_pow,length_sq]; nlinarith only [hsq,hb]
  have hD (i) : 0 < D i := by linarith [hfar i]
  let F := fun i => Classical.choice (foot_exists hq (hfar i) (hwall i))
  have angle (i) : Δ i ≤ (F i).beta + (F (C.next i)).beta := by
    have hn (j) : 0 < length (z j) := pos_of_mul_pos_right (hD j) hq0.le
    have hit (j) (hj : VoronoiCell d (C.owner j) (C.switch i)) :
        Geometry.Basic.VectorAngle.angle (C.switch i) (z j) ≤ (F j).beta := by
      apply footprint_angle hq (C.switch_unit _) (hn j) _ (F j)
      calc q^2*sqDist (C.switch i) (z j) ≤ q^2*ρ^2 :=
             mul_le_mul_of_nonneg_left (cell_distance_le h.covering hj) (sq_nonneg _)
           _ = 1 := hsq
    have h1 := hit i (C.switch_cells i).1
    have h2 := hit _ (C.switch_cells i).2
    rw [Geometry.Basic.VectorAngle.angle_symm,← Geometry.Basic.SignedAngle.abs_value] at h1
    rw [← Geometry.Basic.SignedAngle.abs_value] at h2
    have turn := Geometry.Radial.BoundaryCenterWinding.center_edge_turn C h hρ i
    unfold Geometry.Basic.SignedAngle.turn at turn
    field_simp [Real.pi_ne_zero] at turn
    dsimp [Δ,z] at *
    linarith [le_abs_self (Geometry.Basic.SignedAngle.value (d (C.owner i)) (C.switch i)),
      le_abs_self (Geometry.Basic.SignedAngle.value (C.switch i) (d (C.owner (C.next i))))]
  have each (i : Fin C.count) :
      -(2*c+1) ≤ q^2*cross (z i) (z (C.next i))-p*Δ i := by
    have hk : D i*D (C.next i) ≤ p := by
      nlinarith [hwall i,hwall (C.next i),sq_nonneg (D i-D (C.next i))]
    have he := edge_charge (F i) (F (C.next i)) hq (hD i) (hD _) hk (angle i) prices
    rw [Geometry.Basic.SignedAngle.cross_value]
    dsimp [D,Δ] at he ⊢
    nlinarith only [he]
  have htot := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => each i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum] at htot
  have ht := Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C h hρ
  simp only [Geometry.Basic.SignedAngle.turn,← Finset.sum_div] at ht
  have hd : ∑ i, Δ i = 2*Real.pi := by
    simpa [Δ,z] using (div_eq_iff (show 2*Real.pi ≠ 0 by positivity)).mp ht
  rw [hd] at htot
  dsimp [z] at htot
  linarith

end
end DiskCovering.N29.Lower.Classification.Overlap
