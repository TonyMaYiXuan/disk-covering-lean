module

public import DiskCovering.N23.Lower.Classification.CentralCarrier
public import DiskCovering.Geometry.Rod.AngularHolonomy
public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking

@[expose] public section

/-!
The actual selected III cycle meets every ray from the fixed origin.

The proof lifts the finite signed increments to real phases.  A real walk
whose final value is at least one full turn above its initial value crosses
every intermediate level on a positive step, even if other steps reverse.
That step is an actual edge, and positive cone coordinates give an actual
point of the edge on the requested ray.
-/

namespace DiskCovering.N23.Lower.Classification
open Geometry.Basic (blend cross dot length length_sq sqNorm vsmul vsub)

open Geometry.Rod.AngularHolonomy Geometry.Basic.VectorAngle Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Geometry.FiniteComplex.FiniteSectorPacking Geometry.Wheel.PolarChordDistance
open scoped BigOperators
noncomputable section

theorem cross_pos_of_signedAngle_pos {u v : Point} (h : 0 < signedAngle u v) :
    0 < cross u v := by
  by_contra hnot
  by_cases hneg : cross u v < 0
  · rw [signedAngle_of_neg hneg] at h
    linarith [(angle_mem_Icc u v).1]
  · simp [signedAngle, hnot, hneg] at h

/-- The signed increment supplies the next real phase without requiring a
positive edge angle.  A collinear same-ray step has increment zero.
-/
theorem second_endpoint_signed_phase {u v : Point} {a : ℝ}
    (hu0 : 0 < length u)
    (hzero : cross u v=0 → angle u v=0)
    (hu : u=polarPoint (length u) a) :
    v=polarPoint (length v) (a+signedAngle u v) := by
  have hR : length u ≠ 0 := ne_of_gt hu0
  have hx : sqNorm u*v.1=dot u v*u.1-cross u v*u.2 := by
    dsimp [sqNorm, dot, cross]
    ring
  have hy : sqNorm u*v.2=dot u v*u.2+cross u v*u.1 := by
    dsimp [sqNorm, dot, cross]
    ring
  obtain ⟨hd,hc⟩ := signedAngle_gram hzero
  have hux : u.1=length u*Real.cos a := congrArg Prod.fst hu
  have huy : u.2=length u*Real.sin a := congrArg Prod.snd hu
  apply Prod.ext
  · apply mul_left_cancel₀ (pow_ne_zero 2 hR)
    calc
      _ = dot u v*u.1-cross u v*u.2 := by simpa only [length_sq] using hx
      _ = _ := by
        rw [hd, hc, hux, huy]
        simp only [polarPoint, Real.cos_add]
        ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 hR)
    calc
      _ = dot u v*u.2+cross u v*u.1 := by simpa only [length_sq] using hy
      _ = _ := by
        rw [hd, hc, hux, huy]
        simp only [polarPoint, Real.sin_add]
        ring

/-- A finite real walk crosses every level between its initial and final
values on some positively oriented step; monotonicity is not assumed. -/
theorem real_walk_crossing (p : ℕ → ℝ) (n : ℕ) (x : ℝ)
    (hstart : p 0 ≤ x) (hend : x < p n) :
    ∃ j : ℕ, j < n ∧ p j ≤ x ∧ x < p (j+1) := by
  revert hend
  induction n with
  | zero =>
      intro hend
      exact False.elim (not_lt_of_ge hstart hend)
  | succ n ih =>
      intro hend
      by_cases hprev : x < p n
      · obtain ⟨j, hj, hj0, hj1⟩ := ih hprev
        exact ⟨j, by omega, hj0, hj1⟩
      · exact ⟨n, Nat.lt_succ_self n, le_of_not_gt hprev, hend⟩

/-- An entirely finite ray-coverage theorem for a vertex list.  The input
is its actual angular increment, not a separately supplied direction cover.
-/
theorem positive_rays_covered_of_angular_lower {n : ℕ} (hn : 0 < n) (v : Fin n → Point)
    (hv : ∀ i, 0 < length (v i))
    (hzero : ∀ i, cross (v i) (v (finRotate n i))=0 →
      angle (v i) (v (finRotate n i))=0)
    (hfull : 2*Real.pi ≤ ∑ i : Fin n, signedAngle (v i) (v (finRotate n i)))
    (w : Point) (hw : sqNorm w=1) :
    ∃ i : Fin n, 0 < cross (v i) (v (finRotate n i)) ∧
      ∃ t scale : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 < scale ∧
      blend t (v i) (v (finRotate n i)) = vsmul scale w := by
  let index : ℕ → Fin n := fun j => ⟨j%n, Nat.mod_lt _ hn⟩
  have index_value (i : Fin n) : index i.val=i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  have index_next (j : ℕ) : index (j+1)=finRotate n (index j) := by
    apply Fin.ext
    rw [finRotate_val]
    change (j + 1) % n = (j % n + 1) % n
    exact (Nat.mod_add_mod j n 1).symm
  let θ : ℕ → ℝ := fun j => signedAngle (v (index j)) (v (finRotate n (index j)))
  obtain ⟨a, ha, hrep0⟩ := exists_phase (hv (index 0))
  let phase : ℕ → ℝ := fun j => a+∑ k ∈ Finset.range j, θ k
  have phase_zero : phase 0=a := by simp [phase]
  have phase_step (j : ℕ) : phase (j+1)=phase j+θ j := by
    simp [phase, Finset.sum_range_succ, add_assoc]
  have phase_rep (j : ℕ) : v (index j)=polarPoint (length (v (index j))) (phase j) := by
    induction j with
    | zero => simpa only [phase_zero] using hrep0
    | succ j ih =>
        rw [index_next, phase_step]
        exact second_endpoint_signed_phase (hv (index j)) (hzero (index j)) ih
  have hsum : (∑ j ∈ Finset.range n, θ j)=
      ∑ i : Fin n, signedAngle (v i) (v (finRotate n i)) := by
    rw [← Fin.sum_univ_eq_sum_range θ n]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [θ]
    rw [index_value]
  have phase_last : a+2*Real.pi ≤ phase n := by
    dsimp [phase]
    rw [hsum]
    linarith
  have hwLen : length w=1 := by simp [length, hw]
  obtain ⟨b, hb, hwrep⟩ := exists_phase (by rw [hwLen]; norm_num : 0 < length w)
  have hwUnit : unit b=w := by simpa only [hwLen, unit] using hwrep.symm
  let x : ℝ := if b<a then b+2*Real.pi else b
  have hxRange : a ≤ x ∧ x < a+2*Real.pi := by
    dsimp [x]
    split_ifs with hba
    · constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    · constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hxUnit : unit x=w := by
    dsimp [x]
    split_ifs
    · rw [unit_add_two_pi]
      exact hwUnit
    · exact hwUnit
  obtain ⟨j, hj, hj0, hj1⟩ := real_walk_crossing phase n x
    (by simpa only [phase_zero] using hxRange.1) (hxRange.2.trans_le phase_last)
  let i : Fin n := index j
  have htheta : 0 < θ j := by rw [phase_step] at hj1; linarith
  have hcross : 0 < cross (v i) (v (finRotate n i)) :=
    cross_pos_of_signedAngle_pos htheta
  have hstep : phase (j+1)=phase j+angle (v i) (v (finRotate n i)) := by
    rw [phase_step]
    change phase j+signedAngle (v i) (v (finRotate n i)) = _
    rw [signedAngle_of_pos hcross]
  have hrep : v i=polarPoint (length (v i)) (phase j) := phase_rep j
  by_cases hendpoint : phase j=x
  · refine ⟨i, hcross, 1, length (v i), by norm_num, by norm_num, hv i, ?_⟩
    have hpoint : v i=vsmul (length (v i)) (unit x) := by
      rw [hendpoint] at hrep
      simpa [unit, polarPoint, vsmul] using hrep
    simpa [blend, hxUnit] using hpoint
  · have hxOpen : x ∈ Set.Ioo (phase j) (phase j+angle (v i) (v (finRotate n i))) :=
      ⟨lt_of_le_of_ne hj0 hendpoint, by rwa [← hstep]⟩
    have hcone := unit_mem_positiveCone hcross hrep hxOpen
    obtain ⟨t, s, ht, hs, hpoint⟩ := positiveCone_as_open_segment hcone
    change unit x=vsmul s (blend t (v i) (v (finRotate n i))) at hpoint
    have hscaled : blend t (v i) (v (finRotate n i))=vsmul (1/s) (unit x) := by
      rw [hpoint]
      apply Prod.ext <;> dsimp [vsmul] <;> field_simp [ne_of_gt hs]
    refine ⟨i, hcross, t, 1/s, ht.1.le, ht.2.le, one_div_pos.mpr hs, ?_⟩
    simpa only [hxUnit] using hscaled

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

/-- Every direction is met by an actual edge of the same selected simple
cycle, at a positive radial distance from the fixed origin. -/
theorem positive_edges_cover_every_direction (u : Point) (hu : sqNorm u=1) :
    ∃ i : Fin C.cycle.length,
      0 < cross (D.center (C.cycle.vertex i))
        (D.center (C.cycle.vertex (finRotate C.cycle.length i))) ∧
      ∃ t scale : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 < scale ∧
      blend t (D.center (C.cycle.vertex i))
        (D.center (C.cycle.vertex (finRotate C.cycle.length i))) = vsmul scale u := by
  have hz : length (0,0)<1-3*D.rho := by
    have hlen : length (0,0)=0 := by simp [length, sqNorm]
    rw [hlen]
    linarith [D.rho_third]
  apply positive_rays_covered_of_angular_lower C.cycle.length_pos
    (fun i => D.center (C.cycle.vertex i))
  · intro i
    simpa [vsub] using (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_relative_nonzero D) C.cycle hz i
  · intro i hi
    have h := (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.cycle_collinear_angle_zero D) C.cycle hz i
      (by simpa [vsub] using hi)
    simpa [vsub] using h
  · exact C.origin_angular_lower_explicit_of_third D.rho_third
  · exact hu

theorem covers_every_direction (u : Point) (hu : sqNorm u=1) :
    ∃ i : Fin C.cycle.length, ∃ t scale : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 < scale ∧
      blend t (D.center (C.cycle.vertex i))
        (D.center (C.cycle.vertex (finRotate C.cycle.length i))) = vsmul scale u := by
  obtain ⟨i, _, t, scale, ht0, ht1, hscale, hpoint⟩ := C.positive_edges_cover_every_direction u hu
  exact ⟨i, t, scale, ht0, ht1, hscale, hpoint⟩

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N23.Lower.Classification
