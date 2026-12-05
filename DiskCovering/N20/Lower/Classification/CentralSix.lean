module

public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
public import DiskCovering.Geometry.Circle.CircleSampleCount
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

meta import DiskCovering.Basic
meta import DiskCovering.Geometry.Wheel.DirectArcArea
meta import DiskCovering.Geometry.Wheel.WheelAnchor
meta import DiskCovering.Geometry.Wheel.WheelArcCalculus
meta import DiskCovering.Geometry.Wheel.WheelAreaCalculus
meta import DiskCovering.Geometry.Wheel.WheelPriceSupport
meta import DiskCovering.Geometry.Wheel.WheelScalarAlgebra
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Geometry.Basic.CoverStability
meta import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.Geometry.Basic.Irredundant
meta import DiskCovering.Geometry.Basic.Normalization
meta import DiskCovering.Geometry.Basic.Planar
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.Geometry.Basic.Projection
meta import DiskCovering.Geometry.Circle.CircleSampleCount
meta import DiskCovering.Geometry.Circle.CircularCap
meta import DiskCovering.Geometry.Circle.ClippedChord
meta import DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking
meta import DiskCovering.Geometry.Radial.BoundaryArcCapacity
meta import DiskCovering.Geometry.Radial.BoundaryDirectionCap
meta import DiskCovering.Geometry.Radial.RadialArcCapacity
meta import DiskCovering.Geometry.Radial.RadialBoundaryArc
meta import DiskCovering.Geometry.Radial.RadialBoundaryCycle
meta import DiskCovering.Geometry.Radial.RadialBoundaryPartition
meta import DiskCovering.Geometry.Radial.RadialBoundaryRegularity
meta import DiskCovering.Geometry.Radial.RadialBoundaryVertices
meta import DiskCovering.Geometry.Radial.RadialCapCore
meta import DiskCovering.Geometry.Radial.RadialNormalization
meta import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
meta import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
meta import DiskCovering.Geometry.UnitDiskVoronoi.Cells
meta import DiskCovering.Geometry.UnitDiskVoronoi.Circle
meta import DiskCovering.Geometry.UnitDiskVoronoi.Edges
meta import DiskCovering.Geometry.UnitDiskVoronoi.Faces
meta import DiskCovering.Geometry.UnitDiskVoronoi.OwnerIntervals
meta import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
meta import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
meta import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
meta import DiskCovering.Geometry.Wheel.WheelTriangleGeometry

@[expose] public section

/-!
A direct six-disk obstruction at radius 591/1000, used after rescaling the
actual central disk.  The 89 exact boundary witnesses are covered at most
18 at a time.  A disk also containing the origin covers at most 16.  Thus
five disks cover at most 88 witnesses.  No owner cycle, generic position,
support-circle assumption, area approximation or finite sampling of centers
is used in this theorem.
-/

namespace DiskCovering.N20.Classification.CentralSix

open UnitDiskVoronoi
open scoped BigOperators

def sigmaQ : ℚ := 591/1000
def sampleTurn (k : ℕ) : ℚ := (k : ℚ)/89

/-- Only the 89 possible angular differences are evaluated, not 89² pairs. -/
def check : Bool := (List.range 89).all fun k =>
  (if 18 ≤ k ∧ k ≤ 71 then
    RationalTrig.checkCosTurn (sampleTurn k) (-1) (37/125) else true) &&
  (if 16 ≤ k ∧ k ≤ 73 then
    RationalTrig.checkCosTurn (sampleTurn k) (-1) (107/250) else true)

theorem actual_check : check = true := by native_decide

/-- A cyclic clique in a short power of the N-cycle fits into at most K
integer positions.  This counts every possible subset; it is not an
enumeration of a few extremal sets. -/
theorem cyclic_clique_card_le {N K : ℕ} (hK : 0 < K) (hNK : 3*K ≤ N)
    (S : Finset ℕ) (hN : ∀ i ∈ S, i < N)
    (hnear : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → j-i < K ∨ N-K < j-i) :
    S.card ≤ K := by
  classical
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm : m ∈ S := Finset.min'_mem S hS
    have hmin (i : ℕ) (hi : i ∈ S) : m ≤ i := Finset.min'_le S i hi
    let L := S.filter (fun i => i < m+K)
    let H := S.filter (fun i => m+K ≤ i)
    have hmL : m ∈ L := Finset.mem_filter.mpr ⟨hm,by omega⟩
    have hL : L.Nonempty := ⟨m,hmL⟩
    have hlow (i : ℕ) (hi : i ∈ L) : i < m+K := (Finset.mem_filter.mp hi).2
    have hhigh (i : ℕ) (hi : i ∈ H) : N-K < i-m := by
      have hiS := (Finset.mem_filter.mp hi).1
      have him := (Finset.mem_filter.mp hi).2
      rcases hnear m hm i hiS (hmin i hiS) with hlo | hhi
      · omega
      · exact hhi
    by_cases hH : H.Nonempty
    · let l := L.max' hL
      let h := H.min' hH
      have hl : l ∈ L := Finset.max'_mem L hL
      have hh : h ∈ H := Finset.min'_mem H hH
      have hlS := (Finset.mem_filter.mp hl).1
      have hhS := (Finset.mem_filter.mp hh).1
      have hlm := hlow l hl
      have hhm := hhigh h hh
      have hml := hmin l hlS
      have hmh := hmin h hhS
      have hlN := hN l hlS
      have hhN := hN h hhS
      have hlh : l ≤ h := by omega
      have hgap : K ≤ h-l := by omega
      have hwrap : N-K < h-l := by
        rcases hnear l hlS h hhS hlh with hsmall | hlarge
        · omega
        · exact hlarge
      have hsub : S ⊆ Finset.Icc m l ∪ Finset.Icc h (N-1) := by
        intro i hi
        by_cases hiL : i < m+K
        · apply Finset.mem_union.mpr
          left
          apply Finset.mem_Icc.mpr
          exact ⟨hmin i hi,Finset.le_max' L i (Finset.mem_filter.mpr ⟨hi,hiL⟩)⟩
        · apply Finset.mem_union.mpr
          right
          apply Finset.mem_Icc.mpr
          refine ⟨Finset.min'_le H i (Finset.mem_filter.mpr ⟨hi,by omega⟩),?_⟩
          have := hN i hi
          omega
      have hcard := (Finset.card_le_card hsub).trans
        (Finset.card_union_le (Finset.Icc m l) (Finset.Icc h (N-1)))
      simp only [Nat.card_Icc] at hcard
      omega
    · have hsub : S ⊆ Finset.Icc m (m+K-1) := by
        intro i hi
        apply Finset.mem_Icc.mpr
        refine ⟨hmin i hi,?_⟩
        by_contra hbad
        have hiH : i ∈ H := Finset.mem_filter.mpr ⟨hi,by omega⟩
        exact hH ⟨i,hiH⟩
      have hcard := Finset.card_le_card hsub
      simp only [Nat.card_Icc] at hcard
      omega
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [hempty]

noncomputable section

def sigma : ℝ := (sigmaQ : ℝ)
def point (k : ℕ) : Point := boundaryPoint ((k : ℝ)/89)

theorem point_unit (k : ℕ) : sqNorm (point k) = 1 := boundaryPoint_sqNorm _

theorem ordinary_cos_bound {k : ℕ} (hlo : 18 ≤ k) (hhi : k ≤ 71) :
    Real.cos (2*Real.pi*((k : ℝ)/89)) ≤ 37/125 := by
  have hk : k ∈ List.range 89 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp actual_check k hk
  have hh := (Bool.and_eq_true_iff.mp h).1
  have hc : RationalTrig.checkCosTurn (sampleTurn k) (-1) (37/125) = true := by
    simpa only [ite_eq_left (show 18 ≤ k ∧ k ≤ 71 from ⟨hlo,hhi⟩)] using hh
  simpa [sampleTurn] using (RationalTrig.cosTurnBounds_sound _ _ _ hc).2

theorem origin_cos_bound {k : ℕ} (hlo : 16 ≤ k) (hhi : k ≤ 73) :
    Real.cos (2*Real.pi*((k : ℝ)/89)) ≤ 107/250 := by
  have hk : k ∈ List.range 89 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp actual_check k hk
  have hh := (Bool.and_eq_true_iff.mp h).2
  have hc : RationalTrig.checkCosTurn (sampleTurn k) (-1) (107/250) = true := by
    simpa only [ite_eq_left (show 16 ≤ k ∧ k ≤ 73 from ⟨hlo,hhi⟩)] using hh
  simpa [sampleTurn] using (RationalTrig.cosTurnBounds_sound _ _ _ hc).2

theorem point_distance_of_cos {i j : ℕ} {b : ℝ} (hij : i ≤ j)
    (hcos : Real.cos (2*Real.pi*(((j-i : ℕ) : ℝ)/89)) ≤ b) :
    2-2*b ≤ sqDist (point i) (point j) := by
  have harg : 2*Real.pi*((i : ℝ)/89-(j : ℝ)/89) =
      -(2*Real.pi*(((j-i : ℕ) : ℝ)/89)) := by
    rw [Nat.cast_sub hij]
    ring
  have hcos' : Real.cos (2*Real.pi*((i : ℝ)/89-(j : ℝ)/89)) ≤ b := by
    rw [harg,Real.cos_neg]
    exact hcos
  dsimp [point]
  rw [sqDist_eq,boundaryPoint_sqNorm,boundaryPoint_sqNorm,boundaryPoint_dot]
  linarith only [hcos']

theorem ordinary_far_distance {i j : ℕ} (hij : i ≤ j)
    (hlo : 18 ≤ j-i) (hhi : j-i ≤ 71) :
    (176/125 : ℝ) ≤ sqDist (point i) (point j) := by
  have h := point_distance_of_cos hij (ordinary_cos_bound hlo hhi)
  norm_num at h
  exact h

theorem origin_far_distance {i j : ℕ} (hij : i ≤ j)
    (hlo : 16 ≤ j-i) (hhi : j-i ≤ 73) :
    (143/125 : ℝ) ≤ sqDist (point i) (point j) := by
  have h := point_distance_of_cos hij (origin_cos_bound hlo hhi)
  norm_num at h
  exact h

/-- A real disk containing 0 and two unit points cannot realize the second
far-pair threshold.  The proof is polynomial and valid for every center. -/
theorem origin_pair_distance_lt {p q c : Point}
    (hpUnit : sqNorm p = 1) (hqUnit : sqNorm q = 1)
    (hp : sqDist p c ≤ sigma^2) (hq : sqDist q c ≤ sigma^2)
    (hzero : sqNorm c ≤ sigma^2) : sqDist p q < 143/125 := by
  let u : ℝ := (591/1000)^2
  let v : ℝ := sqNorm c
  let a : Point := (p.1+q.1,p.2+q.2)
  let z : ℝ := dot a c
  have hv0 : 0 ≤ v := sqNorm_nonneg c
  have hvu : v ≤ u := by simpa [v,u,sigma,sigmaQ] using hzero
  have hdot : 1+v-u ≤ z := by
    dsimp [v,u,z,a,dot,sqNorm,sqDist,sigma,sigmaQ] at *
    nlinarith
  have hleft0 : 0 ≤ 1+v-u := by norm_num [u] at *; linarith
  have hz0 : 0 ≤ z := hleft0.trans hdot
  have hleftsq : (1+v-u)^2 ≤ z^2 := (sq_le_sq₀ hleft0 hz0).2 hdot
  have hcs : z^2 ≤ sqNorm a*v := by
    have hdet := sq_nonneg (a.1*c.2-a.2*c.1)
    dsimp [z,dot,v,sqNorm] at *
    nlinarith only [hdet]
  have ha : sqNorm a = 4-sqDist p q := by
    dsimp [a,sqNorm,sqDist] at *
    nlinarith only [hpUnit,hqUnit]
  by_contra! hfar
  have hnorm : sqNorm a ≤ (357/125 : ℝ) := by linarith only [ha,hfar]
  have hupper := hcs.trans (mul_le_mul_of_nonneg_right hnorm hv0)
  have hmargin : 0 < 1-(357/125 : ℝ)*u := by norm_num [u]
  have hlinear : 0 ≤ ((357/125 : ℝ)-2)*(u-v) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr hvu)
  have hpositive : 0 < (1+v-u)^2-(357/125 : ℝ)*v := by
    nlinarith only [hmargin,hlinear,sq_nonneg (u-v)]
  exact (not_lt_of_ge (hleftsq.trans hupper)) (sub_pos.mp hpositive)

def served (c : Point) (r : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range 89).filter (fun k => sqDist (point k) c ≤ r^2)

theorem served_card_le_eighteen (c : Point) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ sigma) : (served c r).card ≤ 18 := by
  classical
  have hsigma0 : 0 ≤ sigma := by norm_num [sigma,sigmaQ]
  have hrsq : r^2 ≤ sigma^2 := (sq_le_sq₀ hr0 hsigma0).2 hr
  apply cyclic_clique_card_le (N := 89) (K := 18) (by decide) (by decide)
  · intro i hi
    exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  · intro i hi j hj hij
    by_cases hclose : j-i < 18
    · exact Or.inl hclose
    · right
      by_contra! hother
      have hfar := ordinary_far_distance hij (by omega) (by omega)
      have hiDist := (Finset.mem_filter.mp hi).2
      have hjDist := (Finset.mem_filter.mp hj).2
      have hsame := CircleSampleCount.same_disk_distance hiDist hjDist
      norm_num [sigma,sigmaQ] at hrsq
      linarith

theorem origin_served_card_le_sixteen (c : Point) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ sigma) (hzero : sqDist (0,0) c ≤ r^2) :
    (served c r).card ≤ 16 := by
  classical
  have hsigma0 : 0 ≤ sigma := by norm_num [sigma,sigmaQ]
  have hrsq : r^2 ≤ sigma^2 := (sq_le_sq₀ hr0 hsigma0).2 hr
  have hc : sqNorm c ≤ sigma^2 := by
    simpa [sqDist,sqNorm] using hzero.trans hrsq
  apply cyclic_clique_card_le (N := 89) (K := 16) (by decide) (by decide)
  · intro i hi
    exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  · intro i hi j hj hij
    by_cases hclose : j-i < 16
    · exact Or.inl hclose
    · right
      by_contra! hother
      have hfar := origin_far_distance hij (by omega) (by omega)
      have hiDist := ((Finset.mem_filter.mp hi).2).trans hrsq
      have hjDist := ((Finset.mem_filter.mp hj).2).trans hrsq
      have hsmall := origin_pair_distance_lt (point_unit i) (point_unit j)
        hiDist hjDist hc
      linarith

/-- A genuine covering theorem for arbitrary centers, including centers
outside the unit disk and repeated centers. -/
theorem six_le_of_cover {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r ≤ sigma) : 6 ≤ n := by
  classical
  obtain ⟨origin,hOrigin⟩ := hc.2 (0,0) (by norm_num [inUnitDisk,sqDist])
  have hn0 : 0 < n := by have := origin.isLt; omega
  have hcover : Finset.univ.biUnion (fun i : Fin n => served (c i) r) =
      Finset.range 89 := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,_,hij⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_filter.mp hij).1
    · intro hj
      have hunit : inUnitDisk (point j) := (unitDisk_iff _).mpr (point_unit j).le
      obtain ⟨i,hi⟩ := hc.2 (point j) hunit
      exact Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hj,hi⟩⟩
  have hcard : 89 ≤ ∑ i : Fin n, (served (c i) r).card := by
    have h : (Finset.univ.biUnion (fun i : Fin n => served (c i) r)).card ≤
        ∑ i : Fin n, (served (c i) r).card := Finset.card_biUnion_le
    simpa [hcover] using h
  have hsmall := origin_served_card_le_sixteen (c origin) hc.1 hr hOrigin
  have hrest :
      (∑ i ∈ (Finset.univ : Finset (Fin n)).erase origin, (served (c i) r).card)
        ≤ 18*(n-1) := by
    calc
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)).erase origin, 18 :=
        Finset.sum_le_sum (fun i _ => served_card_le_eighteen (c i) hc.1 hr)
      _ = 18*(n-1) := by simp [Nat.mul_comm]
  have hsum : (∑ i : Fin n, (served (c i) r).card) =
      (∑ i ∈ (Finset.univ : Finset (Fin n)).erase origin, (served (c i) r).card) +
        (served (c origin) r).card := by
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ origin)).symm
  rw [hsum] at hcard
  omega

end
end DiskCovering.N20.Classification.CentralSix
