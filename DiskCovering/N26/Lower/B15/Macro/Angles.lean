module

public import DiskCovering.N26.Lower.B15.Macro.Model
public import DiskCovering.N26.Lower.Classification.CompetitorAngles
meta import DiskCovering.N26.Lower.B15.Macro.Model
meta import DiskCovering.N26.Lower.Classification.CompetitorAngles

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro.Angles
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Exact.Interval
open scoped BigOperators
noncomputable section

def relative (a j : Pin) : Pin := ⟨(j.val+15-a.val)%15,by omega⟩

def arc (k : Pin) : Bounds :=
  ⟨max 0 (1-(15-(k.val:ℚ))*Candidate.Response.cap),min 1 ((k.val:ℚ)*Candidate.Response.cap)⟩

def cyclicSegment (a j : Pin) : Finset Pin :=
  Finset.univ.filter fun i =>
    if a ≤ j then (a ≤ i ∧ i < j) else (a ≤ i ∨ i < j)

private theorem arc_counts : ∀ a j : Pin,
    (cyclicSegment a j).card=(relative a j).val ∧
    (Finset.univ \ cyclicSegment a j).card=15-(relative a j).val := by native_decide

def PhysicalGaps (θ : Pin → ℝ) : Prop :=
  ∃ β : ℝ, ∃ d : Pin → ℝ, (∀ i, 0≤d i ∧ d i≤(Candidate.Response.cap:ℝ)) ∧ (∑ i, d i)=1 ∧
    ∀ j, θ j=β+2*Real.pi*(∑ i, if i<j then d i else 0)

def turnBetween (θ : Pin → ℝ) (a j : Pin) : ℝ :=
  θ j/(2*Real.pi)-θ a/(2*Real.pi)+(if j<a then 1 else 0)

theorem physical_cut {θ : Pin → ℝ} (h : PhysicalGaps θ) (a j : Pin) :
    DiskCovering.Exact.Interval.Contains (arc (relative a j)) (turnBetween θ a j) ∧
    Real.cos (θ j-θ a)=Real.cos (2*Real.pi*turnBetween θ a j) ∧
    Real.sin (θ j-θ a)=Real.sin (2*Real.pi*turnBetween θ a j) := by
  obtain ⟨β,d,hd,hsum,hθ⟩ := h
  let S := cyclicSegment a j
  let t := ∑ i ∈ S, d i
  have capSum (V : Finset Pin) : (∑ i ∈ V, d i) ≤ (V.card:ℝ)*(Candidate.Response.cap:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ V, (Candidate.Response.cap:ℝ) := Finset.sum_le_sum fun i _ => (hd i).2
      _ = _ := by simp
  have ht0 : 0≤t := Finset.sum_nonneg fun i _ => (hd i).1
  have hrest : (∑ i ∈ Finset.univ \ S, d i)+t=1 :=
    (Finset.sum_sdiff (Finset.subset_univ S)).trans hsum
  have ht1 : t≤1 := by linarith [Finset.sum_nonneg (s:=Finset.univ \ S) (f:=d) (fun i _ => (hd i).1)]
  have hc := capSum S
  have hr := capSum (Finset.univ \ S)
  have hcard := arc_counts a j
  change S.card=_ ∧ (Finset.univ \ S).card=_ at hcard
  rw [hcard.1] at hc
  rw [hcard.2,Nat.cast_sub (relative a j).isLt.le] at hr
  have hr' : (∑ i ∈ Finset.univ \ S, d i) ≤
      (15 - ((relative a j).val : ℝ)) * (Candidate.Response.cap : ℝ) := by
    simpa only [Nat.cast_ofNat] using hr
  have lo : 1 - (15 - ((relative a j).val : ℝ)) * (Candidate.Response.cap : ℝ) ≤ t := by
    linarith only [hr', hrest]
  have ht : Contains (arc (relative a j)) t := by
    unfold Contains arc
    push_cast
    exact ⟨max_le ht0 lo,le_min ht1 hc⟩
  let seam : ℝ := if j<a then 1 else 0
  have term (i : Pin) :
      (if i∈S then d i else 0) =
        (if i<j then d i else 0) - (if i<a then d i else 0) + seam*d i := by
    by_cases h0 : a ≤ j
    · have hs := not_lt_of_ge h0
      by_cases h1 : i < a
      · have h2 := lt_of_lt_of_le h1 h0
        simp [S,cyclicSegment,seam,h0,hs,h1,h2]
      · by_cases h2 : i < j <;> simp [S,cyclicSegment,seam,h0,hs,h1,h2]
    · have hs := lt_of_not_ge h0
      by_cases h2 : i < j
      · have h1 := lt_trans h2 hs
        simp [S,cyclicSegment,seam,h0,hs,h1,h2]
      · by_cases h1 : i < a <;> simp [S,cyclicSegment,seam,h0,hs,h1,h2]
  have prefixSum : t = (∑ i, if i<j then d i else 0) - (∑ i, if i<a then d i else 0)+seam := by
    change (∑ i ∈ S, d i)=_
    calc
      _ = ∑ i, if i∈S then d i else 0 := by simp
      _ = _ := by simp_rw [term]; rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hsum,mul_one]
  have hangle : θ j-θ a=2*Real.pi*t-2*Real.pi*seam := by
    rw [hθ j,hθ a,prefixSum]
    ring
  have teq : turnBetween θ a j=t := by
    dsimp only [turnBetween]
    change θ j/(2*Real.pi)-θ a/(2*Real.pi)+seam=t
    field_simp [Real.pi_ne_zero]
    nlinarith only [hangle]
  rw [teq]
  refine ⟨ht,?_,?_⟩ <;> rw [hangle] <;> by_cases hh : j<a <;>
    simp [seam,hh,Real.sin_sub,Real.cos_sub,Real.sin_two_pi,Real.cos_two_pi]

private def prefixGap (d : Pin → ℝ) (k : ℕ) : ℝ := ∑ i, if i.val<k then d i else 0

private theorem prefix_succ (d : Pin → ℝ) (i : Pin) :
    prefixGap d (i.val+1) = prefixGap d i.val + d i := by
  have term (a : Pin) : (if a.val < i.val+1 then d a else 0) =
      (if a.val < i.val then d a else 0) + (if a=i then d a else 0) := by
    by_cases h : a=i
    · simp [h]
    · have hn : a.val≠i.val := fun e => h (Fin.ext e)
      by_cases ht : a.val < i.val
      · simp [ht,h,show a.val < i.val+1 by omega]
      · simp [ht,h,show ¬a.val < i.val+1 by omega]
  unfold prefixGap
  simp_rw [term]
  simp [Finset.sum_add_distrib]

theorem lift_gaps (p : Pin → Point) (d : Pin → ℝ) (b : ℝ)
    (start : p 0 = boundaryPoint b)
    (step : ∀ i, p (finRotate 15 i) = rotatePoint (d i) (p i))
    (range : ∀ i, 0≤d i ∧ d i≤(Candidate.Response.cap:ℝ)) (sum : ∑ i,d i=1) :
    ∃ η : Pin → ℝ, PhysicalGaps η ∧ ∀ j, p j=unitAt (η j) := by
  let η : Pin → ℝ := fun j => 2*Real.pi*(b+prefixGap d j.val)
  refine ⟨η,⟨2*Real.pi*b,d,range,sum,fun j => by
    have atoms : (∑ i, if i.val < j.val then d i else 0) = (∑ i, if i < j then d i else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rfl
    dsimp only [η,prefixGap]
    rw [atoms]
    ring⟩,?_⟩
  have go (k : ℕ) (hk : k<15) : p ⟨k,hk⟩ = boundaryPoint (b+prefixGap d k) := by
    induction k with
    | zero => simpa [prefixGap] using start
    | succ k ih =>
      let i : Pin := ⟨k,by omega⟩
      have hn : finRotate 15 i = ⟨k+1,hk⟩ := by
        apply Fin.ext
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Nat.mod_eq_of_lt hk]
      rw [← hn,step,show p i = _ from ih (by omega),rotatePoint_boundaryPoint,
        show k+1=i.val+1 from rfl,prefix_succ]
      congr 1
      ring
  exact fun j => go j.val j.isLt

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}

theorem ordered_switches (a : Pin ≃ Fin D.B) (forward : ∀ i, a (finRotate 15 i)=D.boundary.next (a i))
    (cap : R≤workingUpper) :
    ∃ θ, PhysicalGaps θ ∧ ∀ i, D.boundary.switch (a i)=unitAt (θ i) := by
  let d : Pin → ℝ := fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (a (finRotate 15 i))
  have hs : ∑ i,d i=1 := (Equiv.sum_comp (finRotate 15) (fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (a i))).trans
    ((a.sum_comp (Energy.Analytic.RadialStrictVoronoiCover.arc D)).trans (Energy.Analytic.RadialStrictVoronoiCover.arc_sum D))
  apply lift_gaps (fun i => D.boundary.switch (a i)) d (D.boundary.turns (a 0).succ) rfl _ _ hs
  · intro i
    change D.boundary.switch (a (finRotate 15 i)) =
      rotatePoint ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (a (finRotate 15 i))) (D.boundary.switch (a i))
    rw [D.boundary.switch_eq_next_start (a i),←forward i,rotatePoint_boundaryPoint]
    unfold DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch Energy.Analytic.RadialStrictVoronoiCover.arc
    congr 1
    ring
  · exact fun i => ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le,Classification.CandidateMap.physical_step_bound D cap _⟩

theorem ordered {s : Pattern} (T : Realization D s) (cap : R≤workingUpper) :
    ∃ θ, PhysicalGaps θ ∧ ∀ i, pinPoint T i=unitAt (θ i) :=
  ordered_switches T.arc T.forward cap

end
end DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro.Angles
