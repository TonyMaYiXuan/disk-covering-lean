module

public import DiskCovering.N26.Lower.Candidate.RodProjections
public import DiskCovering.N26.Lower.Candidate.Hessian.Domain
meta import DiskCovering.N26.Lower.Candidate.RodProjections
meta import DiskCovering.N26.Lower.Candidate.Hessian.Domain

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Response
open scoped BigOperators
open DiskCovering.Exact.Interval
noncomputable section

def cyclicSegment (a j : Anchor) : Finset Anchor :=
  Finset.univ.filter fun i =>
    if a ≤ j then (a ≤ i ∧ i < j) else (a ≤ i ∨ i < j)

private theorem arc_counts : ∀ a j : Anchor,
    (cyclicSegment a j).card=(relative a j).val ∧
    (Finset.univ \ cyclicSegment a j).card=16-(relative a j).val := by native_decide

def PhysicalGaps (θ : Anchor → ℝ) : Prop :=
  ∃ β : ℝ, ∃ d : Anchor → ℝ, (∀ i, 0≤d i ∧ d i≤(cap:ℝ)) ∧ (∑ i, d i)=1 ∧
    ∀ j, θ j=β+2*Real.pi*(∑ i, if i<j then d i else 0)

theorem physical_lift {θ : Anchor → ℝ} (h : PhysicalGaps θ) : DiskCovering.N26.Lower.Candidate.Hessian.Lifted θ := by
  obtain ⟨β,d,hb,hs,hp⟩ := h
  exact DiskCovering.N26.Lower.Candidate.Hessian.lifted_of_gaps θ d β (fun i => by simpa [DiskCovering.N26.Lower.Candidate.Hessian.gapCap,cap] using (hb i).2) hs hp

def turnBetween (θ : Anchor → ℝ) (a j : Anchor) : ℝ :=
  θ j/(2*Real.pi)-θ a/(2*Real.pi)+(if j<a then 1 else 0)

theorem physical_cut {θ : Anchor → ℝ} (h : PhysicalGaps θ) (a j : Anchor) :
    DiskCovering.Exact.Interval.Contains (arc (relative a j)) (turnBetween θ a j) ∧
    Real.cos (θ j-θ a)=Real.cos (2*Real.pi*turnBetween θ a j) ∧
    Real.sin (θ j-θ a)=Real.sin (2*Real.pi*turnBetween θ a j) := by
  obtain ⟨β,d,hd,hsum,hθ⟩ := h
  let S := cyclicSegment a j
  let t := ∑ i ∈ S, d i
  have capSum (V : Finset Anchor) : (∑ i ∈ V, d i) ≤ (V.card:ℝ)*(cap:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ V, (cap:ℝ) := Finset.sum_le_sum fun i _ => (hd i).2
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
      (16 - ((relative a j).val : ℝ)) * (cap : ℝ) := by
    simpa only [Nat.cast_ofNat] using hr
  have lo : 1 - (16 - ((relative a j).val : ℝ)) * (cap : ℝ) ≤ t := by
    linarith only [hr', hrest]
  have ht : Contains (arc (relative a j)) t := by
    unfold Contains arc
    push_cast
    exact ⟨max_le ht0 lo,le_min ht1 hc⟩
  let seam : ℝ := if j<a then 1 else 0
  have term (i : Anchor) :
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

theorem physical_arcs {θ : Anchor → ℝ} (h : PhysicalGaps θ) : ArcDifferences θ :=
  fun a j => ⟨_,physical_cut h a j⟩

end
end DiskCovering.N26.Lower.Candidate.Response
