module

public import DiskCovering.N30.Lower.Classification.OwnerAreaBudget
meta import DiskCovering.N30.Lower.Classification.OwnerAreaBudget
public import DiskCovering.N30.Lower.Classification.DegreeTable
meta import DiskCovering.N30.Lower.Classification.DegreeTable

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.StarDegreeBudget
open Root (upperRadius)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open B16.StarFaceGeometry B16.TwoFiveStars B16.StarAngleSupport DiskCovering.N30.Lower.Classification.OwnerAreaBudget
open Geometry.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section

/-- Price a single whole interior link, retaining the common angle sum. -/
theorem star_price {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {z : Fin D.m} (hz : z ∉ unitBoundaryCells D.center) {p a : ℚ}
    (h : check (-p) a 19 0 (13/4)=true) :
    ((Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card : ℝ)*(maximumArea-(a:ℝ)) -
      (p:ℝ)*(2*Real.pi) ≤ ∑ f ∈ star D.center z, tax D.rho f := by
  let S := B16.StarFaceGeometry.star D.center z
  have H : ∑ f ∈ S, (area f D.rho - (p:ℝ)*angleAt z f) ≤ ∑ _f ∈ S, (a:ℝ) := by
    apply Finset.sum_le_sum
    intro f hf
    have hm := (mem_star f z).mp hf
    have Hx := angle_domain hm
    have hx : ((0:ℚ):ℝ) ≤ angleAt z f ∧ angleAt z f ≤ ((13/4:ℚ):ℝ) := by
      norm_num
      exact ⟨Hx.1,by linarith [Hx.2,Real.pi_lt_d2]⟩
    have hs := check_sound 19 h hx
    rw [Rat.cast_neg] at hs
    linarith only [face_bound D.normalizedCover (positive_radius D) f hm,hs]
  have hsum := all_angles D.normalizedCover hz (Finset.Subset.refl S)
  have hc : S.card=(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card := star_card D.normalizedCover hz
  change _ ≤ ∑ f ∈ S, tax D.rho f
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,hsum,Finset.sum_const,nsmul_eq_mul,hc] at H
  simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc]
  linarith only [H]

/-- Degree bounds for every actual interior vertex of the remaining diagrams.
The outside faces may include arbitrary ears. -/
theorem physical {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho<upperRadius)
    (h : (D.m=29 ∧ 16≤D.B ∧ D.B≤18) ∨ (D.m=30 ∧ 15≤D.B ∧ D.B≤19))
    {z : Fin D.m} (hz : z ∉ unitBoundaryCells D.center) :
    (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card < cutoff D.m D.B := by
  have hbounds : 15≤D.B ∧ D.B≤19 := by rcases h with H|H <;> omega
  let k := cutoff D.m D.B
  let e := row k
  have hk : 10≤k ∧ k≤13 := by unfold k cutoff; split_ifs <;> decide
  let idx : Fin 4 := ⟨k-10,by omega⟩
  have hcheck : check (-e.p) e.a 19 0 (13/4)=true := by
    simpa only [idx,show 10+(k-10)=k by omega,e] using all_angles_checked idx
  have hn : enough D.m D.B=true := by
    rcases h with ⟨hm,h1,h2⟩ | ⟨hm,h1,h2⟩
    · let i : Fin 3 := ⟨D.B-16,by omega⟩
      simpa only [hm,i,show 16+(D.B-16)=D.B by omega] using all_cases_checked.1 i
    · let i : Fin 5 := ⟨D.B-15,by omega⟩
      simpa only [hm,i,show 15+(D.B-15)=D.B by omega] using all_cases_checked.2 i
  change decide (e.k=k ∧ 0≤e.p ∧ e.a<1299038/1000000 ∧ _) = true at hn
  obtain ⟨he,hp,ha,hcost⟩ := of_decide_eq_true hn
  have HC : (deficitCap D.m D.B : ℝ) <
      (e.k:ℝ)*(1299038/1000000-(e.a:ℝ))-(e.p:ℝ)*(2*(3141593/1000000)) := by
    have lifted := (Rat.cast_lt (K := ℝ)).2 hcost
    push_cast at lifted
    norm_num at lifted ⊢
    exact lifted
  have ha' : (e.a:ℝ) < 1299038/1000000 := by
    have lifted := (Rat.cast_lt (K := ℝ)).2 ha
    norm_num at lifted ⊢
    exact lifted
  have hπ := mul_le_mul_of_nonneg_left (show 2*Real.pi ≤ 2*(3141593/1000000 : ℝ) by
    linarith only [Real.pi_lt_d6]) (Rat.cast_nonneg.mpr hp)
  let d := (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card
  change d<k
  by_contra! bad
  have hkd : (e.k:ℝ)≤(d:ℝ) := by rw [he]; exact_mod_cast bad
  have H₁ := mul_le_mul_of_nonneg_right hkd (sub_nonneg.mpr ha'.le)
  have H₂ := mul_le_mul_of_nonneg_left maximum_lower.le (Nat.cast_nonneg d)
  have H₃ := (star_price D hz hcheck).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (star D.center z))
      (fun f _ _ => tax_nonneg D.normalizedCover (positive_radius D) f))
  change (d:ℝ)*(maximumArea-(e.a:ℝ))-(e.p:ℝ)*(2*Real.pi) ≤ _ at H₃
  linarith only [HC,hπ,H₁,H₂,H₃,deficit_budget D rfl hbounds.1 hbounds.2 hU]

end
end DiskCovering.N30.Lower.Classification.StarDegreeBudget
