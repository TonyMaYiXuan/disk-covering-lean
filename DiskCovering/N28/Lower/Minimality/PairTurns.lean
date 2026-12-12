module

public import DiskCovering.N28.Lower.Minimality.Scalar

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.PairTurns
open Root (upperRadius upperRadiusQ)
open Classification.OwnerJensen Classification.OwnerConvexity Energy.SupportCapacity
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Radial.BoundaryCenterWinding
open scoped BigOperators
noncomputable section

/-- Move the two block means toward each other, preserving both multiplicities and
the same total turn. No differentiability or symmetry of the owner polygon is needed. -/
private theorem transfer {f : ℝ → ℝ} {D : Set ℝ} (hf : ConvexOn ℝ D f)
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D)
    (hs : 2*a+13*b=1) (hl : a ≤ 6/125) :
    2*f (6/125)+13*f (113/1625) ≤ 2*f a+13*f b := by
  have hab : a < b := by linarith
  have mix (u : ℝ) (hu : a ≤ u) (hv : u ≤ b) :
      (b-a)*f u ≤ (b-u)*f a+(u-a)*f b := by
    have den := sub_pos.mpr hab
    have H := hf.2 ha hb (div_nonneg (sub_nonneg.mpr hv) den.le)
      (div_nonneg (sub_nonneg.mpr hu) den.le)
      (show (b-u)/(b-a)+(u-a)/(b-a)=1 by field_simp [den.ne']; ring)
    simp only [smul_eq_mul] at H
    rw [show (b-u)/(b-a)*a+(u-a)/(b-a)*b=u by field_simp [den.ne']; ring] at H
    have H' := mul_le_mul_of_nonneg_left H den.le
    have cancel (v x : ℝ) : (b-a)*(v/(b-a)*x) = v*x := by
      field_simp [den.ne']
    rwa [mul_add, cancel, cancel] at H'
  have A := mix (6/125) hl (by linarith)
  have B := mix (113/1625) (by linarith) (by linarith)
  apply le_of_mul_le_mul_left (a:=(b-a)) _ (sub_pos.mpr hab)
  calc
    (b-a)*(2*f (6/125)+13*f (113/1625)) ≤
        2*((b-6/125)*f a+(6/125-a)*f b)+13*((b-113/1625)*f a+(113/1625-a)*f b) := by
      linarith only [A,B]
    _ = (b-a)*(2*f a+13*f b) := by linear_combination (f a-f b)*hs

private theorem subset_jensen {I : Type*} [Fintype I] (S : Finset I)
    (u : I → ℝ) (f : ℝ → ℝ) (D : Set ℝ) (hf : ConvexOn ℝ D f)
    (hu : ∀ i, u i ∈ D) (hS : 0 < S.card) :
    (∑ i ∈ S, u i)/(S.card:ℝ) ∈ D ∧
    (S.card:ℝ)*f ((∑ i ∈ S, u i)/(S.card:ℝ)) ≤ ∑ i ∈ S, f (u i) := by
  have h : 0 < (S.card:ℝ) := by exact_mod_cast hS
  let w : I → ℝ := fun _ => (S.card:ℝ)⁻¹
  have hpos (i : I) (_ : i ∈ S) : 0 ≤ w i := (inv_pos.mpr h).le
  have hw : ∑ i ∈ S, w i=1 := by simp [w,nsmul_eq_mul,h.ne']
  have hm := hf.1.sum_mem hpos hw (fun i _ => hu i)
  have H := hf.map_sum_le hpos hw (fun i _ => hu i)
  simp only [smul_eq_mul,w,← Finset.mul_sum] at H hm
  have eqn : (S.card:ℝ)⁻¹*(∑ i ∈ S, u i)=(∑ i ∈ S, u i)/(S.card:ℝ) := by ring
  rw [eqn] at hm H
  refine ⟨hm,?_⟩
  simpa only [← mul_assoc,mul_inv_cancel₀ h.ne',one_mul] using
    mul_le_mul_of_nonneg_left H h.le

/-- A short path of any two different owner-center steps is forbidden by the original 37-face budget. -/
theorem pair_lower {c : Fin 27 → Point} (C : BoundaryCycle c) (hn : NormalizedCover c upperRadius)
    (h15 : C.count=15) (i j : Fin C.count) (hij : i ≠ j) :
    12/125 < edgeTurn C i+edgeTurn C j := by
  classical
  let u := edgeTurn C
  let f := areaTerm upperRadius
  let S : Finset (Fin C.count) := {i,j}
  have h₂ : S.card=2 := by simp [S,hij]
  have hcard : Fintype.card (Fin C.count) = 15 := (Fintype.card_fin _).trans h15
  have h₁₃ : Sᶜ.card=13 := by rw [Finset.card_compl, hcard, h₂]
  have hu : 0 < upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hs : upperRadius ≤ 1/4 := by norm_num [upperRadius,upperRadiusQ]
  have h17 : 17*upperRadius^2 ≤ 1 := by norm_num [upperRadius,upperRadiusQ]
  have hhalf : upperRadius < 1/2 := by linarith
  have cv := area_convex hu h17 hs
  have hz := edge_domain C hn hu hhalf
  have A := subset_jensen S u f _ cv hz (by omega)
  have B := subset_jensen Sᶜ u f _ cv hz (by omega)
  rw [h₂] at A
  rw [h₁₃] at B
  push_cast at A B
  have split (v : Fin C.count → ℝ) :
      (∑ i ∈ S, v i)+(∑ i ∈ Sᶜ, v i) = ∑ i, v i :=
    Finset.sum_add_sum_compl S v
  have w : (∑ i ∈ S,u i)+(∑ i ∈ Sᶜ,u i)=1 :=
    (split u).trans (boundary_centers_turn_one C hn hhalf)
  have select : (∑ k ∈ S, u k)=edgeTurn C i+edgeTurn C j := by simp [S,u,hij]
  by_contra H
  have t := transfer cv A.1 B.1 (by linarith only [w])
    (by linarith only [select,le_of_not_gt H])
  have lower : 2*f (6/125)+13*f (113/1625) ≤ ∑ i, f (u i) := by
    rw [← split (fun i => f (u i))]
    exact t.trans (add_le_add A.2 B.2)
  have hfaces : (voronoiFaces c).card = 37 := by
    have hh := Geometry.Radial.BoundaryFaceOrientation.face_count C hn hhalf
    omega
  have hedge := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => edge_lower C hn hu h17 hs i)
  rw [←Finset.mul_sum] at hedge
  have ht := hedge.trans (Classification.FaceBudget.budget C hn hhalf)
  rw [hfaces] at ht
  have limit : (∑ i, f (u i)) ≤ 37*(3*Real.sqrt 3/2) := by
    apply le_of_mul_le_mul_left (a:=upperRadius^2) _ (sq_pos_of_pos hu)
    convert ht using 1
    push_cast
    ring
  have h0 := Classification.OwnerArea.gap_pair15_lo
  have h1 := Classification.OwnerArea.gap_pair15_hi
  rw [Classification.OwnerArea.gap_eq _ _ _ _ (by norm_num [upperRadiusQ])] at h0 h1
  norm_num only [Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_zero,one_mul,zero_mul,sub_zero] at h0 h1
  dsimp only [f,upperRadius] at lower limit
  linarith only [h0,h1,lower,limit]

end
end DiskCovering.N28.Lower.Minimality.PairTurns
