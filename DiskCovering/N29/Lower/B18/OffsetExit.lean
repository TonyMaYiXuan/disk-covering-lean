module

public import DiskCovering.N29.Lower.B18.OffsetFull
public import DiskCovering.N29.Lower.B18.MarkedMass

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell shell_lower)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open Geometry.Radial (length_vsmul_nonneg)
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCircleMass Geometry.Circle.HarmonicCapTree
open scoped BigOperators Classical
noncomputable section

private theorem outer {t : ℝ} (lo : 351/100≤t) : fixedMass t≤(outerCap:ℝ) := by
  have ok := (Bool.and_eq_true_iff.mp checks_compiled).1
  have box {t : ℝ} (h : t∈Set.Icc (351/100:ℝ) (22/5)) : fixedMass t≤(outerCap:ℝ) :=
    row_sound ok (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using h)
  by_cases h : t≤22/5
  · exact box ⟨lo,h⟩
  apply le_trans _ (box (t:=22/5) ⟨by norm_num,le_rfl⟩)
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨l,r,w⟩ := prices.1 i
  exact mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.B18.Classification.Eighteen.beta_tail
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 l)
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 r)
    (le_of_not_ge h))
    (by exact_mod_cast w.le)

private theorem shell_fixed {t : ℝ} (lo : 151/100≤t) : fixedMass t≤(shellCap:ℝ) := by
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks_compiled).2).1
  by_cases h : t≤351/100
  · exact row_sound ok (by simpa only [Contains,Rat.cast_div,Rat.cast_ofNat] using And.intro lo h)
  exact (outer (le_of_not_ge h)).trans (by norm_num [outerCap,shellCap])

private theorem joint {C X : Point} (tlo : 151/100≤length C)
    (low : 7/20≤length X) (high : length X≤49/100) :
    fixedMass (length C)+paidCap (length C) (length (vsub C X)) (sqNorm X)≤(shellCap:ℝ) := by
  let t := length C
  let s := length (vsub C X)
  have a := length_vsub_triangle C X (0,0)
  have b := length_vsub_triangle C (0,0) X
  rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] at a
  rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,Geometry.Rod.TwoLayerBoundaryCount.length_zero_vsub] at b
  have dif : |t-s|≤length X := _root_.abs_le.mpr ⟨by dsimp [s,t]; linarith,by dsimp [s,t]; linarith⟩
  by_cases far : 2≤s
  · change fixedMass t+(lam:ℝ)*capMass _ _ t s _≤_
    rw [capMass_zero far,mul_zero,add_zero]; exact shell_fixed tlo
  have upper : t≤249/100 := by dsimp [s,t] at far ⊢; linarith
  have near : 102/100≤s ∧ s≤2 := by dsimp [s] at far ⊢; constructor <;> linarith
  have both := _root_.abs_le.mp dif
  have y0 : (7/20:ℝ)^2≤sqNorm X := by rw [←length_sq]; exact pow_le_pow_left₀ (by norm_num) low 2
  have y1 : sqNorm X≤(49/100:ℝ)^2 := by rw [←length_sq]; exact pow_le_pow_left₀ (length_nonneg _) high 2
  have yd : (t-s)^2≤sqNorm X := by
    rw [←length_sq]
    nlinarith only [mul_nonneg (show 0≤length X-(t-s) by linarith [both.2])
      (show 0≤length X+(t-s) by linarith [both.1])]
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks_compiled).2).2
  have tr : Contains radialDomain (length C) := by
    simpa only [Contains, radialDomain, Rat.cast_div, Rat.cast_ofNat] using And.intro tlo upper
  have sr : Contains distanceDomain (length (vsub C X)) := by
    simpa only [Contains, distanceDomain, Rat.cast_div, Rat.cast_ofNat] using near
  exact annular_sound ok tr sr y0 y1 yd (dif.trans high)

/-- The same 36 original priced circles and the same original neighbour
star contradict every eccentricity in the closed annulus [7/20,49/100]. -/
theorem deep_below {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {x : Fin n}
    (A : Autonomous d mark r D.labels Q) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (ten : (shell Q (positiveOwners d) D.labels.1).card=10)
    (eighteen : (positiveOwners d).card=18) (sub : neighbors D.labels.1 x⊆shell Q (positiveOwners d) D.labels.1)
    (inputs : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.coveredMass d r (shell Q (positiveOwners d) D.labels.1 ∪ positiveOwners d) (neighbors D.labels.1 x) x) :
    length (unitCenter d r x)<7/20 := by
  let S := shell Q (positiveOwners d) D.labels.1
  let O := positiveOwners d
  let N := neighbors D.labels.1 x
  let Z := unitCenter d r
  let X := Z x
  by_contra! low
  obtain ⟨high,raw,_,moving⟩ := inputs
  have hr := cover_radius_pos L.covering
  have one := physical_scale hr hu
  have tlo (i : Fin n) (hi : i∈S) : 151/100≤length (Z i) := by
    have h := shell_lower D L.covering W hi
    have z := div_le_div_of_nonneg_right h hr.le
    rw [show (1-3*r)/r=1/r-3 by field_simp [hr.ne']] at z
    dsimp [Z,unitCenter]
    rw [length_vsmul_nonneg _ _ (by positivity),one_div_mul_eq_div]; linarith
  have olo (i : Fin n) (hi : i∈O) : 351/100≤length (Z i) := by
    have h := unit_outer_min hr (W.positive_touch hi)
    dsimp [Z]; linarith
  let U (i : Fin n) := fixedMass (length (Z i))
  let M (i : Fin n) := paidCap (length (Z i)) (length (vsub (Z i) X)) (sqNorm X)
  have pay := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => mul_le_mul_of_nonneg_left
    (raw (radius k)
      (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 (prices.1 k).1)
      ((show (radius k:ℝ)≤451/100 by
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 (prices.1 k).2.1).trans one.le))
    (show 0≤(price k:ℝ) by exact_mod_cast (prices.1 k).2.2.le))
  simp only [←Finset.sum_mul,Finset.mul_sum] at pay
  rw [Finset.sum_comm] at pay
  change (∑ k,(price k:ℝ))*Real.pi≤∑ i∈S ∪ O,U i at pay
  have dis : Disjoint S O := Finset.disjoint_left.mpr (fun i hi => Finset.disjoint_left.mp A.nonowners (Finset.mem_filter.mp hi).1)
  rw [Finset.sum_union dis] at pay
  have mov := moving ((b:ℝ)/lam) ((c:ℝ)/lam) (by norm_num [c,lam])
    (by norm_num [densityMinimum,minimumPoint,min_def,max_def,c,b,lam])
  have mv := mul_le_mul_of_nonneg_left mov (show (0:ℝ)≤lam by norm_num [lam])
  rw [Finset.mul_sum] at mv
  change (lam:ℝ)*Real.pi≤∑ i∈N,M i at mv
  have split := Finset.sum_sdiff (f:=U) sub
  have med := Finset.sum_le_sum (s:=N) (fun i hi => joint (tlo i (sub hi)) low high)
  change (∑ i∈N,(U i+M i))≤∑ _i∈N,(shellCap:ℝ) at med
  have other := Finset.sum_le_sum (s:=S \ N) (fun i hi => shell_fixed (tlo i (Finset.mem_sdiff.mp hi).1))
  have out := Finset.sum_le_sum (s:=O) (fun i hi => outer (olo i hi))
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at med other out
  have counts := Finset.card_sdiff_add_card_eq_card sub
  change (S \ N).card+N.card=S.card at counts
  have nr : ((S \ N).card:ℝ)+(N.card:ℝ)=10 := by exact_mod_cast counts.trans ten
  have oe : (O.card:ℝ)=18 := by exact_mod_cast eighteen
  change (∑ i∈S \ N,U i)≤_ at other
  change (∑ i∈O,U i)≤_ at out
  change (∑ i∈S \ N,U i)+(∑ i∈N,U i)=∑ i∈S,U i at split
  have unity : (lam:ℝ)+(∑ i,(price i:ℝ))=1 := by exact_mod_cast prices.2
  have total := add_le_add mv pay
  rw [←add_mul,unity,one_mul] at total
  norm_num [outerCap,shellCap] at other out med
  linarith only [total,other,out,med,split,nr,oe,Real.pi_gt_d4]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset
