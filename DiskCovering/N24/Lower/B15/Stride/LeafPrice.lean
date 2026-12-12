module

public import DiskCovering.N24.Lower.B15.Stride.MeanPrice
public import DiskCovering.N24.Lower.B15.Stride.PriceTerms
public import DiskCovering.N24.Lower.B15.Stride.Angular

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Stride.Cells DiskCovering.N24.Lower.B15.Rings DiskCovering.N24.Lower.B15.Stride.RadialCost
open scoped BigOperators
noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : DiskCovering.N24.Lower.B14.CentralGeometry D} {H : ActualLayer D C}
variable {hb : D.B=15} {a : DiskCovering.N24.Lower.B15.Circle.Action} {L : Circle.CoreLabels.Labels D C} {g : DiskCovering.N24.Lower.B15.Circle.Core} {c : Cell}

theorem leaf_excludes (F : Frame D C H hb a L g c) (V : Realizes (m c) (vertex c) F.phase)
    (paid : ∀ β : Fin (degree c)→Fin (m c),
      1<quadratic c (Angular.labels β) F.r-(∑ i,(price c i:ℝ)*F.s i)+(credit c (Angular.labels β):ℝ)) : False := by
  obtain ⟨x,nn,total,rep⟩:=V
  apply MeanPrice.excludes F x nn total (fun b p=>(co c (Angular.labels b) p:ℝ))
    (fun b i=>(gapSample c (Angular.labels b) i:ℝ)) (globalPrice c:ℝ) (fun i=>(nu c i:ℝ))
    (by exact_mod_cast (prices_nonneg c).1) (fun i=>by exact_mod_cast (prices_nonneg c).2.1 i)
  · intro p
    have e:=ends_lt c p
    have H:=Angular.mean_upper c F.phase x nn total rep p
    simpa only [MeanPrice.first,MeanPrice.last,pairIndex,ports,Nat.mod_eq_of_lt e.1,Nat.mod_eq_of_lt e.2] using H
  · intro i
    have mean:=Angular.mean_gap c F.phase x total rep i.val
    have eq : F.phase (i.val+1)-F.phase i.val=F.gap i := by
      rw [F.phase_eq,F.phase_eq,Rings.StrideGeometry.prefix_succ];ring
    exact mean.symm.trans eq
  · intro β
    have q:=paid β
    have expansion : quadratic c (Angular.labels β) F.r=
        ∑ p,MeanPrice.w c p*(F.r (MeanPrice.first c p)^2+F.r (MeanPrice.last c p)^2-
          2*(F.r (MeanPrice.first c p)*F.r (MeanPrice.last c p))*(co c (Angular.labels β) p:ℝ)) := by
      unfold quadratic
      apply Finset.sum_congr rfl
      intro p _
      unfold MeanPrice.w MeanPrice.first MeanPrice.last lft rgt RadialCost.weight
      push_cast
      ring
    rw [expansion] at q
    have cre : (credit c (Angular.labels β):ℝ)=
        (globalPrice c:ℝ)*(1-(15-(m c:ℝ))*Rings.StrideGeometry.arcMax)+∑ i,(nu c i:ℝ)*
          ((gapSample c (Angular.labels β) i:ℝ)-((steps c i.val-1:ℕ):ℝ)*Rings.StrideGeometry.arcMax) := by
      unfold credit
      push_cast
      norm_num [Rings.StrideGeometry.arcMax]
    rw [cre] at q
    simpa only [price,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using q

end
end DiskCovering.N24.Lower.B15.Stride
