module

public import DiskCovering.N24.Lower.B15.Rings.OriginalLedger

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.UniformPrice
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Circle Circle.CoreLabels Circle.CoreCatalogue DiskCovering.N24.Lower.B14

/-- Composition acts on all nine sites. Both factors fix the deep label. -/
def compose (a b : Action) : Action :=
  let n:=(sitePort a (sitePort b 0)).val
  ⟨n+(if (a.val<8) ↔ (b.val<8) then 0 else 8),by have :=(sitePort a (sitePort b 0)).isLt;split <;> omega⟩

theorem port_comp (a b : Action) (i : Fin 8) : sitePort (compose a b) i=sitePort a (sitePort b i) := by
  apply Fin.ext
  have av:=a.isLt
  have bv:=b.isLt
  have iv:=i.isLt
  by_cases x:a.val<8 <;> by_cases y:b.val<8 <;>
    simp only [compose,sitePort,x,y,Fin.val_zero,ite_true,ite_false,true_iff,false_iff,not_true_eq_false,
      Nat.add_zero,Nat.sub_zero] <;> split_ifs <;> omega

theorem act_comp (a b : Action) (v : Fin 9) : act (compose a b) v=act a (act b v) := by
  by_cases shell:v.val<8
  · let i:Fin 8:=⟨v.val,shell⟩
    have id : v=Fin.castAdd 1 i := Fin.ext rfl
    rw [id,site_act,site_act,site_act,port_comp]
  · simp [act,shell]

private theorem act_zero (v : Fin 9) : act 0 v=v := by
  by_cases hv:v.val<8
  · apply Fin.ext;simp [act,hv,Nat.mod_eq_of_lt hv]
  · simp [act,hv]

private theorem pattern_comp (g : Core) (a b : Action) :
    pattern g (compose a b)=(pattern g b).image (Finset.image (act a)) := by
  have action : act (compose a b) = act a ∘ act b := funext (act_comp a b)
  simp only [pattern, Finset.image_image, action, Function.comp_def]

theorem invariant (g : Core) (a b : Action) (pres : pattern g b=pattern g 0) :
    pattern g (compose a b)=pattern g a := by
  rw [pattern_comp,pres]
  simp only [pattern,Finset.image_image,Function.comp_def,act_zero]

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)

theorem ray_order (a b : Action) (i : Fin 8) :
    DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H (compose a b) i=DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H a (site8 b i) :=
  congrArg (Fin.cast H.shells.symm) (port_comp a b i)

theorem profile_comp (a b : Action) :
    DiskCovering.N24.Lower.B15.Rings.Wedges.profile D C H (compose a b)=number (moved b (DiskCovering.N24.Lower.B15.Rings.Wedges.counts D C H a)) (moved b (DiskCovering.N24.Lower.B15.Rings.Wedges.cuts D C H a)) := by
  apply congrArg₂ number <;> funext j
  · exact congrArg (DiskCovering.N24.Lower.B15.OuterSizes.steps D C) (ray_order D C H a b j)
  · exact congrArg (DiskCovering.N24.Lower.B15.OuterSizes.earCount D C H) (ray_order D C H a b j)

/-- Every strict scalar lookup is consumed on its original core, including
after any automorphism used by the finite profile classifier. -/
def Unpaid (g : Core) (a : Action) : Prop :=
  ∀ b : Action,pattern g b=pattern g 0 → ∀ c : ℕ,
    selection g (number (moved b (DiskCovering.N24.Lower.B15.Rings.Wedges.counts D C H a)) (moved b (DiskCovering.N24.Lower.B15.Rings.Wedges.cuts D C H a)))≠
      some ⟨number (moved b (DiskCovering.N24.Lower.B15.Rings.Wedges.counts D C H a)) (moved b (DiskCovering.N24.Lower.B15.Rings.Wedges.cuts D C H a)),some c⟩

theorem unpaid (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24)
    (L : Labels D C) (g : Core) (a : Action) (hit : (family D C L).image vertices=pattern g a) : Unpaid D C H g a := by
  intro b pres c paid
  rw [←profile_comp D C H a b] at paid
  obtain ⟨valid,neg⟩:=choice_sound _ _ _ paid
  exact DiskCovering.N24.Lower.B15.Rings.OriginalLedger.excluded D C H L (compose a b) hr hb hm g
    (hit.trans (invariant g a b pres).symm) c valid neg

end
end DiskCovering.N24.Lower.B15.Rings.UniformPrice
