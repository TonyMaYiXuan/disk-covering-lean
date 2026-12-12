module

public import DiskCovering.N24.Lower.B15.Circle.RadialSound

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Circle.CoreLabels DiskCovering.N24.Lower.B15.Circle.CoreCatalogue DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchur B14.SupportCircle
open scoped BigOperators Classical
noncomputable section

theorem radial_impossible (m : RadiusPrice.Trial) (z : V → Point) (F : RadialFrame (RadiusPrice.required m) z)
    (hr : ∀ e,sqDist (z (rod (RadiusPrice.tag m) e).1) (z (rod (RadiusPrice.tag m) e).2)≤1) : False := by
  obtain ⟨ck,wf,mass⟩:=RadiusPrice.networkChecks m
  unfold RadiusPrice.checkNetwork at ck
  cases h : runIndices order (net (rod (RadiusPrice.tag m)) (RadiusPrice.mass m)) with
  | none => simp [h] at ck
  | some out =>
    simp only [h] at ck
    have he : out=net portPair (RadiusPrice.stiff m) :=
      funext (fun i=>funext (fun j=>(of_decide_eq_true ck) i j))
    have upper:=network_bound (rod (RadiusPrice.tag m)) (RadiusPrice.mass m) (RadiusPrice.stiff m) z
      (show (0:ℝ)≤1 by norm_num) hr wf mass h he
    have lower:=RadiusPrice.mean_lower m F
    have sum : ∑ p,(RadiusPrice.weight m p:ℝ)*sqDist (z (anchor (pair p).1)) (z (anchor (pair p).2))=
        (∑ p,(RadiusPrice.stiff m p:ℝ)*sqDist (z (anchor (pair p).1)) (z (anchor (pair p).2)))/(massScale:ℝ) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro p _
      dsimp [RadiusPrice.weight]
      push_cast
      ring
    rw [sum] at lower
    have bad:=(le_div_iff₀ (by norm_num [massScale] : (0:ℝ)<massScale)).mp lower
    norm_num [massScale] at upper bad
    linarith

/-- In the same labelled realization, eight further radius-price tests restrict the
actual guard count. Each test includes intact sharing of all original face witnesses. -/
theorem actual_priced_remaining {R : ℝ} (D : RadialStrictVoronoiCover 24 R)
    (C : DiskCovering.N24.Lower.B14.CentralGeometry D) (H : ActualLayer D C) (hR : R≤comparisonRadius)
    (hb : D.B=15) (hm : D.m=24) :
    ∃ (L : Labels D C) (i : Core) (a : Action),
      (family D C L).image vertices=pattern i a ∧ (∀ m : Model,model m≠i) ∧
      ∀ m : RadiusPrice.Trial,RadiusPrice.tag m=i → (used D C.rim).card<RadiusPrice.required m := by
  obtain ⟨L,i,a,hit,hc⟩:=actual_remaining D C H hR hb hm
  refine ⟨L,i,a,hit,hc,?_⟩
  intro m eq
  subst i
  by_contra! hk
  have hu:=D.rho_lt.le.trans hR
  obtain ⟨F,_,boundRods⟩:=forty_rods_by D C H L (RadiusPrice.tag m) a hit clip (clip_contract D.radius_nonneg hu)
  obtain ⟨fr⟩:=radial_frame D C H L a hu hb F (RadiusPrice.required m) hk
  exact radial_impossible m (positionBy D C H L a clip F) fr boundRods

end
end DiskCovering.N24.Lower.B15.Circle
