module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapWindowSpan
public import DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice

@[expose] public section

/-! The scalar table receives the actual seven original charges.
The two taller ports share the actual missing shallow vertex, and the
two taller normal faces are incident to that same actual fan center. -/
namespace DiskCovering.N23.Lower.Residual.R2.SingleCapWindow
open Root (U)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {P : D.B15Ear} {F : SingleCapFrame P}
  {adjacent : Bool} (W : SingleCapWindow F adjacent)

theorem no_ports (he : F.rootMask=rootMask W.rev 0) (i : Fin 7) : ¬F.IsPort (W.index i) := by
  intro hi
  have h:=(W.isPort_role he i).mp hi
  have hempty : ports adjacent 0 = ∅ := rfl
  simp only [hempty,Finset.notMem_empty] at h

theorem normal_demand (he : F.rootMask=rootMask W.rev 0)
    {η : ℝ} (hη : η∈Set.Icc (0 : ℝ) (3/10)) :
    1≤(∑ i : Fin 7,pricedEnvelope .E U η (W.arc i))+2*η :=
  W.net_demand hη.1 _ (fun i=>F.normal_net hη _ (W.no_ports he i))

theorem mixed_demand (he : F.rootMask=rootMask W.rev 0)
    (hheight : DiskCovering.N23.Lower.Geometry.TallFanPhase.tall*U≤
      length (D.center (D.centralBoundary.vertex (F.rimIndex (focus W.rev))))) :
    1≤(∑ i : Fin 7,if i=1 ∨ i=2 then
      DiskCovering.N23.Lower.Geometry.TallFanPhase.mixedNormal DiskCovering.N23.Lower.Geometry.FourFanSingleCapData.tallPhase.intercept (W.arc i)
      else pricedEnvelope .E U (39/200) (W.arc i))+(39/100 : ℝ) := by
  let capacity : Fin 7→ℝ:=fun i=>if i=1 ∨ i=2 then
    DiskCovering.N23.Lower.Geometry.TallFanPhase.mixedNormal DiskCovering.N23.Lower.Geometry.FourFanSingleCapData.tallPhase.intercept (W.arc i)
    else pricedEnvelope .E U (39/200) (W.arc i)
  have hb (i : Fin 7) : W.value i-(39/200 : ℝ)*W.phase i≤capacity i := by
    by_cases hi : i=1 ∨ i=2
    · simp only [capacity,ite_eq_left hi]
      apply F.tall_normal_net _ (focus W.rev) (W.no_ports he i)
        (focus_incident adjacent W.rev i hi) hheight
      intro p hp
      have ht:=DiskCovering.N23.Lower.Geometry.FourFanSingleCapPrice.tallPhase_bound hp
      norm_num [DiskCovering.N23.Lower.Geometry.FourFanSingleCapData.tallPhase] at ht ⊢
      exact ht
    · simp only [capacity,ite_eq_right hi]
      exact F.normal_net (by norm_num : (39/200 : ℝ)∈Set.Icc (0 : ℝ) (3/10)) _ (W.no_ports he i)
  have h:=W.net_demand (by norm_num : (0 : ℝ)≤39/200) capacity hb
  norm_num only at h
  exact h

theorem port_ear_at_focus (he : F.rootMask=rootMask W.rev 2)
    (i : Fin 7) (p : PatchFace D F.star × Fin 2) (hp : F.chargeAt (W.index i)=.inr p) :
    earVertex D F.star p.1=D.centralBoundary.vertex (F.rimIndex (focus W.rev)) := by
  have hedge:=F.chargeAt_edge (W.index i)
  rw [hp] at hedge
  change portEdge D F.star F.shell p.1.val p.2=F.rimIndex (W.index i) at hedge
  have hs:=b15_all_patches_short D F.star P.boundary F.shell p.1
  have hend:=partner_rim_contains_ear D F.star p.1 _ (hs p.2)
  rw [hedge,F.rimIndex_next] at hend
  have hmissing (j : Fin 7)
      (hj : earVertex D F.star p.1=D.centralBoundary.vertex (F.rimIndex j)) : j=focus W.rev := by
    have hn:=earVertex_not_neighbor D F.star p.1
    rw [r1_origin_eq_centralRoot D F.star F.deep,hj] at hn
    have hm:=(F.rootMask_false j).mpr hn
    rw [he] at hm
    exact (missing_tip W.rev j).mp hm
  rcases hend with h | h
  · exact h.trans (congrArg (fun j=>D.centralBoundary.vertex (F.rimIndex j)) (hmissing _ h))
  · exact h.trans (congrArg (fun j=>D.centralBoundary.vertex (F.rimIndex j)) (hmissing _ h))

theorem tall_demand (he : F.rootMask=rootMask W.rev 2)
    {η : ℝ} (hη : η∈Set.Icc (0 : ℝ) (3/10))
    (hprice : η≤Real.pi*(8/125)/2)
    (hheight : DiskCovering.N23.Lower.Geometry.TallFanPhase.tall*U≤
      length (D.center (D.centralBoundary.vertex (F.rimIndex (focus W.rev))))) :
    1≤(∑ i : Fin 7,if i∈ports adjacent 2 then
      DiskCovering.N23.Lower.Geometry.TallFanPhase.tallPort (W.arc i)-η/4+5*η^2/(192*(8/125 : ℝ))
      else pricedEnvelope .E U η (W.arc i))+2*η := by
  apply W.net_demand hη.1
  intro i
  by_cases hi : i∈ports adjacent 2
  · rw [ite_eq_left hi]
    apply F.tall_port_net hprice _ ((W.isPort_role he i).mpr hi)
    intro p hp
    rw [W.port_ear_at_focus he i p hp]
    exact hheight
  · rw [ite_eq_right hi]
    exact F.normal_net hη _ (fun hp=>hi ((W.isPort_role he i).mp hp))

theorem shifted_normal_demand (he : F.rootMask=rootMask W.rev 0)
    {η η' : ℝ} (hη : η∈Set.Icc (0 : ℝ) (3/10))
    (hη' : η'∈Set.Icc (0 : ℝ) (3/10)) :
    1≤(∑ i : Fin 7,if i=2 then pricedEnvelope .E U η' (W.arc i)
      else pricedEnvelope .E U η (W.arc i))-(η-η')*W.phase 2+2*η := by
  let capacity : Fin 7→ℝ:=fun i=>if i=2 then
    pricedEnvelope .E U η' (W.arc i)-(η-η')*W.phase i
    else pricedEnvelope .E U η (W.arc i)
  have hb (i : Fin 7) : W.value i-η*W.phase i≤capacity i := by
    by_cases hi : i=2
    · simp only [capacity,ite_eq_left hi]
      have hn:=F.normal_net hη' _ (W.no_ports he i)
      change W.value i-η'*W.phase i≤pricedEnvelope .E U η' (W.arc i) at hn
      nlinarith only [hn]
    · simp only [capacity,ite_eq_right hi]
      exact F.normal_net hη _ (W.no_ports he i)
  have h:=W.net_demand hη.1 capacity hb
  have heq : (∑ i : Fin 7,capacity i)=
      (∑ i : Fin 7,if i=2 then pricedEnvelope .E U η' (W.arc i)
      else pricedEnvelope .E U η (W.arc i))-(η-η')*W.phase 2 := by
    norm_num [capacity,Fin.sum_univ_succ]
    ring
  rw [heq] at h
  exact h

end
end DiskCovering.N23.Lower.Residual.R2.SingleCapWindow
