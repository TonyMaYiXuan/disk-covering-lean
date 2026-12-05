module

public import DiskCovering.N22.Lower.Residual.ActualRadialLines

@[expose] public section

namespace DiskCovering.N22.Classification

open scoped BigOperators
open Residual RectangleGate RadialBudgets
noncomputable section

theorem sum_oneIntercept {K : ℕ} (j : Fin K) (a b : ℝ) :
    (∑ i : Fin K,oneIntercept j a b i)=a+((K-1 : ℕ) : ℝ)*b := by
  classical
  have hrest : (∑ i ∈ Finset.univ.erase j,oneIntercept j a b i)=
      ((K-1 : ℕ) : ℝ)*b := by
    calc
      _ = ∑ _i ∈ Finset.univ.erase j,b := by
        apply Finset.sum_congr rfl
        intro i hi
        exact ite_eq_right (Finset.mem_erase.mp hi).1
      _ = _ := by simp
  have hsum := Finset.sum_erase_add Finset.univ (oneIntercept j a b) (Finset.mem_univ j)
  rw [hrest] at hsum
  have hj : oneIntercept j a b j=a := by simp [oneIntercept]
  rw [hj] at hsum
  exact hsum.symm.trans (add_comm _ _)

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def netWidth (j : Fin C.K) : ℝ :=
  ∑ i ∈ C.supportFiber j,signedAngle (C.edgeStart i) (C.edgeEnd i)/(2*Real.pi)

theorem one_le_sum_netWidth : 1≤∑ j : Fin C.K,C.netWidth j := by
  simp only [netWidth]
  rw [C.sum_supportFibers,← Finset.sum_div]
  apply (le_div_iff₀ (by positivity : 0<2*Real.pi)).2
  simpa [edgeStart,edgeEnd] using C.origin_angular_lower_explicit

theorem edge_net_le_endpoints (i : Fin C.cycle.length) :
    signedAngle (C.edgeStart i) (C.edgeEnd i)/(2*Real.pi)≤
      (C.endpointAngle (i,0)+C.endpointAngle (i,1))/2 := by
  have h := NetAngleTransport.two_step_disk_div_pi
    (by norm_num [U] : (0 : ℝ)≤U) (C.outside_witness_avoids_origin i)
    (C.outside_witness_rods i).1 (C.outside_witness_rods i).2.1
    (C.outside_witness_rods i).2.1
  have hz : signedAngle (C.edgeEnd i) (C.edgeEnd i)=0 := by
    have hc : cross (C.edgeEnd i) (C.edgeEnd i) = 0 := by
      unfold cross
      ring
    simp [signedAngle,hc]
  change (signedAngle (C.edgeStart i) (C.edgeEnd i)+signedAngle (C.edgeEnd i) (C.edgeEnd i))/
      (2*Real.pi) ≤ (VectorAngle.angle (C.outsideWitness i) (C.edgeStart i)/Real.pi+
        VectorAngle.angle (C.outsideWitness i) (C.edgeEnd i)/Real.pi)/2 at h
  rw [hz,add_zero] at h
  exact h

theorem netWidth_le_marked_endpoints (o : Fin C.cycle.length)
    (ho : C.cycle.vertex o=D.originSite) (j : Fin C.K) :
    C.netWidth j≤(C.ordinaryAngleSum o j+
      (C.originEndpoints o j).card*RectangleGate.H (C.arcPartition.usedArc j))/2 := by
  have hbound : C.netWidth j≤∑ i∈C.supportFiber j,
      (C.markedEndpointBound o j (i,0)+C.markedEndpointBound o j (i,1))/2 := by
    apply Finset.sum_le_sum
    intro i hi
    have h0 : (i,0)∈C.endpoints j := Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩
    have h1 : (i,1)∈C.endpoints j := Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩
    have hp (e : C.Endpoint) (he : e∈C.endpoints j) :
        C.endpointAngle e≤C.markedEndpointBound o j e := by
      by_cases h : C.endpointVertex e=o
      · simpa [markedEndpointBound,h] using C.endpoint_origin_angle o ho j e he h
      · simp [markedEndpointBound,h]
    have hh := C.edge_net_le_endpoints i
    have hh0 := hp (i,0) h0
    have hh1 := hp (i,1) h1
    linarith
  rw [← Finset.sum_div,← C.sum_endpoints,C.markedEndpointBound_sum] at hbound
  exact hbound

/-- The only N charge is the genuine net increment of the two consecutive
edges through the actual origin site.  Their intermediate angle cancels. -/
theorem same_owner_net_le (o : Fin C.cycle.length) (j : Fin C.K)
    (hm : C.multiplicity j=2) (hj : C.usedOwner j=C.nextOwner o)
    (hsame : C.previousOwner o=C.nextOwner o) :
    C.netWidth j≤C.ordinaryOwnerAngleSum o j/2 := by
  let O := D.center (D.boundary.owner (C.usedOwner j))
  let p := C.edgeStart (C.previous o)
  let q := C.edgeStart o
  let s := C.edgeEnd o
  have hprev : C.supportOwnerPoint (C.previous o)=O := by
    dsimp [supportOwnerPoint,O]
    rw [show (C.support (C.previous o)).owner=C.usedOwner j from hsame.trans hj.symm]
  have hnext : C.supportOwnerPoint o=O := by
    dsimp [supportOwnerPoint,O]
    rw [show (C.support o).owner=C.usedOwner j from hj.symm]
  have hp := C.edge_in_owner_disk (C.previous o)
  have hs := C.edge_in_owner_disk o
  rw [hprev] at hp
  rw [hnext] at hs
  have hq : sqDist q O≤(2*U)^2 := hs.1
  have h := NetAngleTransport.two_step_disk_div_pi
    (by norm_num [U] : (0 : ℝ)≤2*U) (D.owner_length_gt_two_U (C.usedOwner j)) hp.1 hq hs.2
  have hnet : C.netWidth j=(signedAngle p q+signedAngle q s)/(2*Real.pi) := by
    rw [netWidth,C.same_double_fiber_eq o j hm hj hsame]
    simp only [Finset.sum_insert,Finset.mem_singleton,C.previous_ne_self o,not_false_eq_true,
      Finset.sum_singleton]
    have he : C.edgeEnd (C.previous o)=q := by simp [edgeEnd,q,edgeStart,C.next_previous]
    rw [he]
    dsimp [p,q,s]
    ring
  have hang : C.ordinaryOwnerAngleSum o j=
      VectorAngle.angle O p/Real.pi+VectorAngle.angle O s/Real.pi := by
    rw [ordinaryOwnerAngleSum,C.ordinaryEndpoints_same_double o j hm hj hsame]
    simp [ownerEndpointAngle,endpointPoint,endpointVertex,p,s,O,edgeStart,edgeEnd]
  rw [hnet,hang]
  exact h

/-- This simultaneously closes D2 K8 and D4 K7 with a common marked
double owner.  All angular and radial inputs are actual-cover theorems. -/
theorem same_radial_impossible (f : RadialFamily) (hf : f=.d2 ∨ f=.same)
    (hB : D.B=if f=.d2 then 13 else 14)
    (hK : C.K=if f=.d2 then 8 else 7)
    (hk : C.cycle.length=C.K+1) (hfull : C.cycle.length=D.I)
    (o : Fin C.cycle.length) (ho : C.cycle.vertex o=D.originSite)
    (hsame : C.previousOwner o=C.nextOwner o) : False := by
  classical
  obtain ⟨j,hmj,hj,hT,hones⟩ := C.same_double_marked_roles hk o ho hsame
  have hl : C.usedOwner j=C.previousOwner o := hj.trans hsame.symm
  have hline (i : Fin C.K) : C.netWidth i+f.price*C.arcPartition.usedArc i+
      f.radialPrice*C.ownerResource f.paired o i≤
      oneIntercept j f.lensIntercept f.ordinaryIntercept i := by
    by_cases hij : i=j
    · subst i
      have hc := C.ordinaryEndpoints_card o j j j hl hj
      simp only [eq_self,ite_true,hmj] at hc
      have hcard : (C.ordinaryEndpoints o j).card=2 := by omega
      have hn := C.same_owner_net_le o j hmj hj hsame
      have hp := C.lens_angles_priced f hf o j hcard (by
        intro e he
        exact C.same_double_fiber_marked j hmj o ho hj hsame e.1
          (C.endpoint_owner (Finset.mem_filter.mp he).1))
      simp [oneIntercept]
      linarith
    · have hm := hones i hij
      have hc := C.ordinaryEndpoints_card o j j i hl hj
      simp only [ite_eq_right hij,hm] at hc
      have hcard : (C.ordinaryEndpoints o i).card=2 := by omega
      have horigin : (C.originEndpoints o i).card=0 := by
        simpa only [ite_eq_right hij,zero_add] using C.originEndpoints_card o j j i hl hj
      have hn := C.netWidth_le_marked_endpoints o ho i
      rw [horigin] at hn
      norm_num at hn
      have hp := C.ordinary_angles_priced f o i hcard
      simp only [oneIntercept,ite_eq_right hij]
      linarith
  let available : ℝ := if f=.d2 then 21/10-(originPaired : ℝ) else 1-(originSmall : ℝ)
  have hresource : available≤∑ j : Fin C.K,C.ownerResource f.paired o j := by
    rcases hf with rfl | rfl
    · exact C.paired_owner_resource hfull o
    · exact C.small_owner_resource hfull o
  apply exclude_radial_priced C.arcPartition C.netWidth
    (C.ownerResource f.paired o) (oneIntercept j f.lensIntercept f.ordinaryIntercept)
    f.price f.radialPrice available f.price_nonneg f.radialPrice_nonneg
    hline C.one_le_sum_netWidth hresource
  rw [sum_oneIntercept]
  rcases hf with rfl | rfl <;>
    norm_num [RadialFamily.price,RadialFamily.radialPrice,RadialFamily.lensIntercept,
      RadialFamily.ordinaryIntercept] at hB hK ⊢ <;>
    rw [hB,hK] <;>
    norm_num [available,arcCap,originPaired,originSmall]

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Classification
