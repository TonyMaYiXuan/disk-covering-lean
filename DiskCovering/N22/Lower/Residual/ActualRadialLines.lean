module

public import DiskCovering.N22.Lower.OwnerLens
public import DiskCovering.N22.Lower.Residual.EndpointAllocation

@[expose] public section

namespace DiskCovering.N22.Classification

open scoped BigOperators
open Residual RectangleGate RadialBudgets
noncomputable section

inductive RadialFamily where
  | d2 | same | mixed | two
  deriving DecidableEq

namespace RadialFamily

def paired : RadialFamily → Bool | .d2 => true | _ => false
def price : RadialFamily → ℝ | .d2 => 12 | .same => 7/6 | .mixed => 2 | .two => 7/4
def radialPrice : RadialFamily → ℝ | .d2 => 3/20 | .same => 3/10 | .mixed => 1/5 | .two => 1/6
def mixing : RadialFamily → ℝ | .two => 1/5 | _ => 0
def ordinaryIntercept : RadialFamily → ℝ
  | .d2 => 21905641/20000000
  | .same => 1137749/5000000
  | .mixed => 28476747/100000000
  | .two => 3317149/12500000
def lensIntercept : RadialFamily → ℝ
  | .d2 => 12233261/20000000
  | .same => 24309243/100000000
  | _ => 0
def mixedIntercept : RadialFamily → ℝ
  | .mixed => 16079983/50000000
  | .two => 15477991/50000000
  | _ => 0

theorem price_nonneg (f : RadialFamily) : 0≤f.price := by cases f <;> norm_num [price]
theorem radialPrice_nonneg (f : RadialFamily) : 0≤f.radialPrice := by cases f <;> norm_num [radialPrice]

end RadialFamily

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem actual_endpoint_E_line (f : RadialFamily) (j : Fin C.K)
    (e : C.Endpoint) (he : e∈C.endpoints j) :
    C.endpointAngle e+f.price*C.arcPartition.usedArc j+
      f.radialPrice*C.endpointResource f.paired e≤f.ordinaryIntercept := by
  let g := C.ordinaryEndpointGeometry j e he
  have ha : C.arcPartition.usedArc j ∈ MarkedCalculus.physical U :=
    D.physical_capacity_domain (C.usedOwner j)
  have hd := C.normalizedRadius_lower (C.endpointVertex e)
  have heq := C.ordinaryEndpointGeometry_angle j e he
  cases f
  · have h := RadialGates.D2E.bound ha hd g
    simpa [g,Geometry.value,eCoeff,hCoeff,gCoeff,heq,RadialFamily.price,
      RadialFamily.radialPrice,RadialFamily.paired,RadialFamily.ordinaryIntercept,endpointResource] using h
  · have h := RadialGates.D4SameE.bound ha hd g
    simpa [g,Geometry.value,eCoeff,hCoeff,gCoeff,heq,RadialFamily.price,
      RadialFamily.radialPrice,RadialFamily.paired,RadialFamily.ordinaryIntercept,endpointResource] using h
  · have h := RadialGates.D4MixedE.bound ha hd g
    simpa [g,Geometry.value,eCoeff,hCoeff,gCoeff,heq,RadialFamily.price,
      RadialFamily.radialPrice,RadialFamily.paired,RadialFamily.ordinaryIntercept,endpointResource] using h
  · have h := RadialGates.D4TwoE.bound ha hd g
    simpa [g,Geometry.value,eCoeff,hCoeff,gCoeff,heq,RadialFamily.price,
      RadialFamily.radialPrice,RadialFamily.paired,RadialFamily.ordinaryIntercept,endpointResource] using h

theorem actual_endpoint_N_line (f : RadialFamily) (hf : f=.d2 ∨ f=.same)
    (j : Fin C.K) (e : C.Endpoint) (he : e∈C.endpoints j)
    (hmarked : D.originSite∈(C.support e.1).outside.val) :
    C.ownerEndpointAngle j e+f.price*C.arcPartition.usedArc j+
      f.radialPrice*C.endpointResource f.paired e≤f.lensIntercept := by
  let g := C.lensEndpointGeometry j e he hmarked
  have ha : C.arcPartition.usedArc j ∈ MarkedCalculus.physical U :=
    D.physical_capacity_domain (C.usedOwner j)
  have hd := C.normalizedRadius_lower (C.endpointVertex e)
  have heq := C.lensEndpointGeometry_angle j e he hmarked
  rcases hf with rfl | rfl
  · have h := RadialGates.D2N.bound ha hd g
    simpa [g,Geometry.value,eCoeff,hCoeff,gCoeff,heq,RadialFamily.price,
      RadialFamily.radialPrice,RadialFamily.paired,RadialFamily.lensIntercept,endpointResource] using h
  · have h := RadialGates.D4SameN.bound ha hd g
    simpa [g,Geometry.value,eCoeff,hCoeff,gCoeff,heq,RadialFamily.price,
      RadialFamily.radialPrice,RadialFamily.paired,RadialFamily.lensIntercept,endpointResource] using h

theorem actual_endpoint_J_line (j : Fin C.K) (e : C.Endpoint) (he : e∈C.endpoints j)
    (hT : ownerDistance (C.arcPartition.usedArc j)≤3) :
    (C.endpointAngle e+RectangleGate.H (C.arcPartition.usedArc j))/2+
      2*C.arcPartition.usedArc j+(1/10)*C.endpointResource false e≤15327367/100000000 := by
  let g := C.markedEndpointGeometry .markedSingle (Or.inl rfl) j e he hT
  have h := RadialGates.D4MixedJ.bound
    (D.physical_capacity_domain (C.usedOwner j)) (C.normalizedRadius_lower (C.endpointVertex e)) g
  have heq := C.markedEndpointGeometry_angle .markedSingle (Or.inl rfl) j e he hT
  simp only [Geometry.value,eCoeff,hCoeff,gCoeff] at h
  norm_num at h
  change (1/2)*g.angle+(1/2)*RectangleGate.H (C.arcPartition.usedArc j)+
    2*C.arcPartition.usedArc j+(1/10)*C.endpointResource false e≤15327367/100000000 at h
  change g.angle=C.endpointAngle e at heq
  rw [heq] at h
  linarith

theorem actual_endpoint_GM_line (f : RadialFamily) (hf : f=.mixed ∨ f=.two)
    (j : Fin C.K) (e : C.Endpoint) (he : e∈C.endpoints j)
    (hT : ownerDistance (C.arcPartition.usedArc j)≤3) :
    (3/2)*(1-f.mixing)*C.endpointAngle e+
      ((1-f.mixing)/2)*RectangleGate.H (C.arcPartition.usedArc j)+
      f.mixing*RectangleGate.G (C.arcPartition.usedArc j)+f.price*C.arcPartition.usedArc j+
      (3/2)*f.radialPrice*C.endpointResource false e≤f.mixedIntercept := by
  let g := C.markedEndpointGeometry .markedMixed (Or.inr rfl) j e he hT
  have ha : C.arcPartition.usedArc j ∈ MarkedCalculus.physical U :=
    D.physical_capacity_domain (C.usedOwner j)
  have hd := C.normalizedRadius_lower (C.endpointVertex e)
  have heq := C.markedEndpointGeometry_angle .markedMixed (Or.inr rfl) j e he hT
  rcases hf with rfl | rfl
  · have h := RadialGates.D4MixedGM.bound ha hd g
    simp only [Geometry.value,eCoeff,hCoeff,gCoeff] at h
    norm_num at h
    change g.angle=C.endpointAngle e at heq
    rw [heq] at h
    dsimp [RadialFamily.mixing,RadialFamily.price,RadialFamily.radialPrice,
      RadialFamily.mixedIntercept]
    change _≤16079983/50000000
    dsimp [endpointResource] at *
    nlinarith
  · have h := RadialGates.D4TwoGM.bound ha hd g
    simp only [Geometry.value,eCoeff,hCoeff,gCoeff] at h
    norm_num at h
    change g.angle=C.endpointAngle e at heq
    rw [heq] at h
    dsimp [RadialFamily.mixing,RadialFamily.price,RadialFamily.radialPrice,
      RadialFamily.mixedIntercept]
    dsimp [endpointResource] at *
    nlinarith

theorem ordinary_angles_priced (f : RadialFamily) (o : Fin C.cycle.length) (j : Fin C.K)
    (hcard : (C.ordinaryEndpoints o j).card=2) :
    C.ordinaryAngleSum o j/2+f.price*C.arcPartition.usedArc j+
      f.radialPrice*C.ownerResource f.paired o j≤f.ordinaryIntercept := by
  have h := Finset.sum_le_sum (s := C.ordinaryEndpoints o j) (fun e he =>
    C.actual_endpoint_E_line f j e (Finset.mem_filter.mp he).1)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,hcard] at h
  dsimp [ordinaryAngleSum,ownerResource]
  norm_num at h
  nlinarith

def ordinaryOwnerAngleSum (o : Fin C.cycle.length) (j : Fin C.K) : ℝ :=
  ∑ e ∈ C.ordinaryEndpoints o j,C.ownerEndpointAngle j e

theorem lens_angles_priced (f : RadialFamily) (hf : f=.d2 ∨ f=.same)
    (o : Fin C.cycle.length) (j : Fin C.K)
    (hcard : (C.ordinaryEndpoints o j).card=2)
    (hmarked : ∀ e∈C.ordinaryEndpoints o j,D.originSite∈(C.support e.1).outside.val) :
    C.ordinaryOwnerAngleSum o j/2+f.price*C.arcPartition.usedArc j+
      f.radialPrice*C.ownerResource f.paired o j≤f.lensIntercept := by
  have h := Finset.sum_le_sum (s := C.ordinaryEndpoints o j) (fun e he =>
    C.actual_endpoint_N_line f hf j e (Finset.mem_filter.mp he).1 (hmarked e he))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,hcard] at h
  dsimp [ordinaryOwnerAngleSum,ownerResource]
  norm_num at h
  nlinarith

theorem single_marked_angles_priced (o : Fin C.cycle.length) (j : Fin C.K)
    (hcard : (C.ordinaryEndpoints o j).card=1)
    (hT : ownerDistance (C.arcPartition.usedArc j)≤3) :
    (C.ordinaryAngleSum o j+RectangleGate.H (C.arcPartition.usedArc j))/2+
      2*C.arcPartition.usedArc j+(1/5)*C.ownerResource false o j≤15327367/100000000 := by
  have h := Finset.sum_le_sum (s := C.ordinaryEndpoints o j) (fun e he =>
    C.actual_endpoint_J_line j e (Finset.mem_filter.mp he).1 hT)
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,hcard] at h
  dsimp [ordinaryAngleSum,ownerResource]
  norm_num at h
  nlinarith

theorem mixed_marked_angles_priced (f : RadialFamily) (hf : f=.mixed ∨ f=.two)
    (o : Fin C.cycle.length) (j : Fin C.K)
    (hcard : (C.ordinaryEndpoints o j).card=3)
    (hT : ownerDistance (C.arcPartition.usedArc j)≤3) :
    f.mixing*RectangleGate.G (C.arcPartition.usedArc j)+
      (1-f.mixing)*(C.ordinaryAngleSum o j+RectangleGate.H (C.arcPartition.usedArc j))/2+
      f.price*C.arcPartition.usedArc j+f.radialPrice*C.ownerResource false o j≤f.mixedIntercept := by
  have h := Finset.sum_le_sum (s := C.ordinaryEndpoints o j) (fun e he =>
    C.actual_endpoint_GM_line f hf j e (Finset.mem_filter.mp he).1 hT)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,hcard] at h
  dsimp [ordinaryAngleSum,ownerResource]
  norm_num at h
  rcases hf with rfl | rfl <;>
    norm_num [RadialFamily.mixing,RadialFamily.price,RadialFamily.radialPrice,
      RadialFamily.mixedIntercept] at h ⊢ <;> nlinarith

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Classification
