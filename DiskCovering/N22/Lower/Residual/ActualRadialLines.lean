module

public import DiskCovering.N22.Lower.Residual.OwnerLens
public import DiskCovering.N22.Lower.Residual.EndpointAllocation

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.Classification
open DiskCovering.N22.Lower.Classification (StrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open Compact.RectangleGate DiskCovering.N22.Lower.Residual.RadialBudgets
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
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ActualAngularCycle (K arcPartition normalizedRadius_lower usedOwner)
open DiskCovering.N22.Lower.Classification.StrictVoronoiCover (ActualAngularCycle originSite physical_capacity_domain)

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem actual_endpoint_E_line (f : RadialFamily) (j : Fin C.K)
    (e : (Endpoint C)) (he : e∈(endpoints C) j) :
    (endpointAngle C) e+f.price*C.arcPartition.usedArc j+
      f.radialPrice*(endpointResource C) f.paired e≤f.ordinaryIntercept := by
  let g := (ordinaryEndpointGeometry C) j e he
  have ha : C.arcPartition.usedArc j ∈ DiskCovering.N22.Lower.Residual.MarkedCalculus.physical U :=
    D.physical_capacity_domain (C.usedOwner j)
  have hd := C.normalizedRadius_lower ((endpointVertex C) e)
  have heq := (ordinaryEndpointGeometry_angle C) j e he
  cases f
  · have h := RadialGates.D2E.bound ha hd g
    simpa [g,Compact.RectangleGate.Geometry.value,eCoeff,hCoeff,gCoeff,heq,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,
      DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.paired,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.ordinaryIntercept,endpointResource] using h
  · have h := RadialGates.D4SameE.bound ha hd g
    simpa [g,Compact.RectangleGate.Geometry.value,eCoeff,hCoeff,gCoeff,heq,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,
      DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.paired,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.ordinaryIntercept,endpointResource] using h
  · have h := RadialGates.D4MixedE.bound ha hd g
    simpa [g,Compact.RectangleGate.Geometry.value,eCoeff,hCoeff,gCoeff,heq,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,
      DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.paired,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.ordinaryIntercept,endpointResource] using h
  · have h := RadialGates.D4TwoE.bound ha hd g
    simpa [g,Compact.RectangleGate.Geometry.value,eCoeff,hCoeff,gCoeff,heq,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,
      DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.paired,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.ordinaryIntercept,endpointResource] using h

theorem actual_endpoint_N_line (f : RadialFamily) (hf : f=.d2 ∨ f=.same)
    (j : Fin C.K) (e : (Endpoint C)) (he : e∈(endpoints C) j)
    (hmarked : D.originSite∈(C.support e.1).outside.val) :
    (ownerEndpointAngle C) j e+f.price*C.arcPartition.usedArc j+
      f.radialPrice*(endpointResource C) f.paired e≤f.lensIntercept := by
  let g := (lensEndpointGeometry C) j e he hmarked
  have ha : C.arcPartition.usedArc j ∈ DiskCovering.N22.Lower.Residual.MarkedCalculus.physical U :=
    D.physical_capacity_domain (C.usedOwner j)
  have hd := C.normalizedRadius_lower ((endpointVertex C) e)
  have heq := (lensEndpointGeometry_angle C) j e he hmarked
  rcases hf with rfl | rfl
  · have h := RadialGates.D2N.bound ha hd g
    simpa [g,Compact.RectangleGate.Geometry.value,eCoeff,hCoeff,gCoeff,heq,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,
      DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.paired,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.lensIntercept,endpointResource] using h
  · have h := RadialGates.D4SameN.bound ha hd g
    simpa [g,Compact.RectangleGate.Geometry.value,eCoeff,hCoeff,gCoeff,heq,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,
      DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.paired,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.lensIntercept,endpointResource] using h

theorem actual_endpoint_J_line (j : Fin C.K) (e : (Endpoint C)) (he : e∈(endpoints C) j)
    (hT : ownerDistance (C.arcPartition.usedArc j)≤3) :
    ((endpointAngle C) e+Compact.RectangleGate.H (C.arcPartition.usedArc j))/2+
      2*C.arcPartition.usedArc j+(1/10)*(endpointResource C) false e≤15327367/100000000 := by
  let g := (markedEndpointGeometry C) .markedSingle (Or.inl rfl) j e he hT
  have h := RadialGates.D4MixedJ.bound
    (D.physical_capacity_domain (C.usedOwner j)) (C.normalizedRadius_lower ((endpointVertex C) e)) g
  have heq := (markedEndpointGeometry_angle C) .markedSingle (Or.inl rfl) j e he hT
  simp only [Compact.RectangleGate.Geometry.value,eCoeff,hCoeff,gCoeff] at h
  norm_num at h
  change (1/2)*g.angle+(1/2)*Compact.RectangleGate.H (C.arcPartition.usedArc j)+
    2*C.arcPartition.usedArc j+(1/10)*(endpointResource C) false e≤15327367/100000000 at h
  change g.angle=(endpointAngle C) e at heq
  rw [heq] at h
  linarith

theorem actual_endpoint_GM_line (f : RadialFamily) (hf : f=.mixed ∨ f=.two)
    (j : Fin C.K) (e : (Endpoint C)) (he : e∈(endpoints C) j)
    (hT : ownerDistance (C.arcPartition.usedArc j)≤3) :
    (3/2)*(1-f.mixing)*(endpointAngle C) e+
      ((1-f.mixing)/2)*Compact.RectangleGate.H (C.arcPartition.usedArc j)+
      f.mixing*Compact.RectangleGate.G (C.arcPartition.usedArc j)+f.price*C.arcPartition.usedArc j+
      (3/2)*f.radialPrice*(endpointResource C) false e≤f.mixedIntercept := by
  let g := (markedEndpointGeometry C) .markedMixed (Or.inr rfl) j e he hT
  have ha : C.arcPartition.usedArc j ∈ DiskCovering.N22.Lower.Residual.MarkedCalculus.physical U :=
    D.physical_capacity_domain (C.usedOwner j)
  have hd := C.normalizedRadius_lower ((endpointVertex C) e)
  have heq := (markedEndpointGeometry_angle C) .markedMixed (Or.inr rfl) j e he hT
  rcases hf with rfl | rfl
  · have h := RadialGates.D4MixedGM.bound ha hd g
    simp only [Compact.RectangleGate.Geometry.value,eCoeff,hCoeff,gCoeff] at h
    norm_num at h
    change g.angle=(endpointAngle C) e at heq
    rw [heq] at h
    dsimp [DiskCovering.N22.Lower.Residual.Classification.RadialFamily.mixing,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,
      DiskCovering.N22.Lower.Residual.Classification.RadialFamily.mixedIntercept]
    change _≤16079983/50000000
    dsimp [endpointResource] at *
    nlinarith
  · have h := RadialGates.D4TwoGM.bound ha hd g
    simp only [Compact.RectangleGate.Geometry.value,eCoeff,hCoeff,gCoeff] at h
    norm_num at h
    change g.angle=(endpointAngle C) e at heq
    rw [heq] at h
    dsimp [DiskCovering.N22.Lower.Residual.Classification.RadialFamily.mixing,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,
      DiskCovering.N22.Lower.Residual.Classification.RadialFamily.mixedIntercept]
    dsimp [endpointResource] at *
    nlinarith

theorem ordinary_angles_priced (f : RadialFamily) (o : Fin C.cycle.length) (j : Fin C.K)
    (hcard : ((ordinaryEndpoints C) o j).card=2) :
    (ordinaryAngleSum C) o j/2+f.price*C.arcPartition.usedArc j+
      f.radialPrice*(ownerResource C) f.paired o j≤f.ordinaryIntercept := by
  have h := Finset.sum_le_sum (s := (ordinaryEndpoints C) o j) (fun e he =>
    (actual_endpoint_E_line C) f j e (Finset.mem_filter.mp he).1)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,hcard] at h
  dsimp [ordinaryAngleSum,ownerResource]
  norm_num at h
  nlinarith

def ordinaryOwnerAngleSum (o : Fin C.cycle.length) (j : Fin C.K) : ℝ :=
  ∑ e ∈ (ordinaryEndpoints C) o j,(ownerEndpointAngle C) j e

theorem lens_angles_priced (f : RadialFamily) (hf : f=.d2 ∨ f=.same)
    (o : Fin C.cycle.length) (j : Fin C.K)
    (hcard : ((ordinaryEndpoints C) o j).card=2)
    (hmarked : ∀ e∈(ordinaryEndpoints C) o j,D.originSite∈(C.support e.1).outside.val) :
    (ordinaryOwnerAngleSum C) o j/2+f.price*C.arcPartition.usedArc j+
      f.radialPrice*(ownerResource C) f.paired o j≤f.lensIntercept := by
  have h := Finset.sum_le_sum (s := (ordinaryEndpoints C) o j) (fun e he =>
    (actual_endpoint_N_line C) f hf j e (Finset.mem_filter.mp he).1 (hmarked e he))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,hcard] at h
  dsimp [ordinaryOwnerAngleSum,ownerResource]
  norm_num at h
  nlinarith

theorem single_marked_angles_priced (o : Fin C.cycle.length) (j : Fin C.K)
    (hcard : ((ordinaryEndpoints C) o j).card=1)
    (hT : ownerDistance (C.arcPartition.usedArc j)≤3) :
    ((ordinaryAngleSum C) o j+Compact.RectangleGate.H (C.arcPartition.usedArc j))/2+
      2*C.arcPartition.usedArc j+(1/5)*(ownerResource C) false o j≤15327367/100000000 := by
  have h := Finset.sum_le_sum (s := (ordinaryEndpoints C) o j) (fun e he =>
    (actual_endpoint_J_line C) j e (Finset.mem_filter.mp he).1 hT)
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,hcard] at h
  dsimp [ordinaryAngleSum,ownerResource]
  norm_num at h
  nlinarith

theorem mixed_marked_angles_priced (f : RadialFamily) (hf : f=.mixed ∨ f=.two)
    (o : Fin C.cycle.length) (j : Fin C.K)
    (hcard : ((ordinaryEndpoints C) o j).card=3)
    (hT : ownerDistance (C.arcPartition.usedArc j)≤3) :
    f.mixing*Compact.RectangleGate.G (C.arcPartition.usedArc j)+
      (1-f.mixing)*((ordinaryAngleSum C) o j+Compact.RectangleGate.H (C.arcPartition.usedArc j))/2+
      f.price*C.arcPartition.usedArc j+f.radialPrice*(ownerResource C) false o j≤f.mixedIntercept := by
  have h := Finset.sum_le_sum (s := (ordinaryEndpoints C) o j) (fun e he =>
    (actual_endpoint_GM_line C) f hf j e (Finset.mem_filter.mp he).1 hT)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,hcard] at h
  dsimp [ordinaryAngleSum,ownerResource]
  norm_num at h
  rcases hf with rfl | rfl <;>
    norm_num [DiskCovering.N22.Lower.Residual.Classification.RadialFamily.mixing,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.price,DiskCovering.N22.Lower.Residual.Classification.RadialFamily.radialPrice,
      DiskCovering.N22.Lower.Residual.Classification.RadialFamily.mixedIntercept] at h ⊢ <;> nlinarith

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Residual.Classification
