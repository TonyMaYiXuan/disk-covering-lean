module

public import DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneChecks.Part00
public import DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneChecks.Part01
public import DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneChecks.Part02
public import DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneChecks.Part03

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.SevenNPCommonPrice
public import DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSound
public import DiskCovering.N23.Lower.Geometry.SharedNPPhase

@[expose] public section

namespace DiskCovering.N23.Lower.Residual.R1.SevenNPCapPrice
open Root (U gapCap)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSource
open CappedMixed.SevenNPCommonData
noncomputable section

def capCount (farEnd : Bool) : ℕ := if farEnd then 1 else 2
def limit (close farEnd : Bool) : ℚ :=
  if close then (if farEnd then DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part02.value.bound else DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part00.value.bound)
  else (if farEnd then DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.value.bound else DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part01.value.bound)

theorem plane0 {z b : ℝ} (hz : z∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet true z b+(177/100 : ℝ)*(z+b)≤(limit true false : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSound.sound DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneChecks.Part00.checked hz hb
  convert h using 1 <;>
    norm_num [DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSound.value,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSource.variableWeight,
      DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet,DiskCovering.N23.Lower.Geometry.SharedNPPhase.near,DiskCovering.N23.Lower.Geometry.SharedNPPhase.shift,DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta,DiskCovering.N23.Lower.Geometry.SharedNPPhase.lensSpan,
      limit,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part00.value,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part00.left,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part00.right,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part00.variable,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part00.joint,
      DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part00.leftAtom0,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part00.leftAtom1,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part00.rightAtom0,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part00.rightAtom1,
      DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap,DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal,
      basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,DiskCovering.N23.Lower.Geometry.VariableShadow.value]
  ring

theorem plane1 {z b : ℝ} (hz : z∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet false z b+(177/100 : ℝ)*(z+b)≤(limit false false : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSound.sound DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneChecks.Part01.checked hz hb
  convert h using 1 <;>
    norm_num [DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSound.value,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSource.variableWeight,
      DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet,DiskCovering.N23.Lower.Geometry.SharedNPPhase.near,DiskCovering.N23.Lower.Geometry.SharedNPPhase.shift,DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta,DiskCovering.N23.Lower.Geometry.SharedNPPhase.lensSpan,
      limit,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part01.value,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part01.left,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part01.right,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part01.variable,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part01.joint,
      DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part01.leftAtom0,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part01.leftAtom1,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part01.leftAtom2,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part01.rightAtom0,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part01.rightAtom1,
      DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap,DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal,
      basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,DiskCovering.N23.Lower.Geometry.VariableShadow.value]
  ring

theorem plane2 {z b : ℝ} (hz : z∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet true z b+(177/100 : ℝ)*(z+DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap b)≤(limit true true : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSound.sound DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneChecks.Part02.checked hz hb
  convert h using 1 <;>
    norm_num [DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSound.value,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSource.variableWeight,
      DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet,DiskCovering.N23.Lower.Geometry.SharedNPPhase.near,DiskCovering.N23.Lower.Geometry.SharedNPPhase.shift,DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta,DiskCovering.N23.Lower.Geometry.SharedNPPhase.lensSpan,
      limit,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part02.value,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part02.left,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part02.right,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part02.variable,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part02.joint,
      DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part02.leftAtom0,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part02.leftAtom1,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part02.rightAtom0,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part02.rightAtom1,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part02.rightAtom2,
      DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap,DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal,
      basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,DiskCovering.N23.Lower.Geometry.VariableShadow.value]
  ring

theorem plane3 {z b : ℝ} (hz : z∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet false z b+(177/100 : ℝ)*(z+DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap b)≤(limit false true : ℝ) := by
  have h := DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSound.sound DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneChecks.Part03.checked hz hb
  convert h using 1 <;>
    norm_num [DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSound.value,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneSource.variableWeight,
      DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet,DiskCovering.N23.Lower.Geometry.SharedNPPhase.near,DiskCovering.N23.Lower.Geometry.SharedNPPhase.shift,DiskCovering.N23.Lower.Geometry.SharedNPPhase.eta,DiskCovering.N23.Lower.Geometry.SharedNPPhase.lensSpan,
      limit,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.value,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.left,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.right,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.variable,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.joint,
      DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.leftAtom0,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.leftAtom1,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.leftAtom2,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.rightAtom0,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.rightAtom1,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.rightAtom2,
      DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.value,DiskCovering.N23.Lower.Residual.R1.CappedScalarSound.atomValue,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap,DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal,
      basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,DiskCovering.N23.Lower.Geometry.VariableShadow.value]
  ring

theorem plane_bound (close farEnd : Bool) {z b : ℝ}
    (hz : z∈physicalDomain U) (hb : b∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.SharedNPPhase.packet close z b+(177/100 : ℝ)*
      (z+(if farEnd then DiskCovering.N23.Lower.Geometry.SharedCapPhasePriceSound.cap b else b))≤(limit close farEnd : ℝ) := by
  cases close <;> cases farEnd <;> first
    | exact plane0 hz hb
    | exact plane1 hz hb
    | exact plane2 hz hb
    | exact plane3 hz hb

theorem budget (close farEnd : Bool) :
    ((5-capCount farEnd : ℕ) : ℝ)*(normalBound : ℝ)+
      (capCount farEnd : ℝ)*(endpointBound : ℝ)+(limit close farEnd : ℝ)+
        (phaseBound : ℝ)+2*(123/1000 : ℝ)+(177/100 : ℝ)*(6*(gapCap : ℝ)-1)<1 := by
  cases close <;> cases farEnd <;>
    norm_num [capCount,limit,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part00.value,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part01.value,
      DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part02.value,DiskCovering.N23.Lower.Residual.R1.SevenNPCapPlaneData.Part03.value,normalBound,endpointBound,phaseBound,gapCap]

end
end DiskCovering.N23.Lower.Residual.R1.SevenNPCapPrice
