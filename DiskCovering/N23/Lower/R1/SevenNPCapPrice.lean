module

public import DiskCovering.N23.Lower.R1.SevenNPCapPlane0Check
public import DiskCovering.N23.Lower.R1.SevenNPCapPlane1Check
public import DiskCovering.N23.Lower.R1.SevenNPCapPlane2Check
public import DiskCovering.N23.Lower.R1.SevenNPCapPlane3Check

public import DiskCovering.N23.Lower.R1.CappedMixed.SevenNPCommonPrice
public import DiskCovering.N23.Lower.R1.SevenNPCapPlaneSound
public import DiskCovering.N23.Lower.Geometry.SharedNPPhase

@[expose] public section

namespace DiskCovering.N23.R1.SevenNPCapPrice
open SupportCapacity Geometry SevenNPCapPlaneSource
open CappedMixed.SevenNPCommonData
noncomputable section

def capCount (farEnd : Bool) : ℕ := if farEnd then 1 else 2
def limit (close farEnd : Bool) : ℚ :=
  if close then (if farEnd then SevenNPCapPlane2Data.value.bound else SevenNPCapPlane0Data.value.bound)
  else (if farEnd then SevenNPCapPlane3Data.value.bound else SevenNPCapPlane1Data.value.bound)

theorem plane0 {z b : ℝ} (hz : z∈physicalDomain U) (hb : b∈physicalDomain U) :
    SharedNPPhase.packet true z b+(177/100 : ℝ)*(z+b)≤(limit true false : ℝ) := by
  have h := SevenNPCapPlaneSound.sound SevenNPCapPlane0Check.checked hz hb
  convert h using 1 <;>
    norm_num [SevenNPCapPlaneSound.value,SevenNPCapPlaneSource.variableWeight,
      SharedNPPhase.packet,SharedNPPhase.near,SharedNPPhase.shift,SharedNPPhase.eta,SharedNPPhase.lensSpan,
      limit,SevenNPCapPlane0Data.value,SevenNPCapPlane0Data.left,SevenNPCapPlane0Data.right,SevenNPCapPlane0Data.variable,SevenNPCapPlane0Data.joint,
      SevenNPCapPlane0Data.leftAtom0,SevenNPCapPlane0Data.leftAtom1,SevenNPCapPlane0Data.rightAtom0,SevenNPCapPlane0Data.rightAtom1,
      CappedScalarSound.value,CappedScalarSound.atomValue,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,SharedCapPhasePriceSound.cap,SharedEarShadow.normal,
      basicCapacity,BasicKind.shift,BasicKind.span,VariableShadow.value]
  ring

theorem plane1 {z b : ℝ} (hz : z∈physicalDomain U) (hb : b∈physicalDomain U) :
    SharedNPPhase.packet false z b+(177/100 : ℝ)*(z+b)≤(limit false false : ℝ) := by
  have h := SevenNPCapPlaneSound.sound SevenNPCapPlane1Check.checked hz hb
  convert h using 1 <;>
    norm_num [SevenNPCapPlaneSound.value,SevenNPCapPlaneSource.variableWeight,
      SharedNPPhase.packet,SharedNPPhase.near,SharedNPPhase.shift,SharedNPPhase.eta,SharedNPPhase.lensSpan,
      limit,SevenNPCapPlane1Data.value,SevenNPCapPlane1Data.left,SevenNPCapPlane1Data.right,SevenNPCapPlane1Data.variable,SevenNPCapPlane1Data.joint,
      SevenNPCapPlane1Data.leftAtom0,SevenNPCapPlane1Data.leftAtom1,SevenNPCapPlane1Data.leftAtom2,SevenNPCapPlane1Data.rightAtom0,SevenNPCapPlane1Data.rightAtom1,
      CappedScalarSound.value,CappedScalarSound.atomValue,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,SharedCapPhasePriceSound.cap,SharedEarShadow.normal,
      basicCapacity,BasicKind.shift,BasicKind.span,VariableShadow.value]
  ring

theorem plane2 {z b : ℝ} (hz : z∈physicalDomain U) (hb : b∈physicalDomain U) :
    SharedNPPhase.packet true z b+(177/100 : ℝ)*(z+SharedCapPhasePriceSound.cap b)≤(limit true true : ℝ) := by
  have h := SevenNPCapPlaneSound.sound SevenNPCapPlane2Check.checked hz hb
  convert h using 1 <;>
    norm_num [SevenNPCapPlaneSound.value,SevenNPCapPlaneSource.variableWeight,
      SharedNPPhase.packet,SharedNPPhase.near,SharedNPPhase.shift,SharedNPPhase.eta,SharedNPPhase.lensSpan,
      limit,SevenNPCapPlane2Data.value,SevenNPCapPlane2Data.left,SevenNPCapPlane2Data.right,SevenNPCapPlane2Data.variable,SevenNPCapPlane2Data.joint,
      SevenNPCapPlane2Data.leftAtom0,SevenNPCapPlane2Data.leftAtom1,SevenNPCapPlane2Data.rightAtom0,SevenNPCapPlane2Data.rightAtom1,SevenNPCapPlane2Data.rightAtom2,
      CappedScalarSound.value,CappedScalarSound.atomValue,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,SharedCapPhasePriceSound.cap,SharedEarShadow.normal,
      basicCapacity,BasicKind.shift,BasicKind.span,VariableShadow.value]
  ring

theorem plane3 {z b : ℝ} (hz : z∈physicalDomain U) (hb : b∈physicalDomain U) :
    SharedNPPhase.packet false z b+(177/100 : ℝ)*(z+SharedCapPhasePriceSound.cap b)≤(limit false true : ℝ) := by
  have h := SevenNPCapPlaneSound.sound SevenNPCapPlane3Check.checked hz hb
  convert h using 1 <;>
    norm_num [SevenNPCapPlaneSound.value,SevenNPCapPlaneSource.variableWeight,
      SharedNPPhase.packet,SharedNPPhase.near,SharedNPPhase.shift,SharedNPPhase.eta,SharedNPPhase.lensSpan,
      limit,SevenNPCapPlane3Data.value,SevenNPCapPlane3Data.left,SevenNPCapPlane3Data.right,SevenNPCapPlane3Data.variable,SevenNPCapPlane3Data.joint,
      SevenNPCapPlane3Data.leftAtom0,SevenNPCapPlane3Data.leftAtom1,SevenNPCapPlane3Data.leftAtom2,SevenNPCapPlane3Data.rightAtom0,SevenNPCapPlane3Data.rightAtom1,SevenNPCapPlane3Data.rightAtom2,
      CappedScalarSound.value,CappedScalarSound.atomValue,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,SharedCapPhasePriceSound.cap,SharedEarShadow.normal,
      basicCapacity,BasicKind.shift,BasicKind.span,VariableShadow.value]
  ring

theorem plane_bound (close farEnd : Bool) {z b : ℝ}
    (hz : z∈physicalDomain U) (hb : b∈physicalDomain U) :
    SharedNPPhase.packet close z b+(177/100 : ℝ)*
      (z+(if farEnd then SharedCapPhasePriceSound.cap b else b))≤(limit close farEnd : ℝ) := by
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
    norm_num [capCount,limit,SevenNPCapPlane0Data.value,SevenNPCapPlane1Data.value,
      SevenNPCapPlane2Data.value,SevenNPCapPlane3Data.value,normalBound,endpointBound,phaseBound,gapCap]

end
end DiskCovering.N23.R1.SevenNPCapPrice
