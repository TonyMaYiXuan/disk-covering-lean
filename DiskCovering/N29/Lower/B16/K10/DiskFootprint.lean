module

public import DiskCovering.N29.Lower.B16.K10.DiskAtlas
meta import DiskCovering.N29.Lower.B16.K10.DiskAtlas

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk

def inverseShell (p:Pose) (j:Fin 10) := if reverse p then start p-j else j+start p
theorem inverseShell_eq : ∀ p:Pose,∀ j:Fin 10,shellMove p (inverseShell p j)=j:=by native_decide
def footprintShell (p:Pose) (f:Bool) (a j:Fin 10) :=
  shellSite (inverseShell p (if f then a-j else j-a))
def footprint (i:Id) (p:Pose) (f:Bool) (a:Fin 10) : Prop :=
  let b:=footprintShell p f a
  ∃ x y:Site,({b 3,b 4,x}:Face)∈source i ∧ ({b 6,x,y}:Face)∈source i ∧ ({b 8,b 9,y}:Face)∈source i
instance footprintDecidable (i:Id) (p:Pose) (f:Bool) (a:Fin 10) : Decidable (footprint i p f a):=by unfold footprint;infer_instance

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem footprint_87 :
    ({3,4,5}:Face)∈source 87 ∧ ({6,5,7}:Face)∈source 87 ∧ ({8,9,7}:Face)∈source 87 ∧ footprint 87 0 false 0:=by native_decide
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
