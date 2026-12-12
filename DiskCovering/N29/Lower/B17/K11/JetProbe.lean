module

public import DiskCovering.N29.Lower.B17.K11.JetDual
meta import DiskCovering.N29.Lower.B17.K11.JetDual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
def probe : FaceBox := ⟨⟨253577961532/68719476736,278532236918/68719476736⟩,⟨241291262689/68719476736,256840075092/68719476736⟩,⟨241291262689/68719476736,272388887496/68719476736⟩,⟨-20856361190/68719476736,-15642270893/68719476736⟩,⟨26070451486/68719476736,31284541784/68719476736⟩⟩
def originalPath : List Nat := [6, 9, 1, 7, 9, 1, 6, 8, 2, 4, 0, 6, 9, 2]
def sourceUpper : Int := -40293578934312
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open Exact.Interval

def insideBox (small large : FaceBox) : Bool := decide (∀ i : Fin 5,CheckSubset ((boxes small).get i) ((boxes large).get i))
theorem subset_sound {small large : FaceBox} {t : Vars} (h : Inside small t) (sub : insideBox small large=true) : Inside large t := by
  obtain ⟨a,b,c,d,e⟩:=h
  have s:=of_decide_eq_true sub
  exact ⟨Exact.Interval.subset (s 0) a,Exact.Interval.subset (s 1) b,Exact.Interval.subset (s 2) c,
    Exact.Interval.subset (s 3) d,Exact.Interval.subset (s 4) e⟩

def dyadic : ℤ := 68719476736
def integerBox (B : FaceBox) : Vector (ℤ × ℤ) 5 :=
  (boxes B).map (fun a => (⌊a.lo*(dyadic:ℚ)⌋,⌈a.hi*(dyadic:ℚ)⌉))
def physicalBox (B : Vector (ℤ × ℤ) 5) : FaceBox :=
  let b (i : Fin 5) : Bounds := ⟨((B.get i).1:ℚ)/(dyadic:ℚ),((B.get i).2:ℚ)/(dyadic:ℚ)⟩
  ⟨b 0,b 1,b 2,b 3,b 4⟩
def cut (B : Vector (ℤ × ℤ) 5) (bit : Nat) : Vector (ℤ × ℤ) 5 :=
  Vector.ofFn fun i=>let t:=B.get i
    if i.val=bit/2 then
      let m:=(t.1+t.2)/2
      if bit%2=0 then (t.1,m) else (m,t.2)
    else t
def rebuilt := physicalBox (originalPath.foldl cut (integerBox (root .ordinary false false)))
theorem box_identity : (boxes rebuilt).toList=(boxes probe).toList := by native_decide
/-- The dyadic probe is rounded outwards at the two owner lower endpoints. -/
theorem input_receipt : originalPath=[6,9,1,7,9,1,6,8,2,4,0,6,9,2] ∧ sourceUpper= -40293578934312 ∧
    insideBox probe (root .ordinary false false)=false ∧ insideBox probe (root .jump false false)=false ∧
    insideBox probe (root .shell false false)=true ∧ probe.angleOld.hi<probe.angleNew.lo := by native_decide
theorem joint_receipt : (∀ i : Fin 5,0≤upper ((forms probe).get i)) ∧
    upper (pairForm probe 3 2 1631 1510)< -586 ∧ pairCheck probe 3 2 1631 1510=true := by native_decide
theorem excluded {t : Vars} (hit : Inside probe t) (geom : Edges t) : False :=
  pair_sound hit geom joint_receipt.2.2
theorem through_original {t : Vars} {B : FaceBox} (hit : Inside B t) (geom : Edges t) (checked : insideBox B probe=true) : False :=
  excluded (subset_sound hit checked) geom

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
