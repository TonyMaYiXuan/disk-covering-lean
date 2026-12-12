module

public import DiskCovering.N27.Lower.B16.K8.SourceFaces
meta import DiskCovering.N27.Lower.B16.K8.SourceFaces
public import DiskCovering.N27.Lower.Exact.ThreeLabelIncidence
meta import DiskCovering.N27.Lower.Exact.ThreeLabelIncidence

@[expose] public section


/-! The finite boundary-edge incidence calculation for a balanced shell
vertex. All sixteen owner edges are considered. A real two-step path
restricts selected endpoints to the four-step owner window and selects
the unique short fan. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification.B16EightFanTheory
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.Classification.ShortPaths
set_option maxHeartbeats 0

abbrev bit := DiskCovering.N27.Lower.Exact.ThreeLabelIncidence.bit
abbrev shortFan := DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceFaces.shortFan
def fanCount (j : Fin 8) (members : Fin 16 → Bool) (i : Fin 16) : ℕ :=
  bit (members (ownerPrev i))+bit (members i)+
    (if support (prev j)=i then 1 else 0)+(if support j=i then 1 else 0)
def FanValid (j : Fin 8) (members : Fin 16 → Bool) : Prop :=
  (∀ i,fanCount j members i=0 ∨ fanCount j members i=2) ∧
    ∀ i,members i=true → cyclicSpan (support (prev j)) i≤4 ∧
      cyclicSpan (support (prev j)) (ownerNext i)≤4
instance (j : Fin 8) (members : Fin 16 → Bool) : Decidable (FanValid j members) := by
  unfold FanValid; infer_instance
def FansComplete : Prop := ∀ j : Fin 8,∀ members : Fin 16 → Bool,
  FanValid j members → members=shortFan j

opaque FansComplete.decision : Decidable FansComplete := by
  unfold FansComplete
  infer_instance

def check : Bool := @decide FansComplete FansComplete.decision
theorem checked : check=true := by native_decide

private theorem fans_decided : FansComplete :=
  @of_decide_eq_true FansComplete FansComplete.decision checked
theorem complete (j : Fin 8) (members : Fin 16 → Bool) (h : FanValid j members) :
    members=shortFan j := fans_decided j members h

end DiskCovering.N27.Lower.B16.K8.Classification.B16EightFanTheory
