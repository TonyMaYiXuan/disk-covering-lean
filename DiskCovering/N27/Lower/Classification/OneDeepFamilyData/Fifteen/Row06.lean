module

public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row06.Base
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row06.Joint00
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row06.Joint01

@[expose] public section

/-! Direct compact full-domain certificate; split shards combined without new axioms. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row06

def jointStreams : Fin 4 → Option DiskCovering.N27.Lower.Classification.CompactPricesStream.JointStreams
  | 0 => some Joint00.joint
  | 1 => some Joint01.joint
  | 2 => none
  | 3 => none

theorem exists_certificate : ∃ c : DiskCovering.N27.Lower.Classification.OneDeepFamily.Certificate,
    c.check (DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.families 6) = true :=
  DiskCovering.N27.Lower.Classification.CompactPricesStream.family_split_sound (js := jointStreams) Base.checked
    (Joint00.checked) (Joint01.checked) rfl rfl

end DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row06
