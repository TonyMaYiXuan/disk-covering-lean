module

public import DiskCovering.N23.Lower.AreaCertificate.LocalData.TwoEarsLongBlock013
public import DiskCovering.N23.Lower.AreaCertificate.LocalData.TwoEarsLongLaw
meta import DiskCovering.N23.Lower.AreaCertificate.LocalData.TwoEarsLongBlock013
meta import DiskCovering.N23.Lower.AreaCertificate.LocalData.TwoEarsLongLaw

@[expose] public section

namespace DiskCovering.N23.AreaCertificate.TwoEarsLongBlock013

theorem checked : models.all (LocalPrice.modelCheck LocalLawData.oneLong) = true := by
  native_decide

def checkedRows : {ms : List LocalPrice.Model //
    ms.all (LocalPrice.modelCheck LocalLawData.oneLong) = true} := ⟨models, checked⟩

attribute [irreducible] checkedRows

end DiskCovering.N23.AreaCertificate.TwoEarsLongBlock013
