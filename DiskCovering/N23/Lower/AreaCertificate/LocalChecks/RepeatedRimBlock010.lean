module

public import DiskCovering.N23.Lower.AreaCertificate.LocalData.RepeatedRimBlock010
public import DiskCovering.N23.Lower.AreaCertificate.LocalData.RepeatedRimLaw
meta import DiskCovering.N23.Lower.AreaCertificate.LocalData.RepeatedRimBlock010
meta import DiskCovering.N23.Lower.AreaCertificate.LocalData.RepeatedRimLaw

@[expose] public section

namespace DiskCovering.N23.AreaCertificate.RepeatedRimBlock010

theorem checked : models.all (LocalPrice.modelCheck LocalLawData.repeated) = true := by
  native_decide

def checkedRows : {ms : List LocalPrice.Model //
    ms.all (LocalPrice.modelCheck LocalLawData.repeated) = true} := ⟨models, checked⟩

attribute [irreducible] checkedRows

end DiskCovering.N23.AreaCertificate.RepeatedRimBlock010
