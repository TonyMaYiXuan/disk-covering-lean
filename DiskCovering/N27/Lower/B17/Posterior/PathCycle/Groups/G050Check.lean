module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G050Data
meta import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G050Data

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle.G050

theorem complete600 : (decodeRows Physical.pool code600).isSome=true := by native_decide
theorem size600 : rows600.length=25 := by native_decide
theorem checked600 : rows600.all certified=true := by native_decide

theorem complete601 : (decodeRows Physical.pool code601).isSome=true := by native_decide
theorem size601 : rows601.length=25 := by native_decide
theorem checked601 : rows601.all certified=true := by native_decide

theorem complete602 : (decodeRows Physical.pool code602).isSome=true := by native_decide
theorem size602 : rows602.length=25 := by native_decide
theorem checked602 : rows602.all certified=true := by native_decide

end DiskCovering.N27.Posterior.PathCycle.G050
