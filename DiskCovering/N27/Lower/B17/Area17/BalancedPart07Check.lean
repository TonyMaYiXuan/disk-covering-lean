module

public import DiskCovering.N27.Lower.B17.Area17.BalancedPart07Data
meta import DiskCovering.N27.Lower.B17.Area17.BalancedPart07Data
public import DiskCovering.N27.Lower.B17.Area17.BalancedRoute
meta import DiskCovering.N27.Lower.B17.Area17.BalancedRoute

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.BalancedPart07Check

open BalancedPart07Data

theorem checked0 : block0.all (Balanced.checkPlan BalancedRoute.rules.val.toArray)=true := by native_decide

theorem checked1 : block1.all (Balanced.checkPlan BalancedRoute.rules.val.toArray)=true := by native_decide

theorem checked2 : block2.all (Balanced.checkPlan BalancedRoute.rules.val.toArray)=true := by native_decide

theorem checked3 : block3.all (Balanced.checkPlan BalancedRoute.rules.val.toArray)=true := by native_decide

theorem checked4 : block4.all (Balanced.checkPlan BalancedRoute.rules.val.toArray)=true := by native_decide

theorem checked5 : block5.all (Balanced.checkPlan BalancedRoute.rules.val.toArray)=true := by native_decide

theorem checked6 : block6.all (Balanced.checkPlan BalancedRoute.rules.val.toArray)=true := by native_decide

theorem checked7 : block7.all (Balanced.checkPlan BalancedRoute.rules.val.toArray)=true := by native_decide

theorem checked8 : block8.all (Balanced.checkPlan BalancedRoute.rules.val.toArray)=true := by native_decide

end DiskCovering.N27.Classification.Area17.BalancedPart07Check
