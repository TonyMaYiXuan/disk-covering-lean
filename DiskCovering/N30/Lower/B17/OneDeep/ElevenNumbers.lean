module

public import DiskCovering.N30.Lower.B17.OneDeep.ElevenJoint
meta import DiskCovering.N30.Lower.B17.OneDeep.ElevenJoint

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.Eleven.Scalar

theorem owner_checked : check outerRings (66735/100000) 22 (Q-1) Q=true := by native_decide
theorem outside_checked : check rings (6506/10000) 22 (Q-3) Q=true := by native_decide
theorem wall_checked : check rings (39/100) 22 (Q-1) Q=true := by native_decide
theorem joint1 : jointCheck 1 (25961/15625) 29 (Q-1) Q (Q-3) Q=true := by native_decide
theorem joint2 : jointCheck 2 (2699037/2000000) 29 (Q-1) Q (Q-3) Q=true := by native_decide
theorem joint3 : jointCheck 3 (3779687/3000000) 29 (Q-1) Q (Q-3) Q=true := by native_decide
theorem joint4 : jointCheck 4 (4860337/4000000) 29 (Q-1) Q (Q-3) Q=true := by native_decide

end DiskCovering.N30.Lower.B17.OneDeep.Eleven.Scalar
