module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.PhaseClosure.OriginalCentralData
meta import DiskCovering.N27.Lower.PhaseClosure.OriginalCentralData

@[expose] public section


namespace DiskCovering.N27.PhaseClosure.OriginalCentralChecks
open OriginalCentralData
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mapBlock120 : FiniteRangeCheck.check mapRow (120 * 64) 64 = true := by native_decide

theorem mapBlock121 : FiniteRangeCheck.check mapRow (121 * 64) 64 = true := by native_decide

theorem mapBlock122 : FiniteRangeCheck.check mapRow (122 * 64) 64 = true := by native_decide

theorem mapBlock123 : FiniteRangeCheck.check mapRow (123 * 64) 64 = true := by native_decide

theorem mapBlock124 : FiniteRangeCheck.check mapRow (124 * 64) 64 = true := by native_decide

theorem mapBlock125 : FiniteRangeCheck.check mapRow (125 * 64) 64 = true := by native_decide

theorem mapBlock126 : FiniteRangeCheck.check mapRow (126 * 64) 64 = true := by native_decide

theorem mapBlock127 : FiniteRangeCheck.check mapRow (127 * 64) 64 = true := by native_decide

theorem mapBlock128 : FiniteRangeCheck.check mapRow (128 * 64) 64 = true := by native_decide

theorem mapBlock129 : FiniteRangeCheck.check mapRow (129 * 64) 64 = true := by native_decide

theorem mapBlock130 : FiniteRangeCheck.check mapRow (130 * 64) 64 = true := by native_decide

theorem mapBlock131 : FiniteRangeCheck.check mapRow (131 * 64) 64 = true := by native_decide

theorem mapBlock132 : FiniteRangeCheck.check mapRow (132 * 64) 64 = true := by native_decide

theorem mapBlock133 : FiniteRangeCheck.check mapRow (133 * 64) 64 = true := by native_decide

theorem mapBlock134 : FiniteRangeCheck.check mapRow (134 * 64) 64 = true := by native_decide

theorem mapBlock135 : FiniteRangeCheck.check mapRow (135 * 64) 64 = true := by native_decide

theorem mapBlock136 : FiniteRangeCheck.check mapRow (136 * 64) 64 = true := by native_decide

theorem mapBlock137 : FiniteRangeCheck.check mapRow (137 * 64) 64 = true := by native_decide

theorem mapBlock138 : FiniteRangeCheck.check mapRow (138 * 64) 64 = true := by native_decide

theorem mapBlock139 : FiniteRangeCheck.check mapRow (139 * 64) 64 = true := by native_decide

theorem mapBlock140 : FiniteRangeCheck.check mapRow (140 * 64) 64 = true := by native_decide

end DiskCovering.N27.PhaseClosure.OriginalCentralChecks
