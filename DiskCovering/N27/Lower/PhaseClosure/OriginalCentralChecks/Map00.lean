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

theorem mapBlock000 : FiniteRangeCheck.check mapRow (0 * 64) 64 = true := by native_decide

theorem mapBlock001 : FiniteRangeCheck.check mapRow (1 * 64) 64 = true := by native_decide

theorem mapBlock002 : FiniteRangeCheck.check mapRow (2 * 64) 64 = true := by native_decide

theorem mapBlock003 : FiniteRangeCheck.check mapRow (3 * 64) 64 = true := by native_decide

theorem mapBlock004 : FiniteRangeCheck.check mapRow (4 * 64) 64 = true := by native_decide

theorem mapBlock005 : FiniteRangeCheck.check mapRow (5 * 64) 64 = true := by native_decide

theorem mapBlock006 : FiniteRangeCheck.check mapRow (6 * 64) 64 = true := by native_decide

theorem mapBlock007 : FiniteRangeCheck.check mapRow (7 * 64) 64 = true := by native_decide

theorem mapBlock008 : FiniteRangeCheck.check mapRow (8 * 64) 64 = true := by native_decide

theorem mapBlock009 : FiniteRangeCheck.check mapRow (9 * 64) 64 = true := by native_decide

theorem mapBlock010 : FiniteRangeCheck.check mapRow (10 * 64) 64 = true := by native_decide

theorem mapBlock011 : FiniteRangeCheck.check mapRow (11 * 64) 64 = true := by native_decide

theorem mapBlock012 : FiniteRangeCheck.check mapRow (12 * 64) 64 = true := by native_decide

theorem mapBlock013 : FiniteRangeCheck.check mapRow (13 * 64) 64 = true := by native_decide

theorem mapBlock014 : FiniteRangeCheck.check mapRow (14 * 64) 64 = true := by native_decide

theorem mapBlock015 : FiniteRangeCheck.check mapRow (15 * 64) 64 = true := by native_decide

theorem mapBlock016 : FiniteRangeCheck.check mapRow (16 * 64) 64 = true := by native_decide

theorem mapBlock017 : FiniteRangeCheck.check mapRow (17 * 64) 64 = true := by native_decide

theorem mapBlock018 : FiniteRangeCheck.check mapRow (18 * 64) 64 = true := by native_decide

theorem mapBlock019 : FiniteRangeCheck.check mapRow (19 * 64) 64 = true := by native_decide

theorem mapBlock020 : FiniteRangeCheck.check mapRow (20 * 64) 64 = true := by native_decide

theorem mapBlock021 : FiniteRangeCheck.check mapRow (21 * 64) 64 = true := by native_decide

theorem mapBlock022 : FiniteRangeCheck.check mapRow (22 * 64) 64 = true := by native_decide

theorem mapBlock023 : FiniteRangeCheck.check mapRow (23 * 64) 64 = true := by native_decide

end DiskCovering.N27.PhaseClosure.OriginalCentralChecks
