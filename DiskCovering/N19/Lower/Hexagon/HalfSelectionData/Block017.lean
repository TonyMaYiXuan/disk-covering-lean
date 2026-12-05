module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block024
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block025
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block017
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨136, 1, .bounds ⟨GramData.Block024.half0408, GramData.Block024.half0408Geometry, HalfGeometryData.Block024.half0408, HalfGeometryData.Block024.half0408Plan⟩ ⟨GramData.Block024.half0409, GramData.Block024.half0409Geometry, HalfGeometryData.Block024.half0409, HalfGeometryData.Block024.half0409Plan⟩⟩, -- case0272
  ⟨136, 2, .bounds ⟨GramData.Block024.half0408, GramData.Block024.half0408Geometry, HalfGeometryData.Block024.half0408, HalfGeometryData.Block024.half0408Plan⟩ ⟨GramData.Block024.half0410, GramData.Block024.half0410Geometry, HalfGeometryData.Block024.half0410, HalfGeometryData.Block024.half0410Plan⟩⟩, -- case0273
  ⟨137, 1, .bounds ⟨GramData.Block024.half0411, GramData.Block024.half0411Geometry, HalfGeometryData.Block024.half0411, HalfGeometryData.Block024.half0411Plan⟩ ⟨GramData.Block024.half0412, GramData.Block024.half0412Geometry, HalfGeometryData.Block024.half0412, HalfGeometryData.Block024.half0412Plan⟩⟩, -- case0274
  ⟨137, 2, .bounds ⟨GramData.Block024.half0411, GramData.Block024.half0411Geometry, HalfGeometryData.Block024.half0411, HalfGeometryData.Block024.half0411Plan⟩ ⟨GramData.Block024.half0413, GramData.Block024.half0413Geometry, HalfGeometryData.Block024.half0413, HalfGeometryData.Block024.half0413Plan⟩⟩, -- case0275
  ⟨138, 1, .bounds ⟨GramData.Block024.half0414, GramData.Block024.half0414Geometry, HalfGeometryData.Block024.half0414, HalfGeometryData.Block024.half0414Plan⟩ ⟨GramData.Block024.half0415, GramData.Block024.half0415Geometry, HalfGeometryData.Block024.half0415, HalfGeometryData.Block024.half0415Plan⟩⟩, -- case0276
  ⟨138, 2, .bounds ⟨GramData.Block024.half0414, GramData.Block024.half0414Geometry, HalfGeometryData.Block024.half0414, HalfGeometryData.Block024.half0414Plan⟩ ⟨GramData.Block024.half0416, GramData.Block024.half0416Geometry, HalfGeometryData.Block024.half0416, HalfGeometryData.Block024.half0416Plan⟩⟩, -- case0277
  ⟨139, 1, .bounds ⟨GramData.Block024.half0417, GramData.Block024.half0417Geometry, HalfGeometryData.Block024.half0417, HalfGeometryData.Block024.half0417Plan⟩ ⟨GramData.Block024.half0418, GramData.Block024.half0418Geometry, HalfGeometryData.Block024.half0418, HalfGeometryData.Block024.half0418Plan⟩⟩, -- case0278
  ⟨139, 2, .bounds ⟨GramData.Block024.half0417, GramData.Block024.half0417Geometry, HalfGeometryData.Block024.half0417, HalfGeometryData.Block024.half0417Plan⟩ ⟨GramData.Block024.half0419, GramData.Block024.half0419Geometry, HalfGeometryData.Block024.half0419, HalfGeometryData.Block024.half0419Plan⟩⟩, -- case0279
  ⟨140, 1, .bounds ⟨GramData.Block024.half0420, GramData.Block024.half0420Geometry, HalfGeometryData.Block024.half0420, HalfGeometryData.Block024.half0420Plan⟩ ⟨GramData.Block024.half0421, GramData.Block024.half0421Geometry, HalfGeometryData.Block024.half0421, HalfGeometryData.Block024.half0421Plan⟩⟩, -- case0280
  ⟨140, 2, .bounds ⟨GramData.Block024.half0420, GramData.Block024.half0420Geometry, HalfGeometryData.Block024.half0420, HalfGeometryData.Block024.half0420Plan⟩ ⟨GramData.Block024.half0422, GramData.Block024.half0422Geometry, HalfGeometryData.Block024.half0422, HalfGeometryData.Block024.half0422Plan⟩⟩, -- case0281
  ⟨141, 1, .bounds ⟨GramData.Block024.half0423, GramData.Block024.half0423Geometry, HalfGeometryData.Block024.half0423, HalfGeometryData.Block024.half0423Plan⟩ ⟨GramData.Block025.half0424, GramData.Block025.half0424Geometry, HalfGeometryData.Block025.half0424, HalfGeometryData.Block025.half0424Plan⟩⟩, -- case0282
  ⟨141, 2, .bounds ⟨GramData.Block024.half0423, GramData.Block024.half0423Geometry, HalfGeometryData.Block024.half0423, HalfGeometryData.Block024.half0423Plan⟩ ⟨GramData.Block025.half0425, GramData.Block025.half0425Geometry, HalfGeometryData.Block025.half0425, HalfGeometryData.Block025.half0425Plan⟩⟩, -- case0283
  ⟨142, 1, .bounds ⟨GramData.Block025.half0426, GramData.Block025.half0426Geometry, HalfGeometryData.Block025.half0426, HalfGeometryData.Block025.half0426Plan⟩ ⟨GramData.Block025.half0427, GramData.Block025.half0427Geometry, HalfGeometryData.Block025.half0427, HalfGeometryData.Block025.half0427Plan⟩⟩, -- case0284
  ⟨142, 2, .bounds ⟨GramData.Block025.half0426, GramData.Block025.half0426Geometry, HalfGeometryData.Block025.half0426, HalfGeometryData.Block025.half0426Plan⟩ ⟨GramData.Block025.half0428, GramData.Block025.half0428Geometry, HalfGeometryData.Block025.half0428, HalfGeometryData.Block025.half0428Plan⟩⟩, -- case0285
  ⟨143, 1, .bounds ⟨GramData.Block025.half0429, GramData.Block025.half0429Geometry, HalfGeometryData.Block025.half0429, HalfGeometryData.Block025.half0429Plan⟩ ⟨GramData.Block025.half0430, GramData.Block025.half0430Geometry, HalfGeometryData.Block025.half0430, HalfGeometryData.Block025.half0430Plan⟩⟩, -- case0286
  ⟨143, 2, .bounds ⟨GramData.Block025.half0429, GramData.Block025.half0429Geometry, HalfGeometryData.Block025.half0429, HalfGeometryData.Block025.half0429Plan⟩ ⟨GramData.Block025.half0431, GramData.Block025.half0431Geometry, HalfGeometryData.Block025.half0431, HalfGeometryData.Block025.half0431Plan⟩⟩ -- case0287
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block024.half0408_check, GramData.Block024.half0408_role_check,
    HalfGeometryData.Block024.half0408_check, HalfGeometryData.Block024.half0408_plan_check,
    GramData.Block024.half0409_check, GramData.Block024.half0409_role_check,
    HalfGeometryData.Block024.half0409_check, HalfGeometryData.Block024.half0409_plan_check,
    GramData.Block024.half0410_check, GramData.Block024.half0410_role_check,
    HalfGeometryData.Block024.half0410_check, HalfGeometryData.Block024.half0410_plan_check,
    GramData.Block024.half0411_check, GramData.Block024.half0411_role_check,
    HalfGeometryData.Block024.half0411_check, HalfGeometryData.Block024.half0411_plan_check,
    GramData.Block024.half0412_check, GramData.Block024.half0412_role_check,
    HalfGeometryData.Block024.half0412_check, HalfGeometryData.Block024.half0412_plan_check,
    GramData.Block024.half0413_check, GramData.Block024.half0413_role_check,
    HalfGeometryData.Block024.half0413_check, HalfGeometryData.Block024.half0413_plan_check,
    GramData.Block024.half0414_check, GramData.Block024.half0414_role_check,
    HalfGeometryData.Block024.half0414_check, HalfGeometryData.Block024.half0414_plan_check,
    GramData.Block024.half0415_check, GramData.Block024.half0415_role_check,
    HalfGeometryData.Block024.half0415_check, HalfGeometryData.Block024.half0415_plan_check,
    GramData.Block024.half0416_check, GramData.Block024.half0416_role_check,
    HalfGeometryData.Block024.half0416_check, HalfGeometryData.Block024.half0416_plan_check,
    GramData.Block024.half0417_check, GramData.Block024.half0417_role_check,
    HalfGeometryData.Block024.half0417_check, HalfGeometryData.Block024.half0417_plan_check,
    GramData.Block024.half0418_check, GramData.Block024.half0418_role_check,
    HalfGeometryData.Block024.half0418_check, HalfGeometryData.Block024.half0418_plan_check,
    GramData.Block024.half0419_check, GramData.Block024.half0419_role_check,
    HalfGeometryData.Block024.half0419_check, HalfGeometryData.Block024.half0419_plan_check,
    GramData.Block024.half0420_check, GramData.Block024.half0420_role_check,
    HalfGeometryData.Block024.half0420_check, HalfGeometryData.Block024.half0420_plan_check,
    GramData.Block024.half0421_check, GramData.Block024.half0421_role_check,
    HalfGeometryData.Block024.half0421_check, HalfGeometryData.Block024.half0421_plan_check,
    GramData.Block024.half0422_check, GramData.Block024.half0422_role_check,
    HalfGeometryData.Block024.half0422_check, HalfGeometryData.Block024.half0422_plan_check,
    GramData.Block024.half0423_check, GramData.Block024.half0423_role_check,
    HalfGeometryData.Block024.half0423_check, HalfGeometryData.Block024.half0423_plan_check,
    GramData.Block025.half0424_check, GramData.Block025.half0424_role_check,
    HalfGeometryData.Block025.half0424_check, HalfGeometryData.Block025.half0424_plan_check,
    GramData.Block025.half0425_check, GramData.Block025.half0425_role_check,
    HalfGeometryData.Block025.half0425_check, HalfGeometryData.Block025.half0425_plan_check,
    GramData.Block025.half0426_check, GramData.Block025.half0426_role_check,
    HalfGeometryData.Block025.half0426_check, HalfGeometryData.Block025.half0426_plan_check,
    GramData.Block025.half0427_check, GramData.Block025.half0427_role_check,
    HalfGeometryData.Block025.half0427_check, HalfGeometryData.Block025.half0427_plan_check,
    GramData.Block025.half0428_check, GramData.Block025.half0428_role_check,
    HalfGeometryData.Block025.half0428_check, HalfGeometryData.Block025.half0428_plan_check,
    GramData.Block025.half0429_check, GramData.Block025.half0429_role_check,
    HalfGeometryData.Block025.half0429_check, HalfGeometryData.Block025.half0429_plan_check,
    GramData.Block025.half0430_check, GramData.Block025.half0430_role_check,
    HalfGeometryData.Block025.half0430_check, HalfGeometryData.Block025.half0430_plan_check,
    GramData.Block025.half0431_check, GramData.Block025.half0431_role_check,
    HalfGeometryData.Block025.half0431_check, HalfGeometryData.Block025.half0431_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block017
