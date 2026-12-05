module

public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block012
public import DiskCovering.N19.Lower.Hexagon.HalfGeometryData.Block013
public import DiskCovering.N19.Lower.Hexagon.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Hexagon.HalfSelectionData.Block009
open HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨72, 1, .bounds ⟨GramData.Block012.half0216, GramData.Block012.half0216Geometry, HalfGeometryData.Block012.half0216, HalfGeometryData.Block012.half0216Plan⟩ ⟨GramData.Block012.half0217, GramData.Block012.half0217Geometry, HalfGeometryData.Block012.half0217, HalfGeometryData.Block012.half0217Plan⟩⟩, -- case0144
  ⟨72, 2, .bounds ⟨GramData.Block012.half0216, GramData.Block012.half0216Geometry, HalfGeometryData.Block012.half0216, HalfGeometryData.Block012.half0216Plan⟩ ⟨GramData.Block012.half0218, GramData.Block012.half0218Geometry, HalfGeometryData.Block012.half0218, HalfGeometryData.Block012.half0218Plan⟩⟩, -- case0145
  ⟨73, 1, .bounds ⟨GramData.Block012.half0219, GramData.Block012.half0219Geometry, HalfGeometryData.Block012.half0219, HalfGeometryData.Block012.half0219Plan⟩ ⟨GramData.Block012.half0220, GramData.Block012.half0220Geometry, HalfGeometryData.Block012.half0220, HalfGeometryData.Block012.half0220Plan⟩⟩, -- case0146
  ⟨73, 2, .bounds ⟨GramData.Block012.half0219, GramData.Block012.half0219Geometry, HalfGeometryData.Block012.half0219, HalfGeometryData.Block012.half0219Plan⟩ ⟨GramData.Block012.half0221, GramData.Block012.half0221Geometry, HalfGeometryData.Block012.half0221, HalfGeometryData.Block012.half0221Plan⟩⟩, -- case0147
  ⟨74, 1, .bounds ⟨GramData.Block012.half0222, GramData.Block012.half0222Geometry, HalfGeometryData.Block012.half0222, HalfGeometryData.Block012.half0222Plan⟩ ⟨GramData.Block012.half0223, GramData.Block012.half0223Geometry, HalfGeometryData.Block012.half0223, HalfGeometryData.Block012.half0223Plan⟩⟩, -- case0148
  ⟨74, 2, .bounds ⟨GramData.Block012.half0222, GramData.Block012.half0222Geometry, HalfGeometryData.Block012.half0222, HalfGeometryData.Block012.half0222Plan⟩ ⟨GramData.Block012.half0224, GramData.Block012.half0224Geometry, HalfGeometryData.Block012.half0224, HalfGeometryData.Block012.half0224Plan⟩⟩, -- case0149
  ⟨75, 1, .bounds ⟨GramData.Block012.half0225, GramData.Block012.half0225Geometry, HalfGeometryData.Block012.half0225, HalfGeometryData.Block012.half0225Plan⟩ ⟨GramData.Block012.half0226, GramData.Block012.half0226Geometry, HalfGeometryData.Block012.half0226, HalfGeometryData.Block012.half0226Plan⟩⟩, -- case0150
  ⟨75, 2, .bounds ⟨GramData.Block012.half0225, GramData.Block012.half0225Geometry, HalfGeometryData.Block012.half0225, HalfGeometryData.Block012.half0225Plan⟩ ⟨GramData.Block012.half0227, GramData.Block012.half0227Geometry, HalfGeometryData.Block012.half0227, HalfGeometryData.Block012.half0227Plan⟩⟩, -- case0151
  ⟨76, 1, .bounds ⟨GramData.Block012.half0228, GramData.Block012.half0228Geometry, HalfGeometryData.Block012.half0228, HalfGeometryData.Block012.half0228Plan⟩ ⟨GramData.Block013.half0229, GramData.Block013.half0229Geometry, HalfGeometryData.Block013.half0229, HalfGeometryData.Block013.half0229Plan⟩⟩, -- case0152
  ⟨76, 2, .bounds ⟨GramData.Block012.half0228, GramData.Block012.half0228Geometry, HalfGeometryData.Block012.half0228, HalfGeometryData.Block012.half0228Plan⟩ ⟨GramData.Block013.half0230, GramData.Block013.half0230Geometry, HalfGeometryData.Block013.half0230, HalfGeometryData.Block013.half0230Plan⟩⟩, -- case0153
  ⟨77, 1, .bounds ⟨GramData.Block013.half0231, GramData.Block013.half0231Geometry, HalfGeometryData.Block013.half0231, HalfGeometryData.Block013.half0231Plan⟩ ⟨GramData.Block013.half0232, GramData.Block013.half0232Geometry, HalfGeometryData.Block013.half0232, HalfGeometryData.Block013.half0232Plan⟩⟩, -- case0154
  ⟨77, 2, .bounds ⟨GramData.Block013.half0231, GramData.Block013.half0231Geometry, HalfGeometryData.Block013.half0231, HalfGeometryData.Block013.half0231Plan⟩ ⟨GramData.Block013.half0233, GramData.Block013.half0233Geometry, HalfGeometryData.Block013.half0233, HalfGeometryData.Block013.half0233Plan⟩⟩, -- case0155
  ⟨78, 1, .bounds ⟨GramData.Block013.half0234, GramData.Block013.half0234Geometry, HalfGeometryData.Block013.half0234, HalfGeometryData.Block013.half0234Plan⟩ ⟨GramData.Block013.half0235, GramData.Block013.half0235Geometry, HalfGeometryData.Block013.half0235, HalfGeometryData.Block013.half0235Plan⟩⟩, -- case0156
  ⟨78, 2, .bounds ⟨GramData.Block013.half0234, GramData.Block013.half0234Geometry, HalfGeometryData.Block013.half0234, HalfGeometryData.Block013.half0234Plan⟩ ⟨GramData.Block013.half0236, GramData.Block013.half0236Geometry, HalfGeometryData.Block013.half0236, HalfGeometryData.Block013.half0236Plan⟩⟩, -- case0157
  ⟨79, 1, .bounds ⟨GramData.Block013.half0237, GramData.Block013.half0237Geometry, HalfGeometryData.Block013.half0237, HalfGeometryData.Block013.half0237Plan⟩ ⟨GramData.Block013.half0238, GramData.Block013.half0238Geometry, HalfGeometryData.Block013.half0238, HalfGeometryData.Block013.half0238Plan⟩⟩, -- case0158
  ⟨79, 2, .bounds ⟨GramData.Block013.half0237, GramData.Block013.half0237Geometry, HalfGeometryData.Block013.half0237, HalfGeometryData.Block013.half0237Plan⟩ ⟨GramData.Block013.half0239, GramData.Block013.half0239Geometry, HalfGeometryData.Block013.half0239, HalfGeometryData.Block013.half0239Plan⟩⟩ -- case0159
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, Branch.sourceCheck, Bool.and_self, Entry.fullCheck, HalfGeometryData.Entry.check,
    GramData.Block012.half0216_check, GramData.Block012.half0216_role_check,
    HalfGeometryData.Block012.half0216_check, HalfGeometryData.Block012.half0216_plan_check,
    GramData.Block012.half0217_check, GramData.Block012.half0217_role_check,
    HalfGeometryData.Block012.half0217_check, HalfGeometryData.Block012.half0217_plan_check,
    GramData.Block012.half0218_check, GramData.Block012.half0218_role_check,
    HalfGeometryData.Block012.half0218_check, HalfGeometryData.Block012.half0218_plan_check,
    GramData.Block012.half0219_check, GramData.Block012.half0219_role_check,
    HalfGeometryData.Block012.half0219_check, HalfGeometryData.Block012.half0219_plan_check,
    GramData.Block012.half0220_check, GramData.Block012.half0220_role_check,
    HalfGeometryData.Block012.half0220_check, HalfGeometryData.Block012.half0220_plan_check,
    GramData.Block012.half0221_check, GramData.Block012.half0221_role_check,
    HalfGeometryData.Block012.half0221_check, HalfGeometryData.Block012.half0221_plan_check,
    GramData.Block012.half0222_check, GramData.Block012.half0222_role_check,
    HalfGeometryData.Block012.half0222_check, HalfGeometryData.Block012.half0222_plan_check,
    GramData.Block012.half0223_check, GramData.Block012.half0223_role_check,
    HalfGeometryData.Block012.half0223_check, HalfGeometryData.Block012.half0223_plan_check,
    GramData.Block012.half0224_check, GramData.Block012.half0224_role_check,
    HalfGeometryData.Block012.half0224_check, HalfGeometryData.Block012.half0224_plan_check,
    GramData.Block012.half0225_check, GramData.Block012.half0225_role_check,
    HalfGeometryData.Block012.half0225_check, HalfGeometryData.Block012.half0225_plan_check,
    GramData.Block012.half0226_check, GramData.Block012.half0226_role_check,
    HalfGeometryData.Block012.half0226_check, HalfGeometryData.Block012.half0226_plan_check,
    GramData.Block012.half0227_check, GramData.Block012.half0227_role_check,
    HalfGeometryData.Block012.half0227_check, HalfGeometryData.Block012.half0227_plan_check,
    GramData.Block012.half0228_check, GramData.Block012.half0228_role_check,
    HalfGeometryData.Block012.half0228_check, HalfGeometryData.Block012.half0228_plan_check,
    GramData.Block013.half0229_check, GramData.Block013.half0229_role_check,
    HalfGeometryData.Block013.half0229_check, HalfGeometryData.Block013.half0229_plan_check,
    GramData.Block013.half0230_check, GramData.Block013.half0230_role_check,
    HalfGeometryData.Block013.half0230_check, HalfGeometryData.Block013.half0230_plan_check,
    GramData.Block013.half0231_check, GramData.Block013.half0231_role_check,
    HalfGeometryData.Block013.half0231_check, HalfGeometryData.Block013.half0231_plan_check,
    GramData.Block013.half0232_check, GramData.Block013.half0232_role_check,
    HalfGeometryData.Block013.half0232_check, HalfGeometryData.Block013.half0232_plan_check,
    GramData.Block013.half0233_check, GramData.Block013.half0233_role_check,
    HalfGeometryData.Block013.half0233_check, HalfGeometryData.Block013.half0233_plan_check,
    GramData.Block013.half0234_check, GramData.Block013.half0234_role_check,
    HalfGeometryData.Block013.half0234_check, HalfGeometryData.Block013.half0234_plan_check,
    GramData.Block013.half0235_check, GramData.Block013.half0235_role_check,
    HalfGeometryData.Block013.half0235_check, HalfGeometryData.Block013.half0235_plan_check,
    GramData.Block013.half0236_check, GramData.Block013.half0236_role_check,
    HalfGeometryData.Block013.half0236_check, HalfGeometryData.Block013.half0236_plan_check,
    GramData.Block013.half0237_check, GramData.Block013.half0237_role_check,
    HalfGeometryData.Block013.half0237_check, HalfGeometryData.Block013.half0237_plan_check,
    GramData.Block013.half0238_check, GramData.Block013.half0238_role_check,
    HalfGeometryData.Block013.half0238_check, HalfGeometryData.Block013.half0238_plan_check,
    GramData.Block013.half0239_check, GramData.Block013.half0239_role_check,
    HalfGeometryData.Block013.half0239_check, HalfGeometryData.Block013.half0239_plan_check]

theorem actual_check : actual.all Case.check = true :=
  Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Hexagon.HalfSelectionData.Block009
