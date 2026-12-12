module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block012
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block013
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block009
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨72, 1, .bounds ⟨GramData.Hexagon.Block012.half0216, GramData.Hexagon.Block012.half0216Geometry, HalfGeometryData.Hexagon.Block012.half0216, HalfGeometryData.Hexagon.Block012.half0216Plan⟩ ⟨GramData.Hexagon.Block012.half0217, GramData.Hexagon.Block012.half0217Geometry, HalfGeometryData.Hexagon.Block012.half0217, HalfGeometryData.Hexagon.Block012.half0217Plan⟩⟩, -- case0144
  ⟨72, 2, .bounds ⟨GramData.Hexagon.Block012.half0216, GramData.Hexagon.Block012.half0216Geometry, HalfGeometryData.Hexagon.Block012.half0216, HalfGeometryData.Hexagon.Block012.half0216Plan⟩ ⟨GramData.Hexagon.Block012.half0218, GramData.Hexagon.Block012.half0218Geometry, HalfGeometryData.Hexagon.Block012.half0218, HalfGeometryData.Hexagon.Block012.half0218Plan⟩⟩, -- case0145
  ⟨73, 1, .bounds ⟨GramData.Hexagon.Block012.half0219, GramData.Hexagon.Block012.half0219Geometry, HalfGeometryData.Hexagon.Block012.half0219, HalfGeometryData.Hexagon.Block012.half0219Plan⟩ ⟨GramData.Hexagon.Block012.half0220, GramData.Hexagon.Block012.half0220Geometry, HalfGeometryData.Hexagon.Block012.half0220, HalfGeometryData.Hexagon.Block012.half0220Plan⟩⟩, -- case0146
  ⟨73, 2, .bounds ⟨GramData.Hexagon.Block012.half0219, GramData.Hexagon.Block012.half0219Geometry, HalfGeometryData.Hexagon.Block012.half0219, HalfGeometryData.Hexagon.Block012.half0219Plan⟩ ⟨GramData.Hexagon.Block012.half0221, GramData.Hexagon.Block012.half0221Geometry, HalfGeometryData.Hexagon.Block012.half0221, HalfGeometryData.Hexagon.Block012.half0221Plan⟩⟩, -- case0147
  ⟨74, 1, .bounds ⟨GramData.Hexagon.Block012.half0222, GramData.Hexagon.Block012.half0222Geometry, HalfGeometryData.Hexagon.Block012.half0222, HalfGeometryData.Hexagon.Block012.half0222Plan⟩ ⟨GramData.Hexagon.Block012.half0223, GramData.Hexagon.Block012.half0223Geometry, HalfGeometryData.Hexagon.Block012.half0223, HalfGeometryData.Hexagon.Block012.half0223Plan⟩⟩, -- case0148
  ⟨74, 2, .bounds ⟨GramData.Hexagon.Block012.half0222, GramData.Hexagon.Block012.half0222Geometry, HalfGeometryData.Hexagon.Block012.half0222, HalfGeometryData.Hexagon.Block012.half0222Plan⟩ ⟨GramData.Hexagon.Block012.half0224, GramData.Hexagon.Block012.half0224Geometry, HalfGeometryData.Hexagon.Block012.half0224, HalfGeometryData.Hexagon.Block012.half0224Plan⟩⟩, -- case0149
  ⟨75, 1, .bounds ⟨GramData.Hexagon.Block012.half0225, GramData.Hexagon.Block012.half0225Geometry, HalfGeometryData.Hexagon.Block012.half0225, HalfGeometryData.Hexagon.Block012.half0225Plan⟩ ⟨GramData.Hexagon.Block012.half0226, GramData.Hexagon.Block012.half0226Geometry, HalfGeometryData.Hexagon.Block012.half0226, HalfGeometryData.Hexagon.Block012.half0226Plan⟩⟩, -- case0150
  ⟨75, 2, .bounds ⟨GramData.Hexagon.Block012.half0225, GramData.Hexagon.Block012.half0225Geometry, HalfGeometryData.Hexagon.Block012.half0225, HalfGeometryData.Hexagon.Block012.half0225Plan⟩ ⟨GramData.Hexagon.Block012.half0227, GramData.Hexagon.Block012.half0227Geometry, HalfGeometryData.Hexagon.Block012.half0227, HalfGeometryData.Hexagon.Block012.half0227Plan⟩⟩, -- case0151
  ⟨76, 1, .bounds ⟨GramData.Hexagon.Block012.half0228, GramData.Hexagon.Block012.half0228Geometry, HalfGeometryData.Hexagon.Block012.half0228, HalfGeometryData.Hexagon.Block012.half0228Plan⟩ ⟨GramData.Hexagon.Block013.half0229, GramData.Hexagon.Block013.half0229Geometry, HalfGeometryData.Hexagon.Block013.half0229, HalfGeometryData.Hexagon.Block013.half0229Plan⟩⟩, -- case0152
  ⟨76, 2, .bounds ⟨GramData.Hexagon.Block012.half0228, GramData.Hexagon.Block012.half0228Geometry, HalfGeometryData.Hexagon.Block012.half0228, HalfGeometryData.Hexagon.Block012.half0228Plan⟩ ⟨GramData.Hexagon.Block013.half0230, GramData.Hexagon.Block013.half0230Geometry, HalfGeometryData.Hexagon.Block013.half0230, HalfGeometryData.Hexagon.Block013.half0230Plan⟩⟩, -- case0153
  ⟨77, 1, .bounds ⟨GramData.Hexagon.Block013.half0231, GramData.Hexagon.Block013.half0231Geometry, HalfGeometryData.Hexagon.Block013.half0231, HalfGeometryData.Hexagon.Block013.half0231Plan⟩ ⟨GramData.Hexagon.Block013.half0232, GramData.Hexagon.Block013.half0232Geometry, HalfGeometryData.Hexagon.Block013.half0232, HalfGeometryData.Hexagon.Block013.half0232Plan⟩⟩, -- case0154
  ⟨77, 2, .bounds ⟨GramData.Hexagon.Block013.half0231, GramData.Hexagon.Block013.half0231Geometry, HalfGeometryData.Hexagon.Block013.half0231, HalfGeometryData.Hexagon.Block013.half0231Plan⟩ ⟨GramData.Hexagon.Block013.half0233, GramData.Hexagon.Block013.half0233Geometry, HalfGeometryData.Hexagon.Block013.half0233, HalfGeometryData.Hexagon.Block013.half0233Plan⟩⟩, -- case0155
  ⟨78, 1, .bounds ⟨GramData.Hexagon.Block013.half0234, GramData.Hexagon.Block013.half0234Geometry, HalfGeometryData.Hexagon.Block013.half0234, HalfGeometryData.Hexagon.Block013.half0234Plan⟩ ⟨GramData.Hexagon.Block013.half0235, GramData.Hexagon.Block013.half0235Geometry, HalfGeometryData.Hexagon.Block013.half0235, HalfGeometryData.Hexagon.Block013.half0235Plan⟩⟩, -- case0156
  ⟨78, 2, .bounds ⟨GramData.Hexagon.Block013.half0234, GramData.Hexagon.Block013.half0234Geometry, HalfGeometryData.Hexagon.Block013.half0234, HalfGeometryData.Hexagon.Block013.half0234Plan⟩ ⟨GramData.Hexagon.Block013.half0236, GramData.Hexagon.Block013.half0236Geometry, HalfGeometryData.Hexagon.Block013.half0236, HalfGeometryData.Hexagon.Block013.half0236Plan⟩⟩, -- case0157
  ⟨79, 1, .bounds ⟨GramData.Hexagon.Block013.half0237, GramData.Hexagon.Block013.half0237Geometry, HalfGeometryData.Hexagon.Block013.half0237, HalfGeometryData.Hexagon.Block013.half0237Plan⟩ ⟨GramData.Hexagon.Block013.half0238, GramData.Hexagon.Block013.half0238Geometry, HalfGeometryData.Hexagon.Block013.half0238, HalfGeometryData.Hexagon.Block013.half0238Plan⟩⟩, -- case0158
  ⟨79, 2, .bounds ⟨GramData.Hexagon.Block013.half0237, GramData.Hexagon.Block013.half0237Geometry, HalfGeometryData.Hexagon.Block013.half0237, HalfGeometryData.Hexagon.Block013.half0237Plan⟩ ⟨GramData.Hexagon.Block013.half0239, GramData.Hexagon.Block013.half0239Geometry, HalfGeometryData.Hexagon.Block013.half0239, HalfGeometryData.Hexagon.Block013.half0239Plan⟩⟩ -- case0159
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block012.half0216_check, GramData.Hexagon.Block012.half0216_role_check,
    HalfGeometryData.Hexagon.Block012.half0216_check, HalfGeometryData.Hexagon.Block012.half0216_plan_check,
    GramData.Hexagon.Block012.half0217_check, GramData.Hexagon.Block012.half0217_role_check,
    HalfGeometryData.Hexagon.Block012.half0217_check, HalfGeometryData.Hexagon.Block012.half0217_plan_check,
    GramData.Hexagon.Block012.half0218_check, GramData.Hexagon.Block012.half0218_role_check,
    HalfGeometryData.Hexagon.Block012.half0218_check, HalfGeometryData.Hexagon.Block012.half0218_plan_check,
    GramData.Hexagon.Block012.half0219_check, GramData.Hexagon.Block012.half0219_role_check,
    HalfGeometryData.Hexagon.Block012.half0219_check, HalfGeometryData.Hexagon.Block012.half0219_plan_check,
    GramData.Hexagon.Block012.half0220_check, GramData.Hexagon.Block012.half0220_role_check,
    HalfGeometryData.Hexagon.Block012.half0220_check, HalfGeometryData.Hexagon.Block012.half0220_plan_check,
    GramData.Hexagon.Block012.half0221_check, GramData.Hexagon.Block012.half0221_role_check,
    HalfGeometryData.Hexagon.Block012.half0221_check, HalfGeometryData.Hexagon.Block012.half0221_plan_check,
    GramData.Hexagon.Block012.half0222_check, GramData.Hexagon.Block012.half0222_role_check,
    HalfGeometryData.Hexagon.Block012.half0222_check, HalfGeometryData.Hexagon.Block012.half0222_plan_check,
    GramData.Hexagon.Block012.half0223_check, GramData.Hexagon.Block012.half0223_role_check,
    HalfGeometryData.Hexagon.Block012.half0223_check, HalfGeometryData.Hexagon.Block012.half0223_plan_check,
    GramData.Hexagon.Block012.half0224_check, GramData.Hexagon.Block012.half0224_role_check,
    HalfGeometryData.Hexagon.Block012.half0224_check, HalfGeometryData.Hexagon.Block012.half0224_plan_check,
    GramData.Hexagon.Block012.half0225_check, GramData.Hexagon.Block012.half0225_role_check,
    HalfGeometryData.Hexagon.Block012.half0225_check, HalfGeometryData.Hexagon.Block012.half0225_plan_check,
    GramData.Hexagon.Block012.half0226_check, GramData.Hexagon.Block012.half0226_role_check,
    HalfGeometryData.Hexagon.Block012.half0226_check, HalfGeometryData.Hexagon.Block012.half0226_plan_check,
    GramData.Hexagon.Block012.half0227_check, GramData.Hexagon.Block012.half0227_role_check,
    HalfGeometryData.Hexagon.Block012.half0227_check, HalfGeometryData.Hexagon.Block012.half0227_plan_check,
    GramData.Hexagon.Block012.half0228_check, GramData.Hexagon.Block012.half0228_role_check,
    HalfGeometryData.Hexagon.Block012.half0228_check, HalfGeometryData.Hexagon.Block012.half0228_plan_check,
    GramData.Hexagon.Block013.half0229_check, GramData.Hexagon.Block013.half0229_role_check,
    HalfGeometryData.Hexagon.Block013.half0229_check, HalfGeometryData.Hexagon.Block013.half0229_plan_check,
    GramData.Hexagon.Block013.half0230_check, GramData.Hexagon.Block013.half0230_role_check,
    HalfGeometryData.Hexagon.Block013.half0230_check, HalfGeometryData.Hexagon.Block013.half0230_plan_check,
    GramData.Hexagon.Block013.half0231_check, GramData.Hexagon.Block013.half0231_role_check,
    HalfGeometryData.Hexagon.Block013.half0231_check, HalfGeometryData.Hexagon.Block013.half0231_plan_check,
    GramData.Hexagon.Block013.half0232_check, GramData.Hexagon.Block013.half0232_role_check,
    HalfGeometryData.Hexagon.Block013.half0232_check, HalfGeometryData.Hexagon.Block013.half0232_plan_check,
    GramData.Hexagon.Block013.half0233_check, GramData.Hexagon.Block013.half0233_role_check,
    HalfGeometryData.Hexagon.Block013.half0233_check, HalfGeometryData.Hexagon.Block013.half0233_plan_check,
    GramData.Hexagon.Block013.half0234_check, GramData.Hexagon.Block013.half0234_role_check,
    HalfGeometryData.Hexagon.Block013.half0234_check, HalfGeometryData.Hexagon.Block013.half0234_plan_check,
    GramData.Hexagon.Block013.half0235_check, GramData.Hexagon.Block013.half0235_role_check,
    HalfGeometryData.Hexagon.Block013.half0235_check, HalfGeometryData.Hexagon.Block013.half0235_plan_check,
    GramData.Hexagon.Block013.half0236_check, GramData.Hexagon.Block013.half0236_role_check,
    HalfGeometryData.Hexagon.Block013.half0236_check, HalfGeometryData.Hexagon.Block013.half0236_plan_check,
    GramData.Hexagon.Block013.half0237_check, GramData.Hexagon.Block013.half0237_role_check,
    HalfGeometryData.Hexagon.Block013.half0237_check, HalfGeometryData.Hexagon.Block013.half0237_plan_check,
    GramData.Hexagon.Block013.half0238_check, GramData.Hexagon.Block013.half0238_role_check,
    HalfGeometryData.Hexagon.Block013.half0238_check, HalfGeometryData.Hexagon.Block013.half0238_plan_check,
    GramData.Hexagon.Block013.half0239_check, GramData.Hexagon.Block013.half0239_role_check,
    HalfGeometryData.Hexagon.Block013.half0239_check, HalfGeometryData.Hexagon.Block013.half0239_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block009
