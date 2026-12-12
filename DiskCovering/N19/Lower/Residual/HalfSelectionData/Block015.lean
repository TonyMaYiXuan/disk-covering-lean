module

public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block021
public import DiskCovering.N19.Lower.Residual.HalfGeometryData.Block022
public import DiskCovering.N19.Lower.Residual.HalfSelectionCheck

@[expose] public section

/-! Checked pairings in original row order. -/
namespace DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block015
open DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def actual : List Case := [
  ⟨120, 1, .bounds ⟨GramData.Hexagon.Block021.half0360, GramData.Hexagon.Block021.half0360Geometry, HalfGeometryData.Hexagon.Block021.half0360, HalfGeometryData.Hexagon.Block021.half0360Plan⟩ ⟨GramData.Hexagon.Block021.half0361, GramData.Hexagon.Block021.half0361Geometry, HalfGeometryData.Hexagon.Block021.half0361, HalfGeometryData.Hexagon.Block021.half0361Plan⟩⟩, -- case0240
  ⟨120, 2, .bounds ⟨GramData.Hexagon.Block021.half0360, GramData.Hexagon.Block021.half0360Geometry, HalfGeometryData.Hexagon.Block021.half0360, HalfGeometryData.Hexagon.Block021.half0360Plan⟩ ⟨GramData.Hexagon.Block021.half0362, GramData.Hexagon.Block021.half0362Geometry, HalfGeometryData.Hexagon.Block021.half0362, HalfGeometryData.Hexagon.Block021.half0362Plan⟩⟩, -- case0241
  ⟨121, 1, .bounds ⟨GramData.Hexagon.Block021.half0363, GramData.Hexagon.Block021.half0363Geometry, HalfGeometryData.Hexagon.Block021.half0363, HalfGeometryData.Hexagon.Block021.half0363Plan⟩ ⟨GramData.Hexagon.Block021.half0364, GramData.Hexagon.Block021.half0364Geometry, HalfGeometryData.Hexagon.Block021.half0364, HalfGeometryData.Hexagon.Block021.half0364Plan⟩⟩, -- case0242
  ⟨121, 2, .bounds ⟨GramData.Hexagon.Block021.half0363, GramData.Hexagon.Block021.half0363Geometry, HalfGeometryData.Hexagon.Block021.half0363, HalfGeometryData.Hexagon.Block021.half0363Plan⟩ ⟨GramData.Hexagon.Block021.half0365, GramData.Hexagon.Block021.half0365Geometry, HalfGeometryData.Hexagon.Block021.half0365, HalfGeometryData.Hexagon.Block021.half0365Plan⟩⟩, -- case0243
  ⟨122, 1, .bounds ⟨GramData.Hexagon.Block021.half0366, GramData.Hexagon.Block021.half0366Geometry, HalfGeometryData.Hexagon.Block021.half0366, HalfGeometryData.Hexagon.Block021.half0366Plan⟩ ⟨GramData.Hexagon.Block021.half0367, GramData.Hexagon.Block021.half0367Geometry, HalfGeometryData.Hexagon.Block021.half0367, HalfGeometryData.Hexagon.Block021.half0367Plan⟩⟩, -- case0244
  ⟨122, 2, .bounds ⟨GramData.Hexagon.Block021.half0366, GramData.Hexagon.Block021.half0366Geometry, HalfGeometryData.Hexagon.Block021.half0366, HalfGeometryData.Hexagon.Block021.half0366Plan⟩ ⟨GramData.Hexagon.Block021.half0368, GramData.Hexagon.Block021.half0368Geometry, HalfGeometryData.Hexagon.Block021.half0368, HalfGeometryData.Hexagon.Block021.half0368Plan⟩⟩, -- case0245
  ⟨123, 1, .bounds ⟨GramData.Hexagon.Block021.half0369, GramData.Hexagon.Block021.half0369Geometry, HalfGeometryData.Hexagon.Block021.half0369, HalfGeometryData.Hexagon.Block021.half0369Plan⟩ ⟨GramData.Hexagon.Block021.half0370, GramData.Hexagon.Block021.half0370Geometry, HalfGeometryData.Hexagon.Block021.half0370, HalfGeometryData.Hexagon.Block021.half0370Plan⟩⟩, -- case0246
  ⟨123, 2, .bounds ⟨GramData.Hexagon.Block021.half0369, GramData.Hexagon.Block021.half0369Geometry, HalfGeometryData.Hexagon.Block021.half0369, HalfGeometryData.Hexagon.Block021.half0369Plan⟩ ⟨GramData.Hexagon.Block021.half0371, GramData.Hexagon.Block021.half0371Geometry, HalfGeometryData.Hexagon.Block021.half0371, HalfGeometryData.Hexagon.Block021.half0371Plan⟩⟩, -- case0247
  ⟨124, 1, .bounds ⟨GramData.Hexagon.Block021.half0372, GramData.Hexagon.Block021.half0372Geometry, HalfGeometryData.Hexagon.Block021.half0372, HalfGeometryData.Hexagon.Block021.half0372Plan⟩ ⟨GramData.Hexagon.Block021.half0373, GramData.Hexagon.Block021.half0373Geometry, HalfGeometryData.Hexagon.Block021.half0373, HalfGeometryData.Hexagon.Block021.half0373Plan⟩⟩, -- case0248
  ⟨124, 2, .bounds ⟨GramData.Hexagon.Block021.half0372, GramData.Hexagon.Block021.half0372Geometry, HalfGeometryData.Hexagon.Block021.half0372, HalfGeometryData.Hexagon.Block021.half0372Plan⟩ ⟨GramData.Hexagon.Block021.half0374, GramData.Hexagon.Block021.half0374Geometry, HalfGeometryData.Hexagon.Block021.half0374, HalfGeometryData.Hexagon.Block021.half0374Plan⟩⟩, -- case0249
  ⟨125, 1, .bounds ⟨GramData.Hexagon.Block021.half0375, GramData.Hexagon.Block021.half0375Geometry, HalfGeometryData.Hexagon.Block021.half0375, HalfGeometryData.Hexagon.Block021.half0375Plan⟩ ⟨GramData.Hexagon.Block022.half0376, GramData.Hexagon.Block022.half0376Geometry, HalfGeometryData.Hexagon.Block022.half0376, HalfGeometryData.Hexagon.Block022.half0376Plan⟩⟩, -- case0250
  ⟨125, 2, .bounds ⟨GramData.Hexagon.Block021.half0375, GramData.Hexagon.Block021.half0375Geometry, HalfGeometryData.Hexagon.Block021.half0375, HalfGeometryData.Hexagon.Block021.half0375Plan⟩ ⟨GramData.Hexagon.Block022.half0377, GramData.Hexagon.Block022.half0377Geometry, HalfGeometryData.Hexagon.Block022.half0377, HalfGeometryData.Hexagon.Block022.half0377Plan⟩⟩, -- case0251
  ⟨126, 1, .bounds ⟨GramData.Hexagon.Block022.half0378, GramData.Hexagon.Block022.half0378Geometry, HalfGeometryData.Hexagon.Block022.half0378, HalfGeometryData.Hexagon.Block022.half0378Plan⟩ ⟨GramData.Hexagon.Block022.half0379, GramData.Hexagon.Block022.half0379Geometry, HalfGeometryData.Hexagon.Block022.half0379, HalfGeometryData.Hexagon.Block022.half0379Plan⟩⟩, -- case0252
  ⟨126, 2, .bounds ⟨GramData.Hexagon.Block022.half0378, GramData.Hexagon.Block022.half0378Geometry, HalfGeometryData.Hexagon.Block022.half0378, HalfGeometryData.Hexagon.Block022.half0378Plan⟩ ⟨GramData.Hexagon.Block022.half0380, GramData.Hexagon.Block022.half0380Geometry, HalfGeometryData.Hexagon.Block022.half0380, HalfGeometryData.Hexagon.Block022.half0380Plan⟩⟩, -- case0253
  ⟨127, 1, .bounds ⟨GramData.Hexagon.Block022.half0381, GramData.Hexagon.Block022.half0381Geometry, HalfGeometryData.Hexagon.Block022.half0381, HalfGeometryData.Hexagon.Block022.half0381Plan⟩ ⟨GramData.Hexagon.Block022.half0382, GramData.Hexagon.Block022.half0382Geometry, HalfGeometryData.Hexagon.Block022.half0382, HalfGeometryData.Hexagon.Block022.half0382Plan⟩⟩, -- case0254
  ⟨127, 2, .bounds ⟨GramData.Hexagon.Block022.half0381, GramData.Hexagon.Block022.half0381Geometry, HalfGeometryData.Hexagon.Block022.half0381, HalfGeometryData.Hexagon.Block022.half0381Plan⟩ ⟨GramData.Hexagon.Block022.half0383, GramData.Hexagon.Block022.half0383Geometry, HalfGeometryData.Hexagon.Block022.half0383, HalfGeometryData.Hexagon.Block022.half0383Plan⟩⟩ -- case0255
]

private theorem sources_checked :
    actual.all (fun c => c.branch.sourceCheck) = true := by
  simp only [actual, List.all_cons, List.all_nil, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Branch.sourceCheck, Bool.and_self, DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Entry.fullCheck, HalfGeometryData.Hexagon.Entry.check,
    GramData.Hexagon.Block021.half0360_check, GramData.Hexagon.Block021.half0360_role_check,
    HalfGeometryData.Hexagon.Block021.half0360_check, HalfGeometryData.Hexagon.Block021.half0360_plan_check,
    GramData.Hexagon.Block021.half0361_check, GramData.Hexagon.Block021.half0361_role_check,
    HalfGeometryData.Hexagon.Block021.half0361_check, HalfGeometryData.Hexagon.Block021.half0361_plan_check,
    GramData.Hexagon.Block021.half0362_check, GramData.Hexagon.Block021.half0362_role_check,
    HalfGeometryData.Hexagon.Block021.half0362_check, HalfGeometryData.Hexagon.Block021.half0362_plan_check,
    GramData.Hexagon.Block021.half0363_check, GramData.Hexagon.Block021.half0363_role_check,
    HalfGeometryData.Hexagon.Block021.half0363_check, HalfGeometryData.Hexagon.Block021.half0363_plan_check,
    GramData.Hexagon.Block021.half0364_check, GramData.Hexagon.Block021.half0364_role_check,
    HalfGeometryData.Hexagon.Block021.half0364_check, HalfGeometryData.Hexagon.Block021.half0364_plan_check,
    GramData.Hexagon.Block021.half0365_check, GramData.Hexagon.Block021.half0365_role_check,
    HalfGeometryData.Hexagon.Block021.half0365_check, HalfGeometryData.Hexagon.Block021.half0365_plan_check,
    GramData.Hexagon.Block021.half0366_check, GramData.Hexagon.Block021.half0366_role_check,
    HalfGeometryData.Hexagon.Block021.half0366_check, HalfGeometryData.Hexagon.Block021.half0366_plan_check,
    GramData.Hexagon.Block021.half0367_check, GramData.Hexagon.Block021.half0367_role_check,
    HalfGeometryData.Hexagon.Block021.half0367_check, HalfGeometryData.Hexagon.Block021.half0367_plan_check,
    GramData.Hexagon.Block021.half0368_check, GramData.Hexagon.Block021.half0368_role_check,
    HalfGeometryData.Hexagon.Block021.half0368_check, HalfGeometryData.Hexagon.Block021.half0368_plan_check,
    GramData.Hexagon.Block021.half0369_check, GramData.Hexagon.Block021.half0369_role_check,
    HalfGeometryData.Hexagon.Block021.half0369_check, HalfGeometryData.Hexagon.Block021.half0369_plan_check,
    GramData.Hexagon.Block021.half0370_check, GramData.Hexagon.Block021.half0370_role_check,
    HalfGeometryData.Hexagon.Block021.half0370_check, HalfGeometryData.Hexagon.Block021.half0370_plan_check,
    GramData.Hexagon.Block021.half0371_check, GramData.Hexagon.Block021.half0371_role_check,
    HalfGeometryData.Hexagon.Block021.half0371_check, HalfGeometryData.Hexagon.Block021.half0371_plan_check,
    GramData.Hexagon.Block021.half0372_check, GramData.Hexagon.Block021.half0372_role_check,
    HalfGeometryData.Hexagon.Block021.half0372_check, HalfGeometryData.Hexagon.Block021.half0372_plan_check,
    GramData.Hexagon.Block021.half0373_check, GramData.Hexagon.Block021.half0373_role_check,
    HalfGeometryData.Hexagon.Block021.half0373_check, HalfGeometryData.Hexagon.Block021.half0373_plan_check,
    GramData.Hexagon.Block021.half0374_check, GramData.Hexagon.Block021.half0374_role_check,
    HalfGeometryData.Hexagon.Block021.half0374_check, HalfGeometryData.Hexagon.Block021.half0374_plan_check,
    GramData.Hexagon.Block021.half0375_check, GramData.Hexagon.Block021.half0375_role_check,
    HalfGeometryData.Hexagon.Block021.half0375_check, HalfGeometryData.Hexagon.Block021.half0375_plan_check,
    GramData.Hexagon.Block022.half0376_check, GramData.Hexagon.Block022.half0376_role_check,
    HalfGeometryData.Hexagon.Block022.half0376_check, HalfGeometryData.Hexagon.Block022.half0376_plan_check,
    GramData.Hexagon.Block022.half0377_check, GramData.Hexagon.Block022.half0377_role_check,
    HalfGeometryData.Hexagon.Block022.half0377_check, HalfGeometryData.Hexagon.Block022.half0377_plan_check,
    GramData.Hexagon.Block022.half0378_check, GramData.Hexagon.Block022.half0378_role_check,
    HalfGeometryData.Hexagon.Block022.half0378_check, HalfGeometryData.Hexagon.Block022.half0378_plan_check,
    GramData.Hexagon.Block022.half0379_check, GramData.Hexagon.Block022.half0379_role_check,
    HalfGeometryData.Hexagon.Block022.half0379_check, HalfGeometryData.Hexagon.Block022.half0379_plan_check,
    GramData.Hexagon.Block022.half0380_check, GramData.Hexagon.Block022.half0380_role_check,
    HalfGeometryData.Hexagon.Block022.half0380_check, HalfGeometryData.Hexagon.Block022.half0380_plan_check,
    GramData.Hexagon.Block022.half0381_check, GramData.Hexagon.Block022.half0381_role_check,
    HalfGeometryData.Hexagon.Block022.half0381_check, HalfGeometryData.Hexagon.Block022.half0381_plan_check,
    GramData.Hexagon.Block022.half0382_check, GramData.Hexagon.Block022.half0382_role_check,
    HalfGeometryData.Hexagon.Block022.half0382_check, HalfGeometryData.Hexagon.Block022.half0382_plan_check,
    GramData.Hexagon.Block022.half0383_check, GramData.Hexagon.Block022.half0383_role_check,
    HalfGeometryData.Hexagon.Block022.half0383_check, HalfGeometryData.Hexagon.Block022.half0383_plan_check]

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.check = true :=
  DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case.all_check_of_parts sources_checked (by decide +kernel)

end DiskCovering.N19.Lower.Residual.HalfSelectionData.Hexagon.Block015
