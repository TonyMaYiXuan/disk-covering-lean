module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Upper.Expressions

@[expose] public section

namespace DiskCovering.N30.Upper

def siteExpr : Fin 30 → PairExpr := (fun _vidx : Fin 30 => (#[(.param 7, .param 8),
  (.param 9, .param 10),
  (.param 11, .param 12),
  (.rat 0, .param 13),
  (.minus (.param 11), .param 12),
  (.minus (.param 9), .param 10),
  (.minus (.param 7), .param 8),
  (.minus (.param 14), .rat 0),
  (.minus (.param 7), .minus (.param 8)),
  (.minus (.param 9), .minus (.param 10)),
  (.minus (.param 11), .minus (.param 12)),
  (.rat 0, .minus (.param 13)),
  (.param 11, .minus (.param 12)),
  (.param 9, .minus (.param 10)),
  (.param 7, .minus (.param 8)),
  (.param 14, .rat 0),
  (.param 0, .rat 0),
  (.rat 0, .param 1),
  (.minus (.param 0), .rat 0),
  (.rat 0, .minus (.param 1)),
  (.param 2, .param 3),
  (.param 4, .param 5),
  (.rat 0, .param 6),
  (.minus (.param 4), .param 5),
  (.minus (.param 2), .param 3),
  (.minus (.param 2), .minus (.param 3)),
  (.minus (.param 4), .minus (.param 5)),
  (.rat 0, .minus (.param 6)),
  (.param 4, .minus (.param 5)),
  (.param 2, .minus (.param 3))]).getD _vidx.val (.rat 0, .rat 0))

theorem site_binding (i : Fin 30) :
    pointAt Root.exactRoot (siteExpr i) = centers i := by
  fin_cases i <;> rfl

def siteFaces : Fin 42 → SiteFace := (fun _vidx : Fin 42 => (#[⟨14,29,13⟩,
  ⟨14,15,29⟩,
  ⟨20,15,0⟩,
  ⟨15,20,29⟩,
  ⟨9,25,8⟩,
  ⟨25,7,8⟩,
  ⟨19,16,17⟩,
  ⟨20,16,29⟩,
  ⟨16,21,17⟩,
  ⟨16,20,21⟩,
  ⟨18,19,17⟩,
  ⟨23,18,17⟩,
  ⟨29,28,13⟩,
  ⟨28,12,13⟩,
  ⟨16,28,29⟩,
  ⟨28,16,19⟩,
  ⟨22,2,3⟩,
  ⟨2,22,21⟩,
  ⟨4,22,3⟩,
  ⟨22,4,23⟩,
  ⟨21,22,17⟩,
  ⟨22,23,17⟩,
  ⟨1,2,21⟩,
  ⟨1,20,0⟩,
  ⟨20,1,21⟩,
  ⟨9,26,25⟩,
  ⟨26,18,25⟩,
  ⟨18,26,19⟩,
  ⟨10,26,9⟩,
  ⟨24,7,25⟩,
  ⟨18,24,25⟩,
  ⟨7,24,6⟩,
  ⟨24,18,23⟩,
  ⟨12,27,11⟩,
  ⟨28,27,12⟩,
  ⟨27,10,11⟩,
  ⟨27,26,10⟩,
  ⟨27,28,19⟩,
  ⟨26,27,19⟩,
  ⟨4,5,23⟩,
  ⟨24,5,6⟩,
  ⟨5,24,23⟩]).getD _vidx.val ⟨0, 0, 0⟩)

def slackFaceIndex : Fin 8 → Fin 42 := ![1,
  2,
  5,
  13,
  22,
  28,
  31,
  39]
def slackWitness : Fin 8 → PairExpr := ![(.rat (773331055411/1000000000000), .rat (-360787453/1953125000)),
  (.rat (773331055411/1000000000000), .rat (360787453/1953125000)),
  (.rat (-773331055411/1000000000000), .rat (-360787453/1953125000)),
  (.rat (394092028653/1000000000000), .rat (-597028161379/1000000000000)),
  (.rat (394092028653/1000000000000), .rat (597028161379/1000000000000)),
  (.rat (-394092028653/1000000000000), .rat (-597028161379/1000000000000)),
  (.rat (-773331055411/1000000000000), .rat (360787453/1953125000)),
  (.rat (-394092028653/1000000000000), .rat (597028161379/1000000000000))]

end DiskCovering.N30.Upper
