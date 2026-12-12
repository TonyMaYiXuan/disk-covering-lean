module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Upper.MidpointForm

@[expose] public section

namespace DiskCovering.N30.Upper

def gapFactor : Fin 3 → Formula := ![Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 1)) (.param 5)) (.param 5)) (.param 5)) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 1)) (.param 4)) (.param 4)) (.param 5))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 1)) (.param 1)) (.param 5)) (.param 5))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 1)) (.param 1)) (.param 4)) (.param 4))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 0)) (.param 4)) (.param 5)) (.param 5))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 0)) (.param 4)) (.param 4)) (.param 4))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-8/1)) (.param 0)) (.param 1)) (.param 4)) (.param 5))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (8/1)) (.param 0)) (.param 1)) (.param 1)) (.param 4))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (8/1)) (.param 0)) (.param 0)) (.param 4)) (.param 4))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 0)) (.param 0)) (.param 1)) (.param 5))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 0)) (.param 0)) (.param 1)) (.param 1))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 0)) (.param 0)) (.param 0)) (.param 4)),
  Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 6)) (.param 12)) (.param 12)) (.param 12)) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 6)) (.param 11)) (.param 11)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 6)) (.param 6)) (.param 12)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 6)) (.param 6)) (.param 11)) (.param 11))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 5)) (.param 12)) (.param 12)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 5)) (.param 11)) (.param 11)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 5)) (.param 6)) (.param 12)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 5)) (.param 6)) (.param 11)) (.param 11))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (8/1)) (.param 5)) (.param 6)) (.param 6)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (8/1)) (.param 5)) (.param 5)) (.param 12)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 5)) (.param 5)) (.param 6)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 5)) (.param 5)) (.param 6)) (.param 6))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 5)) (.param 5)) (.param 5)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 5)) (.param 5)) (.param 5)) (.param 6))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 4)) (.param 11)) (.param 12)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 4)) (.param 11)) (.param 11)) (.param 11))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-8/1)) (.param 4)) (.param 6)) (.param 11)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (8/1)) (.param 4)) (.param 6)) (.param 6)) (.param 11))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (16/1)) (.param 4)) (.param 5)) (.param 11)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-8/1)) (.param 4)) (.param 5)) (.param 6)) (.param 11))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 4)) (.param 5)) (.param 5)) (.param 11))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (8/1)) (.param 4)) (.param 4)) (.param 11)) (.param 11))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 4)) (.param 4)) (.param 6)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 4)) (.param 4)) (.param 6)) (.param 6))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 4)) (.param 4)) (.param 5)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 4)) (.param 4)) (.param 5)) (.param 6))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 4)) (.param 4)) (.param 4)) (.param 11)),
  Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.plus (Formula.times (Formula.times (Formula.rat (4/1)) (.param 12)) (.param 13)) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 12)) (.param 13)) (.param 15)) (.param 15))) (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 12)) (.param 12))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 12)) (.param 12)) (.param 15)) (.param 15))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 12)) (.param 12)) (.param 13)) (.param 13))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 12)) (.param 12)) (.param 12)) (.param 13))) (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 11)) (.param 11))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 11)) (.param 11)) (.param 15)) (.param 15))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (-4/1)) (.param 11)) (.param 11)) (.param 13)) (.param 13))) (Formula.times (Formula.times (Formula.times (Formula.times (Formula.rat (4/1)) (.param 11)) (.param 11)) (.param 12)) (.param 13))]
def derivativeFactor : Fin 3 → Formula := ![Formula.plus (Formula.times (Formula.rat (-4/1)) (.param 4)) (Formula.times (Formula.rat (4/1)) (.param 0)),
  Formula.plus (Formula.times (Formula.rat (4/1)) (.param 11)) (Formula.times (Formula.rat (-4/1)) (.param 4)),
  Formula.times (Formula.rat (-4/1)) (.param 11)]
def incidenceFactor : Fin 3 → Fin 3 → Formula := ![![Formula.rat (1/1),
  Formula.rat (1/1),
  Formula.rat (1/1)],
  ![Formula.rat (1/1),
  Formula.rat (1/1),
  Formula.rat (1/1)],
  ![Formula.rat (1/1),
  Formula.rat (1/1),
  Formula.rat (1/1)]]
def missingFace : Fin 10 → Fin 42 := ![6,
  10,
  16,
  18,
  20,
  21,
  33,
  35,
  37,
  38]
def missingWitness : Fin 10 → PairExpr := ![(Formula.plus (Formula.times (Formula.rat (-1/1)) (.param 15)) (Formula.times (Formula.rat (1/1)) (.param 0)),Formula.rat 0),
  (Formula.plus (Formula.times (Formula.rat (1/1)) (.param 15)) (Formula.times (Formula.rat (-1/1)) (.param 0)),Formula.rat 0),
  (Formula.plus (Formula.times (Formula.rat (-1/1)) (.param 15)) (Formula.times (Formula.rat (1/1)) (.param 11)),Formula.times (Formula.rat (1/1)) (.param 12)),
  (Formula.plus (Formula.times (Formula.rat (1/1)) (.param 15)) (Formula.times (Formula.rat (-1/1)) (.param 11)),Formula.times (Formula.rat (1/1)) (.param 12)),
  (Formula.plus (Formula.times (Formula.rat (-1/1)) (.param 15)) (Formula.times (Formula.rat (1/1)) (.param 4)),Formula.times (Formula.rat (1/1)) (.param 5)),
  (Formula.plus (Formula.times (Formula.rat (1/1)) (.param 15)) (Formula.times (Formula.rat (-1/1)) (.param 4)),Formula.times (Formula.rat (1/1)) (.param 5)),
  (Formula.plus (Formula.times (Formula.rat (-1/1)) (.param 15)) (Formula.times (Formula.rat (1/1)) (.param 11)),Formula.times (Formula.rat (-1/1)) (.param 12)),
  (Formula.plus (Formula.times (Formula.rat (1/1)) (.param 15)) (Formula.times (Formula.rat (-1/1)) (.param 11)),Formula.times (Formula.rat (-1/1)) (.param 12)),
  (Formula.plus (Formula.times (Formula.rat (-1/1)) (.param 15)) (Formula.times (Formula.rat (1/1)) (.param 4)),Formula.times (Formula.rat (-1/1)) (.param 5)),
  (Formula.plus (Formula.times (Formula.rat (1/1)) (.param 15)) (Formula.times (Formula.rat (-1/1)) (.param 4)),Formula.times (Formula.rat (-1/1)) (.param 5))]
def stationSites (k : Fin 3) : Fin 3 → Fin 30 := ![stationA k,stationB k,stationC k]
def distanceSource : Fin 10 → Fin 3 → Option (Fin 3 × Fin 3) := ![![some (0,0),
  some (0,2),
  some (0,0)],
  ![some (0,2),
  some (0,0),
  some (0,0)],
  ![some (1,0),
  some (0,2),
  some (2,0)],
  ![some (0,2),
  some (1,0),
  some (2,0)],
  ![some (0,2),
  some (1,1),
  some (0,1)],
  ![some (1,1),
  some (0,2),
  some (0,1)],
  ![some (0,2),
  some (1,0),
  some (2,0)],
  ![some (1,0),
  some (0,2),
  some (2,0)],
  ![some (1,1),
  some (0,2),
  some (0,1)],
  ![some (0,2),
  some (1,1),
  some (0,1)]]

end DiskCovering.N30.Upper
