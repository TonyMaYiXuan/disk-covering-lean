module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Upper.Contacts

@[expose] public section

namespace DiskCovering.N30.Upper

def stationVariable : Fin 3 → Root.Coord := ![1,6,13]
def stationLevel : Fin 3 → Root.Coord := ![4,2,9]
def stationRow : Fin 3 → Root.Coord := ![12,17,24]
def multiplier : Fin 3 → Root.Coord := ![20,18,25]
def stationA : Fin 3 → Fin 30 := ![16,2,2]
def stationB : Fin 3 → Fin 30 := ![21,21,3]
def stationC : Fin 3 → Fin 30 := ![17,22,3]

def pairNumerator (a b : PairExpr) : PairExpr :=
  (((loadExpr a).times b.2).diff ((loadExpr b).times a.2),
   ((loadExpr b).times a.1).diff ((loadExpr a).times b.1))

def triangleNumerator (a b c : PairExpr) : PairExpr :=
  let u := subExpr b a
  let v := subExpr c a
  let d := (Formula.rat 2).times (crossExpr u v)
  ((a.1.times d).plus (((normExpr u).times v.2).diff (u.2.times (normExpr v))),
   (a.2.times d).plus ((u.1.times (normExpr v)).diff (v.1.times (normExpr u))))

def stationDen (k : Fin 3) : Formula :=
  let a := siteExpr (stationA k)
  let b := siteExpr (stationB k)
  let c := siteExpr (stationC k)
  (Formula.rat 2).times (if k = 2 then crossExpr a b else orientExpr a b c)

def stationNumerator (k : Fin 3) : PairExpr :=
  let a := siteExpr (stationA k)
  let b := siteExpr (stationB k)
  let c := siteExpr (stationC k)
  if k = 2 then pairNumerator a b else triangleNumerator a b c

def gapNumerator (k : Fin 3) : Formula :=
  (stationNumerator k).2.diff ((Formula.param (stationVariable k)).times (stationDen k))

def stationPoint (k : Fin 3) : PairExpr :=
  let n := stationNumerator k
  let v := (stationDen k).recip
  (n.1.times v, n.2.times v)

end DiskCovering.N30.Upper
