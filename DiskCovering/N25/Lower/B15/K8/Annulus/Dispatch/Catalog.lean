module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block000
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block001
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block002
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block003
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block004
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block005
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block006
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block007
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block008
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block009
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block010
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block011
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block012
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block013
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block014
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block015
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block016
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block017
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block018
public import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block019
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block000
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block001
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block002
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block003
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block004
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block005
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block006
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block007
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block008
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block009
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block010
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block011
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block012
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block013
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block014
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block015
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block016
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block017
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block018
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Dispatch.Block019

@[expose] public section

namespace DiskCovering.N25.B15.EightAnnulus.Dispatch

open Routing

def entries : Array {r : Spelling // r.check Headers.bank=true} := ([
  certifiedRows Headers.bank Block000.rows Block000.actual_check,
  certifiedRows Headers.bank Block001.rows Block001.actual_check,
  certifiedRows Headers.bank Block002.rows Block002.actual_check,
  certifiedRows Headers.bank Block003.rows Block003.actual_check,
  certifiedRows Headers.bank Block004.rows Block004.actual_check,
  certifiedRows Headers.bank Block005.rows Block005.actual_check,
  certifiedRows Headers.bank Block006.rows Block006.actual_check,
  certifiedRows Headers.bank Block007.rows Block007.actual_check,
  certifiedRows Headers.bank Block008.rows Block008.actual_check,
  certifiedRows Headers.bank Block009.rows Block009.actual_check,
  certifiedRows Headers.bank Block010.rows Block010.actual_check,
  certifiedRows Headers.bank Block011.rows Block011.actual_check,
  certifiedRows Headers.bank Block012.rows Block012.actual_check,
  certifiedRows Headers.bank Block013.rows Block013.actual_check,
  certifiedRows Headers.bank Block014.rows Block014.actual_check,
  certifiedRows Headers.bank Block015.rows Block015.actual_check,
  certifiedRows Headers.bank Block016.rows Block016.actual_check,
  certifiedRows Headers.bank Block017.rows Block017.actual_check,
  certifiedRows Headers.bank Block018.rows Block018.actual_check,
  certifiedRows Headers.bank Block019.rows Block019.actual_check] : List (List {r : Spelling // r.check Headers.bank=true})).flatten.toArray

theorem count : entries.size=955 := by native_decide

def spelling (k : Fin 955) : {r : Spelling // r.check Headers.bank=true} := entries[k.val]'(count.symm ▸ k.isLt)

theorem impossible {ρ : ℝ} {C : Classification.Prepared25 ρ} {hB : C.boundary.count=15} {p : Layout.Pattern}
    (D : Layout.Realized C hB p) (k : Fin 955) (word : p.word=digits (spelling k).val.key)
    (short : ∀i,p.word i≤4) (shallow : p.length.val≤2) (ear : eligible p.word p.marked=true) : False := by
  apply AtWord.sound D Headers.bank (spelling k).val.route _ short shallow ear
  rw [word]
  exact (spelling k).property

end DiskCovering.N25.B15.EightAnnulus.Dispatch
