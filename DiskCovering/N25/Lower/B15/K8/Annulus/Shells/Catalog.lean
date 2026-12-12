module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block000
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block001
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block002
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block003
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block004
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block005
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block006
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block007
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block008
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block009
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block010
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block011
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block012
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block013
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block014
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block015
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block016
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block017
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block018
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block019
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block020
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block021
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block022
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block023
public import DiskCovering.N25.Lower.B15.K8.Annulus.Shells.Block024

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Shells.EightAnnulus

theorem covers (a b : Fin 5) : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Enumeration.Covers a.val b.val := by
  fin_cases a <;> fin_cases b
  · exact Block000.covers
  · exact Block001.covers
  · exact Block002.covers
  · exact Block003.covers
  · exact Block004.covers
  · exact Block005.covers
  · exact Block006.covers
  · exact Block007.covers
  · exact Block008.covers
  · exact Block009.covers
  · exact Block010.covers
  · exact Block011.covers
  · exact Block012.covers
  · exact Block013.covers
  · exact Block014.covers
  · exact Block015.covers
  · exact Block016.covers
  · exact Block017.covers
  · exact Block018.covers
  · exact Block019.covers
  · exact Block020.covers
  · exact Block021.covers
  · exact Block022.covers
  · exact Block023.covers
  · exact Block024.covers

end DiskCovering.N25.Lower.B15.K8.Annulus.Shells.EightAnnulus
