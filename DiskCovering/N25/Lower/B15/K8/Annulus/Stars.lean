module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block000
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block001
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block002
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block003
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block004
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block005
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block006
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block007
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block008
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block009
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block010
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block011
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block012
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block013
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block014
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block015
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block016
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block017
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block018
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block019
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block020
public import DiskCovering.N25.Lower.B15.K8.Annulus.Stars.Block021

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus

def starBlocks : List {rs : List (Fin 342 × Array Star) //
    rs.all (fun p => check (catalog p.1).val p.2) = true} := [
  ⟨Stars.EightAnnulus.Block000.rows, Stars.EightAnnulus.Block000.actual_check⟩,
  ⟨Stars.EightAnnulus.Block001.rows, Stars.EightAnnulus.Block001.actual_check⟩,
  ⟨Stars.EightAnnulus.Block002.rows, Stars.EightAnnulus.Block002.actual_check⟩,
  ⟨Stars.EightAnnulus.Block003.rows, Stars.EightAnnulus.Block003.actual_check⟩,
  ⟨Stars.EightAnnulus.Block004.rows, Stars.EightAnnulus.Block004.actual_check⟩,
  ⟨Stars.EightAnnulus.Block005.rows, Stars.EightAnnulus.Block005.actual_check⟩,
  ⟨Stars.EightAnnulus.Block006.rows, Stars.EightAnnulus.Block006.actual_check⟩,
  ⟨Stars.EightAnnulus.Block007.rows, Stars.EightAnnulus.Block007.actual_check⟩,
  ⟨Stars.EightAnnulus.Block008.rows, Stars.EightAnnulus.Block008.actual_check⟩,
  ⟨Stars.EightAnnulus.Block009.rows, Stars.EightAnnulus.Block009.actual_check⟩,
  ⟨Stars.EightAnnulus.Block010.rows, Stars.EightAnnulus.Block010.actual_check⟩,
  ⟨Stars.EightAnnulus.Block011.rows, Stars.EightAnnulus.Block011.actual_check⟩,
  ⟨Stars.EightAnnulus.Block012.rows, Stars.EightAnnulus.Block012.actual_check⟩,
  ⟨Stars.EightAnnulus.Block013.rows, Stars.EightAnnulus.Block013.actual_check⟩,
  ⟨Stars.EightAnnulus.Block014.rows, Stars.EightAnnulus.Block014.actual_check⟩,
  ⟨Stars.EightAnnulus.Block015.rows, Stars.EightAnnulus.Block015.actual_check⟩,
  ⟨Stars.EightAnnulus.Block016.rows, Stars.EightAnnulus.Block016.actual_check⟩,
  ⟨Stars.EightAnnulus.Block017.rows, Stars.EightAnnulus.Block017.actual_check⟩,
  ⟨Stars.EightAnnulus.Block018.rows, Stars.EightAnnulus.Block018.actual_check⟩,
  ⟨Stars.EightAnnulus.Block019.rows, Stars.EightAnnulus.Block019.actual_check⟩,
  ⟨Stars.EightAnnulus.Block020.rows, Stars.EightAnnulus.Block020.actual_check⟩,
  ⟨Stars.EightAnnulus.Block021.rows, Stars.EightAnnulus.Block021.actual_check⟩]

end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus
