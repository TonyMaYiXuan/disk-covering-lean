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

namespace DiskCovering.N25.B15.EightAnnulus

def starBlocks : List {rs : List (Fin 342 × Array Star) //
    rs.all (fun p => check (catalog p.1).val p.2) = true} := [
  ⟨Stars.Block000.rows, Stars.Block000.actual_check⟩,
  ⟨Stars.Block001.rows, Stars.Block001.actual_check⟩,
  ⟨Stars.Block002.rows, Stars.Block002.actual_check⟩,
  ⟨Stars.Block003.rows, Stars.Block003.actual_check⟩,
  ⟨Stars.Block004.rows, Stars.Block004.actual_check⟩,
  ⟨Stars.Block005.rows, Stars.Block005.actual_check⟩,
  ⟨Stars.Block006.rows, Stars.Block006.actual_check⟩,
  ⟨Stars.Block007.rows, Stars.Block007.actual_check⟩,
  ⟨Stars.Block008.rows, Stars.Block008.actual_check⟩,
  ⟨Stars.Block009.rows, Stars.Block009.actual_check⟩,
  ⟨Stars.Block010.rows, Stars.Block010.actual_check⟩,
  ⟨Stars.Block011.rows, Stars.Block011.actual_check⟩,
  ⟨Stars.Block012.rows, Stars.Block012.actual_check⟩,
  ⟨Stars.Block013.rows, Stars.Block013.actual_check⟩,
  ⟨Stars.Block014.rows, Stars.Block014.actual_check⟩,
  ⟨Stars.Block015.rows, Stars.Block015.actual_check⟩,
  ⟨Stars.Block016.rows, Stars.Block016.actual_check⟩,
  ⟨Stars.Block017.rows, Stars.Block017.actual_check⟩,
  ⟨Stars.Block018.rows, Stars.Block018.actual_check⟩,
  ⟨Stars.Block019.rows, Stars.Block019.actual_check⟩,
  ⟨Stars.Block020.rows, Stars.Block020.actual_check⟩,
  ⟨Stars.Block021.rows, Stars.Block021.actual_check⟩]

end DiskCovering.N25.B15.EightAnnulus
