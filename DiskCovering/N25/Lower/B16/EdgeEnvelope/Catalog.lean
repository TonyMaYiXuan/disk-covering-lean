module

public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block000
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block001
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block002
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block003
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block004
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block005
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block006
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block007
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block008
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block009
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block010
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block011
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block012
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block013
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block014
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block015
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block016
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block017
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block018
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block019
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block020
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block021
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block022
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block023
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block024
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block025
public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Block026

@[expose] public section

namespace DiskCovering.N25.Lower.B16.EdgeEnvelope

def entry : Fin 27 → Plane := (fun k => match k.val with
  | 0 => entry000
  | 1 => entry001
  | 2 => entry002
  | 3 => entry003
  | 4 => entry004
  | 5 => entry005
  | 6 => entry006
  | 7 => entry007
  | 8 => entry008
  | 9 => entry009
  | 10 => entry010
  | 11 => entry011
  | 12 => entry012
  | 13 => entry013
  | 14 => entry014
  | 15 => entry015
  | 16 => entry016
  | 17 => entry017
  | 18 => entry018
  | 19 => entry019
  | 20 => entry020
  | 21 => entry021
  | 22 => entry022
  | 23 => entry023
  | 24 => entry024
  | 25 => entry025
  | _ => entry026)

theorem checked (k : Fin 27) : (entry k).check=true := by
  fin_cases k
  · exact Block000.actual_check
  · exact Block001.actual_check
  · exact Block002.actual_check
  · exact Block003.actual_check
  · exact Block004.actual_check
  · exact Block005.actual_check
  · exact Block006.actual_check
  · exact Block007.actual_check
  · exact Block008.actual_check
  · exact Block009.actual_check
  · exact Block010.actual_check
  · exact Block011.actual_check
  · exact Block012.actual_check
  · exact Block013.actual_check
  · exact Block014.actual_check
  · exact Block015.actual_check
  · exact Block016.actual_check
  · exact Block017.actual_check
  · exact Block018.actual_check
  · exact Block019.actual_check
  · exact Block020.actual_check
  · exact Block021.actual_check
  · exact Block022.actual_check
  · exact Block023.actual_check
  · exact Block024.actual_check
  · exact Block025.actual_check
  · exact Block026.actual_check

end DiskCovering.N25.Lower.B16.EdgeEnvelope
