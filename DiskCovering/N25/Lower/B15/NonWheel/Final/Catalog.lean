module

public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block000
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block001
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block002
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block003
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block004
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block005
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block006
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block007
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block008
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block009
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block010
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block011
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block012
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block013
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block014
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block015
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block016
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block017
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block018
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block019
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block020
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block021
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block022
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block023
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block024
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block025
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block026
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block027
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Block028

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.Final

open DiskCovering.N25.Lower.Classification

def sections : Fin 29 → {b : Fin 29 // check b=true} := (fun k => match k.val with
  | 0 => ⟨0, Block000.actual_check⟩
  | 1 => ⟨1, Block001.actual_check⟩
  | 2 => ⟨2, Block002.actual_check⟩
  | 3 => ⟨3, Block003.actual_check⟩
  | 4 => ⟨4, Block004.actual_check⟩
  | 5 => ⟨5, Block005.actual_check⟩
  | 6 => ⟨6, Block006.actual_check⟩
  | 7 => ⟨7, Block007.actual_check⟩
  | 8 => ⟨8, Block008.actual_check⟩
  | 9 => ⟨9, Block009.actual_check⟩
  | 10 => ⟨10, Block010.actual_check⟩
  | 11 => ⟨11, Block011.actual_check⟩
  | 12 => ⟨12, Block012.actual_check⟩
  | 13 => ⟨13, Block013.actual_check⟩
  | 14 => ⟨14, Block014.actual_check⟩
  | 15 => ⟨15, Block015.actual_check⟩
  | 16 => ⟨16, Block016.actual_check⟩
  | 17 => ⟨17, Block017.actual_check⟩
  | 18 => ⟨18, Block018.actual_check⟩
  | 19 => ⟨19, Block019.actual_check⟩
  | 20 => ⟨20, Block020.actual_check⟩
  | 21 => ⟨21, Block021.actual_check⟩
  | 22 => ⟨22, Block022.actual_check⟩
  | 23 => ⟨23, Block023.actual_check⟩
  | 24 => ⟨24, Block024.actual_check⟩
  | 25 => ⟨25, Block025.actual_check⟩
  | 26 => ⟨26, Block026.actual_check⟩
  | 27 => ⟨27, Block027.actual_check⟩
  | _ => ⟨28, Block028.actual_check⟩)
theorem sections_bind : ∀b : Fin 29,(sections b).val=b := by decide +kernel

theorem checked (b : Fin 29) : check b=true :=
  sections_bind b ▸ (sections b).property

theorem original {ρ : ℝ} {C : Prepared25 ρ} {D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock}
    {P : K9.Core.NineCore.Actual.Parameters C} {hB : C.boundary.count=15} (s : Source C D P hB) : False :=
  impossible s (fun i=>word_of_check i checked)

end DiskCovering.N25.Lower.B15.NonWheel.Final
