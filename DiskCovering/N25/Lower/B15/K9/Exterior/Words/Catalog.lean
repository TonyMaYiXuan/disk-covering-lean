module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block000
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block001
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block002
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block003
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block004
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block005
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block006
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block007
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block008
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block009
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block010
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block011
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block012
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block013
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block014
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block015
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block016
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block017
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block018
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block019
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block020
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block021
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block022
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block023
public import DiskCovering.N25.Lower.B15.K9.Exterior.Words.Block024

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.Words.NineExterior
open DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior (Word)

theorem covers (a b : Fin 5) : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WordTest.Covers Patterns.data a.val b.val := by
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

theorem surviving {w : Word} (adm : w∈DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.admissible)
    (minimal : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.Minimal w) (x : Fin 15→ℝ) (paid : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WordCircuit.Realizes w x) :
    ∃k : Fin 1305,w=DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WordTest.digits (Patterns.data.words.getD k.val 0) := by
  obtain ⟨i,binding⟩ := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WordTest.reduction Patterns.data covers adm minimal x paid
  have hi : i.val<1305 := by simpa only [←Patterns.word_count] using i.isLt
  exact ⟨⟨i.val,hi⟩,by rw [Array.getD,dite_eq_left i.isLt]; exact binding⟩

end DiskCovering.N25.Lower.B15.K9.Exterior.Words.NineExterior
