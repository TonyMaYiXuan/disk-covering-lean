module

public import DiskCovering.N25.Lower.B16.Angular.Block000
public import DiskCovering.N25.Lower.B16.Angular.Block001
public import DiskCovering.N25.Lower.B16.Angular.Block002
public import DiskCovering.N25.Lower.B16.Angular.Block003
public import DiskCovering.N25.Lower.B16.Angular.Block004
public import DiskCovering.N25.Lower.B16.Angular.Block005
public import DiskCovering.N25.Lower.B16.Angular.Block006
public import DiskCovering.N25.Lower.B16.Angular.Block007
public import DiskCovering.N25.Lower.B16.Angular.Block008
public import DiskCovering.N25.Lower.B16.Angular.Block009
public import DiskCovering.N25.Lower.B16.Angular.Block010
public import DiskCovering.N25.Lower.B16.Angular.Block011
public import DiskCovering.N25.Lower.B16.Angular.Block012
public import DiskCovering.N25.Lower.B16.Angular.Block013
public import DiskCovering.N25.Lower.B16.Angular.Block014
public import DiskCovering.N25.Lower.B16.Angular.Block015
public import DiskCovering.N25.Lower.B16.Angular.Block016
public import DiskCovering.N25.Lower.B16.Angular.Block017
public import DiskCovering.N25.Lower.B16.Angular.Block018
public import DiskCovering.N25.Lower.B16.Angular.Block019
public import DiskCovering.N25.Lower.B16.Angular.Block020
public import DiskCovering.N25.Lower.B16.Angular.Block021

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Angular

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource

/-- Checked angular proofs consume these original triangular ears and the
unique marked position, in one and the same physical catalogue frame. -/
def spec (k : Fin 22) : List (Fin 8) × Option (Fin 8) :=
  ([
  ([0, 2, 4, 6], (some 0)),
  ([0, 2, 4, 6], none),
  ([2, 6], (some 0)),
  ([0, 2, 6], (some 4)),
  ([0, 2, 6], (some 5)),
  ([0, 2, 6], none),
  ([0, 3, 6], (some 2)),
  ([0, 3, 6], (some 3)),
  ([0, 3, 6], none),
  ([0, 6], (some 3)),
  ([0, 6], (some 4)),
  ([0, 3], (some 6)),
  ([0, 4], (some 0)),
  ([0, 4], (some 3)),
  ([0, 3, 6], (some 0)),
  ([6], (some 2)),
  ([0, 3], (some 0)),
  ([0, 3], (some 2)),
  ([0, 3], none),
  ([0, 4], none),
  ([0], (some 4)),
  ([0], (some 5))
  ] : List (List (Fin 8) × Option (Fin 8)))[k.val]?.getD ([],none)

def Priced {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) : Prop :=
  ∃ k : Fin 22,P.Profile (spec k).1 (spec k).2

theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (h : Priced P) : False := by
  obtain ⟨i,hi⟩ := h
  fin_cases i
  · exact Block000.impossible P hi
  · exact Block001.impossible P hi
  · exact Block002.impossible P hi
  · exact Block003.impossible P hi
  · exact Block004.impossible P hi
  · exact Block005.impossible P hi
  · exact Block006.impossible P hi
  · exact Block007.impossible P hi
  · exact Block008.impossible P hi
  · exact Block009.impossible P hi
  · exact Block010.impossible P hi
  · exact Block011.impossible P hi
  · exact Block012.impossible P hi
  · exact Block013.impossible P hi
  · exact Block014.impossible P hi
  · exact Block015.impossible P hi
  · exact Block016.impossible P hi
  · exact Block017.impossible P hi
  · exact Block018.impossible P hi
  · exact Block019.impossible P hi
  · exact Block020.impossible P hi
  · exact Block021.impossible P hi

end DiskCovering.N25.Lower.B16.Angular
