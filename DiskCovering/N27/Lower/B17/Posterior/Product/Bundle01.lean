module

public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreEight.Part00
public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreEight.Part01
public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreNine.Part00
public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreNine.Part01
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPackets.Part00
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPackets.Part01
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPrefix.Part00
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapPrefix.Part01
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapSuffix.Part00
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapSuffix.Part01
public import DiskCovering.N27.Lower.B17.Posterior.Product.MapWheelData

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.CoreEight

theorem valid : Residual.Posterior.Product.Ranges.Valid (PhaseClosure.B17ProductFinite.coreAt PhaseClosure.B17ProductFinite.coresEight) 0 1320 :=
  (Residual.Posterior.Product.Ranges.append Group000.valid (Residual.Posterior.Product.Ranges.append Group001.valid Group002.valid))

theorem each (i : Fin 1320) : (PhaseClosure.B17ProductFinite.coreAt PhaseClosure.B17ProductFinite.coresEight) i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B17.Posterior.Product.CoreEight
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.CoreNine

theorem valid : Residual.Posterior.Product.Ranges.Valid (PhaseClosure.B17ProductFinite.coreAt PhaseClosure.B17ProductFinite.coresNine) 0 2002 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append Group000.valid Group001.valid) (Residual.Posterior.Product.Ranges.append Group002.valid Group003.valid))

theorem each (i : Fin 2002) : (PhaseClosure.B17ProductFinite.coreAt PhaseClosure.B17ProductFinite.coresNine) i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B17.Posterior.Product.CoreNine
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.MapPackets

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs.packetAt 0 1155 :=
  (Residual.Posterior.Product.Ranges.append Group000.valid (Residual.Posterior.Product.Ranges.append Group001.valid Group002.valid))

theorem each (i : Fin 1155) : DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs.packetAt i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B17.Posterior.Product.MapPackets
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.MapPrefix

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs.prefixAt 0 3311 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append Group000.valid (Residual.Posterior.Product.Ranges.append Group001.valid Group002.valid)) (Residual.Posterior.Product.Ranges.append Group003.valid (Residual.Posterior.Product.Ranges.append Group004.valid Group005.valid)))

theorem each (i : Fin 3311) : DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs.prefixAt i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B17.Posterior.Product.MapPrefix
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.MapSuffix

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs.suffixAt 0 2253 :=
  (Residual.Posterior.Product.Ranges.append (Residual.Posterior.Product.Ranges.append Group000.valid Group001.valid) (Residual.Posterior.Product.Ranges.append Group002.valid Group003.valid))

theorem each (i : Fin 2253) : DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs.suffixAt i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B17.Posterior.Product.MapSuffix
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.MapWheel

theorem valid : Residual.Posterior.Product.Ranges.Valid DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs.wheelAt 0 12 :=
  Group000.valid

theorem each (i : Fin 12) : DiskCovering.N27.Lower.B17.Posterior.Product.MapInputs.wheelAt i = true :=
  valid i (Nat.zero_le _) i.isLt

end DiskCovering.N27.Lower.B17.Posterior.Product.MapWheel
end

section
/-! Complete B17 original product domains, including every original
support word and every original ordered Catalan sector. The only finite
entrance is the original word/core/outer index supplied by actual geometry.
The source bank, memo bounds and compact DAG are the final consumers.
-/
namespace DiskCovering.N27.Lower.B17.Posterior.Product.PhaseClosure.B17ProductFinite

open DiskCovering.N27.Lower.Classification Residual.PhaseClosure.ProductContext Residual.PhaseClosure.ProductNetwork
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Each complete original core is computed once, before the word DAGs. -/
def coreEight : Factor := coreFactor hs coresEight
def coreNine : Factor := coreFactor hs coresNine

theorem core_eight_checked : coreCheck hs coresEight=true :=
  coreCheck_of_each coresEight DiskCovering.N27.Lower.B17.Posterior.Product.CoreEight.each
theorem core_nine_checked : coreCheck hs coresNine=true :=
  coreCheck_of_each coresNine DiskCovering.N27.Lower.B17.Posterior.Product.CoreNine.each

def word (shells key : Nat) : List Nat :=
  if h : key<(Classification.SupportWordData.table 17 shells).size then
    List.ofFn (Classification.SupportWordCensus.sourceWord 17 shells ⟨key,h⟩)
  else []

theorem word_original (shells : Nat) (i : Fin (Classification.SupportWordData.table 17 shells).size) :
    word shells i.val=List.ofFn (Classification.SupportWordCensus.sourceWord 17 shells i) := by
  simp only [word,dite_eq_left i.isLt]

/-- Eager arrays are shared explicitly: no central clique set is rebuilt
per word or per terminal. Local masks remain cheap derived values. -/
def contextEight (key : Nat) : Context :=
  let w := word 8 key
  Residual.PhaseClosure.ProductContext.Context.ordered (ownerMask hs ||| facesMask (Residual.PhaseClosure.ActualFiniteNetwork.oiiFaces 17 w))
    (Residual.PhaseClosure.ActualFiniteNetwork.oiiFaces 17 w) coreEight (outerFactor 17 w)

def contextNine (key : Nat) : Context :=
  let w := word 9 key
  Residual.PhaseClosure.ProductContext.Context.ordered (ownerMask hs ||| facesMask (Residual.PhaseClosure.ActualFiniteNetwork.oiiFaces 17 w))
    (Residual.PhaseClosure.ActualFiniteNetwork.oiiFaces 17 w) coreNine (outerFactor 17 w)

theorem context_eight_eq (key : Nat) :
    contextEight key=context hs coresEight (word 8 key) := rfl

theorem context_nine_eq (key : Nat) :
    contextNine key=context hs coresNine (word 9 key) := rfl

theorem context_eight_core (key : Nat) : (contextEight key).factor 0=coreEight :=
  Residual.PhaseClosure.ProductContext.Context.ordered_core _ _ _ _

theorem context_nine_core (key : Nat) : (contextNine key).factor 0=coreNine :=
  Residual.PhaseClosure.ProductContext.Context.ordered_core _ _ _ _

end DiskCovering.N27.Lower.B17.Posterior.Product.PhaseClosure.B17ProductFinite
end
