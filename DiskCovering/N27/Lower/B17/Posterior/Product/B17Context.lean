module

public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreEight
public import DiskCovering.N27.Lower.B17.Posterior.Product.CoreNine

@[expose] public section

/-! Complete B17 original product domains, including every original
support word and every original ordered Catalan sector. The only finite
entrance is the original word/core/outer index supplied by actual geometry.
The source bank, memo bounds and compact DAG are the final consumers.
-/
namespace DiskCovering.N27.PhaseClosure.B17ProductFinite

open Classification ProductContext ProductNetwork
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- Each complete original core is computed once, before the word DAGs. -/
def coreEight : Factor := coreFactor hs coresEight
def coreNine : Factor := coreFactor hs coresNine

theorem core_eight_checked : coreCheck hs coresEight=true :=
  coreCheck_of_each coresEight Posterior.Product.CoreEight.each
theorem core_nine_checked : coreCheck hs coresNine=true :=
  coreCheck_of_each coresNine Posterior.Product.CoreNine.each

def word (shells key : Nat) : List Nat :=
  if h : key<(SupportWordData.table 17 shells).size then
    List.ofFn (SupportWordCensus.sourceWord 17 shells ⟨key,h⟩)
  else []

theorem word_original (shells : Nat) (i : Fin (SupportWordData.table 17 shells).size) :
    word shells i.val=List.ofFn (SupportWordCensus.sourceWord 17 shells i) := by
  simp only [word,dite_eq_left i.isLt]

/-- Eager arrays are shared explicitly: no central clique set is rebuilt
per word or per terminal. Local masks remain cheap derived values. -/
def contextEight (key : Nat) : Context :=
  let w := word 8 key
  Context.ordered (ownerMask hs ||| facesMask (ActualFiniteNetwork.oiiFaces 17 w))
    (ActualFiniteNetwork.oiiFaces 17 w) coreEight (outerFactor 17 w)

def contextNine (key : Nat) : Context :=
  let w := word 9 key
  Context.ordered (ownerMask hs ||| facesMask (ActualFiniteNetwork.oiiFaces 17 w))
    (ActualFiniteNetwork.oiiFaces 17 w) coreNine (outerFactor 17 w)

theorem context_eight_eq (key : Nat) :
    contextEight key=context hs coresEight (word 8 key) := rfl

theorem context_nine_eq (key : Nat) :
    contextNine key=context hs coresNine (word 9 key) := rfl

theorem context_eight_core (key : Nat) : (contextEight key).factor 0=coreEight :=
  Context.ordered_core _ _ _ _

theorem context_nine_core (key : Nat) : (contextNine key).factor 0=coreNine :=
  Context.ordered_core _ _ _ _

end DiskCovering.N27.PhaseClosure.B17ProductFinite
