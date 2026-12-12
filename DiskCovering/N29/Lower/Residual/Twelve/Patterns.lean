module

public import DiskCovering.N29.Lower.Residual.DeepFans
meta import DiskCovering.N29.Lower.Residual.DeepFans

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
open DiskCovering.N29.Lower.Residual.Receiver (budget)
open DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
open scoped BigOperators Classical
abbrev CoreSite := Fin 9 ⊕ Fin 3
abbrev S := Fin 9
abbrev D := Fin 3
def sh (j : S) : CoreSite := .inl j
def dp (k : D) : CoreSite := .inr k
def patterns : Finset (Finset S) :=
  let seeds : Finset (Finset S) := {{0,1,2,3,4},{0,1,2,3,5},{0,1,2,3,6},{0,1,2,4,5},{0,1,2,5,6}}
  seeds.biUnion fun p => Finset.univ.biUnion fun (b : Bool) =>
    Finset.univ.image (fun j : S => p.image (fun i => j+(if b then -i else i)))
def rim : Finset (Finset CoreSite) := Finset.univ.image (fun j : S => {sh j,sh (j+1)})
def mixed (g : S→D) : Finset (Finset CoreSite) :=
  Finset.univ.biUnion (fun k : D => (fanEnds g k).image (fun j => {dp k,sh j}))
def forced (g : S→D) := rim∪mixed g
def possible (g : S→D) := forced g∪(Finset.univ.image dp).powersetCard 2
def good (s : Finset S) := ∃ p∈patterns,p⊆s
instance (s : Finset S) : Decidable (good s) := by unfold good; infer_instance
def near (F : Finset (Finset CoreSite)) (i : CoreSite) := Finset.univ.filter (fun j => i≠j ∧ {i,j}∈F)

theorem source_patterns : patterns.card=63 ∧ ∀ p∈patterns,p.card=5 := by native_decide

private def checked (g : S→D) : Bool :=
  let e := forced g
  let all := possible g
  decide (e.card≤24 → (∀ k,¬good (fanEnds g k)) →
    all.card=24 ∧ ∀ k,(near all (dp k)).card=6 ∧
      ∀ j : S,j∉fanEnds g k → good (insert j (fanEnds g k)))

private theorem all_words : ∀ a b c d e f g h i : D,checked ![a,b,c,d,e,f,g,h,i]=true := by native_decide

/-- The exclusion of excess-order patterns uses just nine three-valued
records. The alternating three-color counterexample requires 27 true
edges on a block whose exact total is 24. -/
theorem finite_fans (g : S→D) (budget : (forced g).card≤24) (miss : ∀k,¬good (fanEnds g k)) :
    (possible g).card=24 ∧ ∀ k,(near (possible g) (dp k)).card=6 ∧
      ∀ j : S,j∉fanEnds g k → good (insert j (fanEnds g k)) := by
  have eq : g=![g 0,g 1,g 2,g 3,g 4,g 5,g 6,g 7,g 8] := by funext j; fin_cases j <;> rfl
  have H := all_words (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8)
  rw [←eq] at H
  exact of_decide_eq_true H budget miss

end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
