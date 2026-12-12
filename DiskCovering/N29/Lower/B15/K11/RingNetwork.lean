module

public import DiskCovering.N29.Lower.B15.K11.RingPlacement
public import DiskCovering.N29.Lower.B15.Bridge.RingEnergy

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Net
open DiskCovering.Energy.Graph (edgeNetwork)
open DiskCovering.N29.Lower.Classification Exact.Interval DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.Energy.Analytic.QuadraticSimplex DiskCovering.Energy.Graph.Exact.ClosedTurnGaps
open scoped BigOperators Classical
noncomputable section

abbrev I := Fin 15
abbrev Node := Fin 67
abbrev E := Fin 108
abbrev Pair := I×I
def anchor (i : I) : Node := ⟨i.val,by omega⟩
def site (s : Fin 26) : Node := ⟨15+s.val,by omega⟩
def witness (f : Fin 26) : Node := ⟨41+f.val,by omega⟩
def boundary (p : Pair) := (anchor p.1,anchor p.2)
def graph {A : Type*} [Fintype A] (ed : A→Node×Node) (w : A→Int) (i j : Node) : Int :=
  ∑ a,if (ed a).1≠(ed a).2 then (if (ed a).1=i ∧ (ed a).2=j then w a else 0)+
    (if (ed a).1=j ∧ (ed a).2=i then w a else 0) else 0
theorem graph_cast {A : Type*} [Fintype A] (e : A→Node×Node) (w : A→Int) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix (graph e w)=edgeNetwork e (fun a => (w a:ℝ)) := by
  funext i j
  unfold DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix graph edgeNetwork
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  split
  · simp only [Int.cast_add,Int.cast_ite,Int.cast_zero]
  · simp only [Int.cast_zero]

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Net
