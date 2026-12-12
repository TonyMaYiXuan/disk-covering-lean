module

public import DiskCovering.N29.Lower.B17.StarBalanceData
public import DiskCovering.N29.Lower.B17.OwnerSplitExit
meta import DiskCovering.N29.Lower.B17.StarBalanceData
meta import DiskCovering.N29.Lower.B17.OwnerSplitExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.OuterStar
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanWords Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter Fan.B17Unit22.FanCentral
open scoped BigOperators

theorem selected_inputs : selected.length=603 ∧ selected.Nodup ∧
    (words.zipIdx.all fun p=> !VariableRadius.RadialBox.OwnerSplit.remaining p.1 p.2 || decide (p.2∈selected))=true ∧
    (selected.all fun i=> match words[i]? with | some w => layout w && insideCheck w && outerRows w | none=>false)=true := by native_decide

theorem original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (atWord : words[i]?=some T.word) (last : VariableRadius.RadialBox.OwnerSplit.remaining T.word i=true) :
    ∀ s∈currentStars T.word,s.sweep (scaled d T.label)=2*Real.pi := by
  have h := List.all_eq_true.mp selected_inputs.2.2.1 (T.word,i) (List.mk_mem_zipIdx_iff_getElem?.mpr atWord)
  have m : i∈selected := of_decide_eq_true (by simpa only [last,Bool.not_true,Bool.false_or] using h)
  have b := List.all_eq_true.mp selected_inputs.2.2.2 i m
  simp only [atWord] at b
  obtain ⟨both,outer⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨data,inside⟩ := Bool.and_eq_true_iff.mp both
  exact exact_stars T L cap outer inside data

noncomputable def Signed (w : List Int) (p : Nat→Point) : Prop :=
  ∀ price : Fin 12→ℝ,(∑ j : Fin 12,price j*((currentStars w)[j.val]!).sweep p)=
    (∑ j : Fin 12,price j)*(2*Real.pi)

theorem signed_prices {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (atWord : words[i]?=some T.word) (last : VariableRadius.RadialBox.OwnerSplit.remaining T.word i=true) : Signed T.word (scaled d T.label) := by
  intro price
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have len : (currentStars T.word).length=12 := by simp [currentStars]
  have index : j.val<(currentStars T.word).length := by simpa only [len] using j.isLt
  have mem : (currentStars T.word)[j.val]!∈currentStars T.word := by
    exact List.mem_iff_getElem?.mpr ⟨j.val,by simp [index]⟩
  rw [original T L cap atWord last _ mem]
end DiskCovering.N29.Lower.B17.B17Unit22.OuterStar
