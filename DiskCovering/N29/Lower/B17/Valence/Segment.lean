module

public import DiskCovering.N29.Lower.B17.Valence.FaceExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanLedger Fan.B17Unit22.FanWords Classification.B17Unit22.FanTriangle Fan.B17Unit22.FanProduct Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter
noncomputable section

theorem actual_segment (μ : Nat→ℝ) (p : Nat→Point) {w : List Int} {s : Step} (h : physical w s=true) :
    segment μ w p s=segmentFor ((eta:ℝ)-μ (17+s.shell)) w p s := by
  obtain ⟨_,_,_,ids⟩ := of_decide_eq_true h
  have sum (js : List Nat) (ok : ∀ j∈js,j∈slots s) :
      (js.map (net w p)).sum+(js.map (addAt μ w p)).sum=
        (js.map (netFor ((eta:ℝ)-μ (17+s.shell)) w p)).sum := by
    induction js with
    | nil=>simp
    | cons j ys ih=>
      have part := ih (fun k m=>ok k (by simp [m]))
      have face := ids j (ok j (by simp))
      have term : net w p j+addAt μ w p j=netFor ((eta:ℝ)-μ (17+s.shell)) w p j := by
        rw [addAt,face]
        change net w p j+μ (17+s.shell)*shellAngle w p j=_
        unfold net netFor;ring
      simp only [List.map_cons,List.sum_cons]
      linarith only [part,term]
  exact sum _ (fun _ m=>m)

def pricedEdge (μ : Nat→ℝ) (w : List Int) (p : Nat→Point) (fare : Step→Matrix 31)
    (idx : Fin 17→Fin 32) (s : Step) : Fan.B17Unit22.FanProduct.Edge 31 :=
  ⟨idx (owner s.first),idx (owner s.last),fare s,(unit:ℝ)*segment μ w p s⟩

theorem paid_lap_for (μ : Nat→ℝ) {w : List Int} {p : Nat→Point} (ring : DiskCovering.N29.Lower.B17.B17Unit22.TipChain.Ring w p)
    (fare : Step→Matrix 31) (idx : Fin 17→Fin 32) (head : Step) (tail : List Step)
    (perm : ((head::tail).flatMap slots).Perm (1::ordinary)) (cycle : joined head.last tail head.first)
    (prices : ∀ s∈head::tail,(value (fare s) (idx (owner s.first)) (idx (owner s.last)):ℝ)≤(unit:ℝ)*segment μ w p s) :
    2*(price:ℝ)*Real.pi+(lower (fare head) (tail.map fare):ℝ)/unit≤adjusted μ w p := by
  let f := pricedEdge μ w p fare idx
  have paths (ys : List Step) (a b : Nat) (h : joined a ys b) : linked (idx (owner a)) (ys.map f) (idx (owner b)) := by
    induction ys generalizing a with
    | nil=>exact congrArg (fun j=>idx (owner j)) h
    | cons x ls ih=>exact ⟨congrArg (fun j=>idx (owner j)) h.1,ih _ h.2⟩
  have charge (ys : List Step) : ((ys.map f).map Fan.B17Unit22.FanProduct.Edge.charge).sum=(unit:ℝ)*(ys.map (segment μ w p)).sum := by
    induction ys with
    | nil=>simp
    | cons x ys ih=>simp only [List.map_cons,List.sum_cons,ih,mul_add];rfl
  have bound := closed_lower (f head) (tail.map f) (by
    intro e hem
    rcases List.mem_cons.mp hem with rfl|mem
    · exact prices head (by simp)
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
      exact prices _ (by simp [hs])) (paths _ _ _ cycle)
  change (lower (fare head) ((tail.map f).map Fan.B17Unit22.FanProduct.Edge.price):ℝ)≤
    (((head::tail).map f).map Fan.B17Unit22.FanProduct.Edge.charge).sum at bound
  rw [charge] at bound
  rw [closed_ring μ ring _ perm]
  apply add_le_add (le_refl _)
  apply (div_le_iff₀ (by norm_num [unit] : (0:ℝ)<unit)).mpr
  simpa only [List.map_map,Function.comp_def,f,pricedEdge,mul_comm] using bound

theorem paid_lap (μ : Nat→ℝ) {w : List Int} {p : Nat→Point} (ring : DiskCovering.N29.Lower.B17.B17Unit22.TipChain.Ring w p)
    (rates : Array (Array Int)) (idx : Fin 17→Fin 32) (head : Step) (tail : List Step)
    (perm : ((head::tail).flatMap slots).Perm (1::ordinary)) (cycle : joined head.last tail head.first)
    (prices : ∀ s∈head::tail,(value (matrix 31 rates s.table) (idx (owner s.first)) (idx (owner s.last)):ℝ)≤(unit:ℝ)*segment μ w p s) :
    2*(price:ℝ)*Real.pi+(lower (matrix 31 rates head.table) (tail.map fun s=>matrix 31 rates s.table):ℝ)/unit≤adjusted μ w p :=
  paid_lap_for μ ring (fun s=>matrix 31 rates s.table) idx head tail perm cycle prices

end
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget
