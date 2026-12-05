module

public import DiskCovering.N27.Lower.B15.Classification.B15TenSharedCoreData

@[expose] public section

/-! The original two-deep incidences recover the second star at fixed shell and first star. -/
namespace DiskCovering.N27.Classification.B15TenSharedCore
open Exact.TwoDeepGraph

theorem shell_of_key (r : CoreRow) (s : Fin 10 → Fin 10 → Bool) (h : r.key = shellKey s) :
    r.shell = s := by
  have pair : ∀ a b : Fin 10, coords (indexOf a b) = (a,b) := by decide
  funext a b
  simp only [CoreRow.shell,h,shellKey,maskValue_testBit,pair]

private theorem noSplit (s : Fin 10 → Fin 10 → Bool) (z : Fin 10 → Bool)
    (h : Unsplit s z) (a b : Fin 10) (hab : s a b = true) :
    B15TenLeftMasks.NoSplitAt (a,b) z := by
  rintro ⟨⟨c,hac,hcb,hc⟩,⟨d,hd,hdz⟩⟩
  apply h a b c d ?_ hab ⟨hc,hdz⟩
  rcases hd with ha | hb
  · exact Or.inr (Or.inr (Or.inr ⟨ha,hac,hcb⟩))
  · exact Or.inl ⟨hac,hcb,hb⟩

private theorem shape_accepts (d : Data 10) (hi : IncidenceValid d) (hu : Unsplit d.shell d.left)
    (x : Fin 1024) (hx : d.left = mask x) : (shapeMask d.shell).testBit x.val = true := by
  rw [shapeMask,Nat.testBit_and]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨B15TenLeftMasks.edge_intersection_actual d hi x hx, ?_⟩
  apply B15TenLeftMasks.intersect_accepts
  intro v hv
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hv
  by_cases hp : d.shell p.1 p.2 = true
  · rw [ite_eq_left hp, (B15TenLeftMasks.binding _ _ x).2.2]
    apply decide_eq_true
    rw [← hx]
    exact noSplit _ _ hu _ _ hp
  · rw [ite_eq_right hp]
    exact B15TenLeftMasks.all_bits x

private theorem incidence_swap (d : Data 10) (hi : IncidenceValid d) : IncidenceValid d.swap := by
  obtain ⟨diag,symm,rim,edges,left,right,joined⟩ := hi
  refine ⟨diag,symm,rim,?_,right,left,?_⟩
  · intro a b hab
    simpa only [Data.swap,shellCount,Nat.add_right_comm] using edges a b hab
  · intro hj
    simpa only [Data.swap,joinedCount,and_comm] using joined hj

theorem CoreRow.complete (r : CoreRow) (checked : r.check = true) (d : Data 10)
    (hs : d.shell = r.shell) (hg : Structural d) : ∃ i : Fin r.count, r.graph i = d := by
  let x := encodeMask (by decide : 10 ≤ 12) d.left
  let y := encodeMask (by decide : 10 ≤ 12) d.right
  have hx : mask x = d.left := mask_encode (by decide) d.left
  have hy : mask y = d.right := mask_encode (by decide) d.right
  have ax := shape_accepts d hg.1 hg.2.2.1 x hx.symm
  have ay := shape_accepts d.swap (incidence_swap d hg.1) hg.2.2.2.1 y hy.symm
  change (shapeMask d.shell).testBit y.val = true at ay
  have hr := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 x (List.mem_finRange x)
  change (if (shapeMask (FiniteTable.materialize r.shell).get).testBit x.val then
    let left := Vector.ofFn (mask x)
    let right := Vector.ofFn (recoverRight (FiniteTable.materialize r.shell).get left.get)
    let code := encodeMask (by decide : 10 ≤ 12) right.get
    if (shapeMask (FiniteTable.materialize r.shell).get).testBit code.val then
      decide (∀ joined : Bool,
        let z : Data 10 := ⟨(FiniteTable.materialize r.shell).get,left.get,right.get,joined⟩
        IncidenceValid z → 4 ≤ leftDegree z → 4 ≤ rightDegree z → r.has x code joined = true)
    else true else true) = true at hr
  simp only [FiniteTable.materialize_get,FiniteTable.vector_get_ofFn,hx,← hs,
    recoverRight_exact hg.1] at hr
  change (if (shapeMask d.shell).testBit x.val then
    if (shapeMask d.shell).testBit y.val then decide (∀ j : Bool,
      let z : Data 10 := ⟨d.shell,d.left,d.right,j⟩
      IncidenceValid z → 4 ≤ leftDegree z → 4 ≤ rightDegree z → r.has x y j = true)
    else true else true) = true at hr
  rw [ite_eq_left ax,ite_eq_left ay] at hr
  have got := (of_decide_eq_true hr) d.joined hg.1 hg.2.2.2.2.1 hg.2.2.2.2.2
  obtain ⟨i,_,hp⟩ := List.any_eq_true.mp got
  have hp' : r.item i = (x,y,d.joined) := of_decide_eq_true hp
  refine ⟨i,?_⟩
  simp only [CoreRow.graph,hp',hx,hy,← hs]

end DiskCovering.N27.Classification.B15TenSharedCore
