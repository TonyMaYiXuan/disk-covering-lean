module

public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.N30.Lower.Classification.OneDeep.IntegerBounds
public import DiskCovering.N30.Lower.Classification.OneDeep.LinearCode

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.ArrayCoverage
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N30.Lower.Classification.TenDisk DiskCovering.N30.Lower.Classification.OneDeep.IntegerBounds DiskCovering.N30.Lower.Classification.OneDeep.LinearCode

open DiskCovering.N30.Lower.NativeKernel.IntegerBounds DiskCovering.N30.Lower.NativeKernel.ArrayCoverage

@[inline] private def compile (entry : Entry) : Instruction :=
  ⟨pack entry.bounds,entry.quantity,entry.skipped⟩

private theorem scanAt_eq (code : Array Entry) (b : Box)
    (valid : ∀ e ∈ code.toList, boundedBox e.bounds) (hb : boundedBox b)
    (fuel pc total : Nat) :
    scanAt (code.map compile) (pack b) fuel pc total =
      DiskCovering.N30.Lower.Classification.OneDeep.LinearCode.scan b fuel (code.toList.drop pc) total := by
  cases fuel with
  | zero => simp [scanAt,DiskCovering.N30.Lower.Classification.OneDeep.LinearCode.scan]
  | succ k =>
    by_cases hit : pc < code.size
    · have hend : pc < code.toList.length := by simpa using hit
      let entry := code[pc]
      have ev : boundedBox entry.bounds := valid entry (List.getElem_mem hend)
      have drop : code.toList.drop pc = entry :: code.toList.drop (pc+1) :=
        List.drop_eq_getElem_cons hend
      simp only [scanAt,Array.size_map,hit,↓reduceDIte,Array.getElem_map,compile,drop,DiskCovering.N30.Lower.Classification.OneDeep.LinearCode.scan]
      simp only [show code[pc] = entry by rfl, packedHits_eq ev hb, packedContains_eq ev hb]
      by_cases far : (100000000:Int) < distanceFloor entry.bounds b
      · simp [far]
        exact scanAt_eq code b valid hb _ _ _
      · by_cases full : entry.skipped = 0 ∨ insideBudget entry.bounds b = true
        · simp [far, full]
          exact scanAt_eq code b valid hb _ _ _
        · simp [far, full]
          exact scanAt_eq code b valid hb _ _ _
    · have drop : code.toList.drop pc = [] :=
        List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hit)
      simp only [scanAt,Array.size_map,hit,↓reduceDIte,drop,DiskCovering.N30.Lower.Classification.OneDeep.LinearCode.scan]
termination_by fuel

private theorem bounded_lower {s : Span} (h : boundedSpan s) :
    boundedSpan s.lower := by
  refine ⟨h.1,?_⟩
  obtain ⟨lo,hi⟩ := h
  unfold TenDisk.Span.lower
  unfold bounded at lo hi ⊢
  dsimp
  omega

private theorem bounded_upper {s : Span} (h : boundedSpan s) :
    boundedSpan s.upper := by
  refine ⟨?_,h.2⟩
  obtain ⟨lo,hi⟩ := h
  unfold TenDisk.Span.upper
  unfold bounded at lo hi ⊢
  dsimp
  omega

private theorem bounded_left {b : Box} (h : boundedBox b) : boundedBox b.left := by
  unfold TenDisk.Box.left
  split
  · exact ⟨bounded_lower h.1,h.2⟩
  · exact ⟨h.1,bounded_lower h.2⟩

private theorem bounded_right {b : Box} (h : boundedBox b) : boundedBox b.right := by
  unfold TenDisk.Box.right
  split
  · exact ⟨bounded_upper h.1,h.2⟩
  · exact ⟨h.1,bounded_upper h.2⟩

private theorem verify_eq (f : List Tree) (threshold : Int) (limit fuel : Nat) (b : Box)
    (valid : ∀ e ∈ program f, boundedBox e.bounds) (hb : boundedBox b) :
    verify ((program f).toArray.map compile) threshold limit fuel b =
      DiskCovering.N30.Lower.Classification.OneDeep.check f threshold limit fuel b := by
  induction fuel generalizing b with
  | zero =>
    have estimate := scanAt_eq (program f).toArray b (by simpa using valid) hb (program f).length 0 0
    simp only [List.drop_zero,scan_program b f _ _ (Nat.le_refl _),
      Nat.zero_add] at estimate
    simp only [verify,DiskCovering.N30.Lower.Classification.OneDeep.check,Array.size_map,List.size_toArray,estimate]
  | succ k ih =>
    have estimate := scanAt_eq (program f).toArray b (by simpa using valid) hb (program f).length 0 0
    simp only [List.drop_zero,scan_program b f _ _ (Nat.le_refl _),
      Nat.zero_add] at estimate
    simp only [verify,DiskCovering.N30.Lower.Classification.OneDeep.check,Array.size_map,List.size_toArray,estimate,
      ih _ (bounded_left hb), ih _ (bounded_right hb)]

/-- Pack the forest once. Inputs outside the fixed-width coordinate domain use
the original, unbounded checker. -/
@[no_expose,noinline] def check (f : List Tree) (threshold : Int) (limit fuel : Nat) (b : Box) : Bool :=
  let code := program f
  if code.all (fun e => decide (boundedBox e.bounds)) && decide (boundedBox b) then
    verify (code.toArray.map compile) threshold limit fuel b
  else DiskCovering.N30.Lower.Classification.OneDeep.check f threshold limit fuel b

theorem check_eq (f : List Tree) (threshold : Int) (limit fuel : Nat) (b : Box) :
    check f threshold limit fuel b = DiskCovering.N30.Lower.Classification.OneDeep.check f threshold limit fuel b := by
  unfold check
  dsimp only
  split
  · rename_i condition
    obtain ⟨valid, query⟩ := Bool.and_eq_true_iff.mp condition
    apply verify_eq
    · intro x hx
      exact of_decide_eq_true (List.all_eq_true.mp valid x hx)
    · exact of_decide_eq_true query
  · rfl

/-- Reuse the original checker statements while selecting the array evaluator
at code generation. -/
@[csimp] theorem check_csimp : @DiskCovering.N30.Lower.Classification.OneDeep.check = @check := by
  funext f threshold limit fuel b
  exact (check_eq f threshold limit fuel b).symm

end DiskCovering.N30.Lower.Classification.OneDeep.ArrayCoverage
