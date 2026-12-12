module

public import DiskCovering.N26.Lower.B15.Macro.EightCore
meta import DiskCovering.N26.Lower.B15.Macro.EightCore

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open Minimality.FullRim DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

private def cuts : ℕ → ℕ → List (List Nat)
  | 0,s => if s=0 then [[]] else []
  | k+1,s => (List.range s).flatMap fun i => (cuts k (s-(i+1))).map ((i+1)::·)

private theorem cuts_complete (w : List Nat) (h : ∀ a∈w,0<a) : w∈cuts w.length w.sum := by
  induction w with
  | nil => simp [cuts]
  | cons a l ih =>
    have ha := h a (.head _)
    have hl : ∀ b∈l,0<b := fun b hb => h b (.tail _ hb)
    simp only [List.length_cons,List.sum_cons,cuts]
    apply List.mem_flatMap.mpr
    refine ⟨a-1,List.mem_range.mpr (by omega),?_⟩
    rw [show a-1+1=a by omega,show a+l.sum-a=l.sum by omega]
    exact List.mem_map.mpr ⟨l,ih hl,rfl⟩

private def initialPatterns :=
  ((groups.take 5).flatMap fun g => names g.data) ++
  ((Winding.Residual.B15Macro.catalogue.take 9).flatMap fun g => Paths.pathNames g.data)

private theorem initial_subset {p : Pattern} (h : p∈initialPatterns) : p∈refuted := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨g,hg,hp⟩ := List.mem_flatMap.mp h
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,List.mem_of_mem_take hg,hp⟩)
  · obtain ⟨g,hg,hp⟩ := List.mem_flatMap.mp h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,List.mem_of_mem_take hg,hp⟩)

private def hit (w : List Nat) : Bool := (List.range 8).any fun j =>
  decide (w.rotate j=balancedWord ∨ (⟨w.rotate j,0,[]⟩ : Pattern)∈initialPatterns)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : (cuts 8 15).all hit=true := by native_decide

theorem dispatch_eight (w : List Nat) (hl : w.length=8) (hs : w.sum=15)
    (positive : ∀ a∈w,0<a) :
    ∃ j<8, w.rotate j=balancedWord ∨ (⟨w.rotate j,0,[]⟩ : Pattern)∈refuted := by
  have hw := cuts_complete w positive
  rw [hl,hs] at hw
  obtain ⟨j,mem,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked w hw)
  refine ⟨j,List.mem_range.mp mem,?_⟩
  rcases of_decide_eq_true ok with h|h
  · exact Or.inl h
  · exact Or.inr (initial_subset h)

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

private theorem word_rotate (b : Fin A.rim.size) (j : Nat) :
    (wordAt A b).rotate j=wordAt A (sector A b j) := by
  apply List.ext_getElem
  · simp [wordAt]
  · intro i h₁ h₂
    rw [List.getElem_rotate]
    simp only [wordAt,List.length_ofFn,List.getElem_ofFn]
    apply congrArg A.advance
    apply Fin.ext
    simp only [sector,finRotate_iterate_val,Nat.add_mod_mod,Nat.mod_add_mod]
    rw [Nat.add_assoc,Nat.add_comm j i]

/-- At eight distinct successive shell supports, all 3,432 positive
compositions of the fifteen true advances are dispatched. The exceptional
balanced word consumes an original chord or three actual inward faces. -/
theorem eight_positive_excludes (hm : D.m=26) (hb : D.B=15) (h8 : A.rim.size=8)
    (full : originalBlock A.root=interiorSites D.center) (ho : IsEmpty (OwnerFace D.center))
    (positive : ∀ i,0<A.advance i) (cap : R≤workingUpper) : False := by
  let b : Fin A.rim.size := ⟨0,by omega⟩
  let w := wordAt A b
  have total : w.sum=15 := by
    have order := (Equiv.ofBijective (rotateAt b) (rotateAt_bijective b)).sum_comp A.advance
    have htotal : (∑ i,A.advance i)=15 := by
      simpa only [word,List.sum_ofFn,hb] using word_total A full ho
    change (List.ofFn (fun i : Fin A.rim.size => A.advance (sector A b i.val))).sum=15
    rw [List.sum_ofFn]
    exact order.trans htotal
  have len : w.length=8 := by simp [w,wordAt,h8]
  have pos : ∀ a∈w,0<a := by
    intro a h
    obtain ⟨i,eq⟩ : ∃ i : Fin A.rim.size, A.advance (sector A b i.val)=a := by
      simpa only [w,wordAt,List.mem_ofFn] using h
    exact eq ▸ positive _
  have hw := cuts_complete w pos
  rw [len,total] at hw
  obtain ⟨j,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked w hw)
  have step : w.rotate j=wordAt A (sector A b j) := word_rotate D A b j
  rcases of_decide_eq_true ok with special|covered
  · exact balanced_excludes D A hm hb h8 full ho _ (step.symm.trans special) cap
  · rw [step] at covered
    exact actual_ring_excluded D A (by omega) hb full ho _ (initial_subset covered) cap

end
end DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
