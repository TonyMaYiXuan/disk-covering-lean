module

public import DiskCovering.N30.Lower.B15.PositiveCells.BandCells

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Classification.BoundaryFacePrices
open DiskCovering.N30.Lower.B15.Annulus DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows DiskCovering.N30.Lower.B15.PositiveCells.HighLabels DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence
open Classification.FaceStressModel Classification.MinimumStress Classification.LocalBalance
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hall : originalBlock M.root=interiorSites M.diagram.center)
variable (hB : M.diagram.B=15) {b : ℕ} {r : Bool}
include hB

theorem chart_names_thirteen (row : Row) (empty : row.faces=[]) (bound : row.word.length≤13)
    (H : Window M P hall row.word b r) : ∃ C : DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.Chart M.diagram row,
      C.center=centerName M P hB b r ∧ C.reversed=r ∧ C.number=numbering M P hB b r := by
  refine ⟨⟨r,numbering M P hB b r,centerName M P hB b r,named_injective M P hB b r row empty H.1,
    pin_order M P hB b r,pin_owners M P hB b r,?_⟩,rfl,rfl,rfl⟩
  intro t ht
  obtain ⟨j,hj,hit⟩:=List.mem_flatMap.mp ht
  have lim : j<row.word.length:=List.mem_range.mp hj
  let off:=countBefore row.word j
  let m:=(row.word[j]?).getD 0
  have value : m=row.word[j]:=by simp [m,lim]
  change t∈((List.range m).map (fun k=>(owner (off+k),owner (off+k+1),shell j)))++
    (if DiskCovering.N30.Lower.B15.Annulus.full row.word || decide (j+1<row.word.length) then [(shell j,owner (off+m),shell ((j+1)%row.word.length))] else []) at hit
  rcases List.mem_append.mp hit with first|last
  · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp first
    have paid:=true_soo M P hall hB H lim (show k<row.word[j] from value ▸ List.mem_range.mp hk)
    obtain ⟨f,edges,tri⟩:=paid
    refine ⟨f,?_,?_⟩
    · simpa only [owner_name] using edges
    · simpa only [rowTag,Finset.image_insert,Finset.image_singleton,owner_name,shell_name M P hB b r (by omega : j≤12),off] using tri
  · split at last
    next yes =>
      obtain rfl:=List.mem_singleton.mp last
      have join : DiskCovering.N30.Lower.B15.Annulus.full row.word=true ∨ j+1<row.word.length:=by simpa using yes
      have next : (j+1)%row.word.length≤12:=by
        have mlt:=Nat.mod_lt (j+1) (show 0<row.word.length by omega)
        omega
      obtain ⟨f,edges,tri⟩:=true_sso M P hall hB H lim join
      refine ⟨f,?_,?_⟩
      · simpa only [owner_name,shell_name M P hB b r (by omega : j≤12),value,off] using edges
      · simpa only [rowTag,Finset.image_insert,Finset.image_singleton,owner_name,value,off,
          shell_name M P hB b r (by omega : j≤12),shell_name M P hB b r next] using tri
    next no => exact False.elim (List.not_mem_nil last)

theorem chart_names (row : Row) (empty : row.faces=[]) (bound : row.word.length≤12)
    (H : Window M P hall row.word b r) : ∃ C : DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.Chart M.diagram row,
      C.center=centerName M P hB b r ∧ C.reversed=r ∧ C.number=numbering M P hB b r :=
  chart_names_thirteen M P hall hB row empty (by omega) H

theorem chart_of_window (row : Row) (empty : row.faces=[]) (bound : row.word.length≤12)
    (H : Window M P hall row.word b r) : Nonempty (DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.Chart M.diagram row) := by
  obtain ⟨C,_⟩:=chart_names M P hall hB row empty bound H
  exact ⟨C⟩

theorem source_chart (s : Fin 176) (H : Window M P hall (entry s).word b r) :
    Nonempty (DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.Chart M.diagram (entry s)) :=
  chart_of_window M P hall hB (entry s) (DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.shape s).1 (DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.shape s).2.2.1 H

theorem residual (hN : M.count≤30) (hk : P.size=11 ∨ P.size=12) :
    (∃ j r,DiskCovering.N30.Lower.B15.Annulus.Fits (word M P hall) firstResidual j r) ∨
    (∃ j r,DiskCovering.N30.Lower.B15.Annulus.Fits (word M P hall) secondResidual j r) := by
  rcases resolved M P hall hB hk with hit|rem
  · obtain ⟨s,j,rev,fit⟩:=hit
    obtain ⟨chart⟩:=source_chart M P hall hB s (window_of_fits M P hall fit)
    obtain ⟨w,H⟩:=minimum_resolved M
    exact (DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.excluded M hB hN H.toBalanced s chart).elim
  · exact rem

/-- There is no original B15, twelve-shell competitor among all covers
with at most thirty disks. No deep graph, stress or row occurrence is
provided as an input. -/
theorem twelve_excluded (hN : M.count≤30) (size : P.size=12) : False := by
  have all:=fifteen_block M hB (M.same_count.symm ▸ hN)
  have gone (v : List ℕ) (len : v.length=11) {b : ℕ} {r : Bool}
      (hit : Fits (word M P all) v b r) : False:=by
    have e:=hit.2.1 (decide_eq_true (Or.inl (by omega)))
    have length : (word M P all).length=12:=by simp [word,size]
    omega
  rcases residual M P all hB hN (Or.inr size) with ⟨b,r,h⟩|⟨b,r,h⟩
  · exact gone firstResidual (by decide) h
  · exact gone secondResidual (by decide) h

/-- Any original B15 main block with at most ten shell sites is impossible. -/
theorem short_excluded (hN : M.count≤30) (size : P.size≤10) : False := by
  let all:=fifteen_block M hB (M.same_count.symm ▸ hN)
  let w:=word M P all
  have len : w.length=P.size:=by simp [w,word]
  have bounds : ∀ d∈w,d≤2:=by
    intro d hd
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hd
    exact width_le M P all _ hB
  obtain ⟨i,b,rev,hit⟩:=short_cover w (by omega) (word_sum M P all hB (by omega)) bounds
  obtain ⟨chart⟩:=source_chart M P all hB i (window_of_fits M P all hit)
  obtain ⟨weights,H⟩:=minimum_resolved M
  exact DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.excluded M hB hN H.toBalanced i chart

end
end DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
