module

public import DiskCovering.N29.Lower.Residual.Bridge.FourGroups
public import DiskCovering.N29.Lower.Residual.Bridge.DynamicTerminal
public import DiskCovering.N29.Lower.Residual.Support17

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
open DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf (support_count_of_profile)
open DiskCovering.N29.Lower.Residual.Receiver (deep)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Twelve.Classification.SharpShell DiskCovering.N29.Lower.Classification.SharpShell DiskCovering.N29.Lower.Classification.OriginalArea
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n}

theorem central_minimum (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (Y : Orientation D.labels) (positive : ∀ f,0<tripleArea d (Y.val f)) :
    13094/1000*r^2<∑ f∈onBlock D.labels.1 Q,raw Y d f := by
  have sz : (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1).card=9 := P.size_eq.symm.trans hs
  let PropAt := fun (m : ℕ) (w : Fin n→Point) (_ : ℝ) (v o : Fin m→Fin n) =>
    DiskCovering.N29.Lower.Classification.BlockStokes.Identity Y Q w v ∧ 8≤(Finset.univ.image o).card
  obtain ⟨v,o,α,L,G,_,forward,disk,many⟩ := original_nine_positive_with A hu
    (by
      calc
        n = 29 := hn
        _ < _ := by rw [hb,T.eleven]; decide) (by omega) sz PropAt
    (fun v o => by
      by_cases num : 8≤(Finset.univ.image o).card
      · simpa [PropAt,num] using DiskCovering.N29.Lower.Classification.BlockStokes.closed Y Q v
      · simp [PropAt,num])
    (by
      intro ε e C root V sample small hf hQ hd _
      have bind := block_shell_labels sample C (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small;linarith) hf root
      have size : V.size=9 := by
        change (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)).card=9 at sz
        rw [←hQ,bind,←V.size_eq_shell_card] at sz
        exact sz
      have B : (unitBoundaryCells e).card=17 := by rwa [sample.boundary_labels]
      exact ⟨hQ ▸ DiskCovering.N29.Lower.Classification.BlockStokes.sample sample.normalized root V Y hf,
        support_count_of_profile V ((support_profile sample.normalized C root hd V small).2.2.1 B size)⟩)
  have low : (13094/1000:ℝ)<DiskCovering.N29.Lower.Classification.SharpShell.total d v := by
    rcases Classification.BridgeFour.roles o rfl many with inj|⟨z,mem,pair,seven,single⟩
    · exact lt_trans (by norm_num : (13094/1000:ℝ)<66/5)
        (nine_singletons (D:=D) M W hu hb L G forward inj)
    · exact Classification.BridgeFour.area (D:=D) M W hu hb L G forward z mem pair seven single
  have same : (∑ i,cross (d (v i)) (d (v (finRotate 9 i))))/2=∑ f∈onBlock D.labels.1 Q,raw Y d f := by
    unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at disk
    rw [disk,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f hf
    have fm := (Finset.mem_filter.mp hf).1
    rw [DiskCovering.N29.Lower.Classification.BlockStokes.mass,dite_eq_left fm,abs_of_pos (positive ⟨f,fm⟩),raw,dite_eq_left fm]
  by_contra! un
  apply (not_le.mpr low) (DiskCovering.N29.Lower.Classification.SharpShell.to_physical (K:=(13094/1000:ℝ)) (by norm_num) M.covering.1 hu ?_)
  linarith only [un,same]

/-- All eleven actual faces contain the complete star of either deep site.
A four-neighbor site would spend at most 4 + 7 A, below the shell minimum. -/
theorem deep_five (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    {z : Fin n} (deep : z∈Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) :
    5≤(neighbors D.labels.1 z).card := by
  obtain ⟨Y,pos⟩ := D.incidences.recurs.original_orientation M
  let F := onBlock D.labels.1 Q
  let U := D.labels.1.filter (fun t => z∈t)
  have no : z∉positiveOwners d := Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  have ⟨floor,count⟩ := deep_degree T A deep
  by_contra! low
  have four : (neighbors D.labels.1 z).card=4 := by omega
  have actual : F.filter (fun t => z∈t)=U := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1,(Finset.mem_filter.mp ht).2⟩
    · rw [count];exact (original_degree D no).2.le
  have sub : U⊆F := by rw [←actual];exact Finset.filter_subset _ _
  have usize : U.card=4 := (original_degree D no).2.trans four
  have fsize : F.card=11 := by have h := P.face_count;have := T.eleven;dsimp only [F];omega
  have rest := Finset.sum_le_sum (s:=F \ U) (fun t hm =>
    raw_cap Y M.covering (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1)
  rw [Finset.sum_const,Finset.card_sdiff_of_subset sub,fsize,usize] at rest
  have own := DiskCovering.N29.Lower.Classification.FourLink.star D M Y no four
  change (∑ t∈U,raw Y d t)≤4*r^2 at own
  have combined := Finset.sum_sdiff (f:=raw Y d) sub
  have min := central_minimum T A M W hu hn P hs Y pos
  change 13094/1000*r^2<∑ t∈F,raw Y d t at min
  norm_num [faceCap,nsmul_eq_mul] at rest
  nlinarith only [own,combined,min,rest,sq_nonneg r]

theorem five_remaining {eligible : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id→Prop} (S : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.CoreScope eligible D Q x)
    (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.CoreWith 5 eligible D Q x := by
  obtain ⟨i,k,g,f,id,fail,other,src,mirror,R,L,counts,top⟩ := S
  refine ⟨i,k,g,f,id,fail,other,src,mirror,R,L,counts,?_⟩
  rcases top with paid|⟨miss,z,deep,label,_,lo⟩
  · exact Or.inl paid
  · exact Or.inr ⟨miss,z,deep,label,deep_five T A M W hu hn P hs deep,lo⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
