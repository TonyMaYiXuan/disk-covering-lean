module

public import DiskCovering.N30.Lower.B15.PositiveCells.ShellRuns
public import DiskCovering.N30.Lower.B15.Annulus.WordCover

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.ShortCaps Classification.ShortSeparator Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hall : originalBlock M.root=interiorSites M.diagram.center)

theorem positive_run_of_mixed (o : Fin M.diagram.B)
    (mixed : ¬ IsOwnerFace M.diagram (Classification.BoundaryFacePrices.face M.diagram o)) : ∃ i,0<width M P hall i := by
  let D:=M.diagram
  let f:=Classification.BoundaryFacePrices.face D o
  let x:=D.boundary.owner o
  let y:=D.boundary.owner (D.boundary.next o)
  obtain ⟨_,_,xf,yf,xy,_⟩:=directed_edge_owners D.normalizedCover f (Classification.BoundaryFacePrices.directed D o)
  obtain ⟨s,sf,so⟩:=Finset.not_subset.mp mixed
  have sx : s≠x:=fun e=>so (e ▸ D.boundary.owner_boundary o)
  have sy : s≠y:=fun e=>so (e ▸ D.boundary.owner_boundary _)
  have fs : f.val={s,x,y}:=by
    have xy' : x≠y:=xy
    symm
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro sf (And.intro xf yf)
    · rw [f.card,Finset.card_insert_of_notMem (by simp [sx,sy]),Finset.card_pair xy']
  have sin : s∈originalBlock M.root:=hall.symm ▸ mem_interiorSites.mpr so
  have shell : s∈shellSites D.center :=Finset.mem_filter.mpr ⟨mem_interiorSites.mpr so,
    x,D.boundary.owner_boundary o,original_pair D sx sf xf⟩
  have rim : s∈Finset.univ.image P.vertex:=P.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨sin,shell⟩
  obtain ⟨i,_,site⟩:=Finset.mem_image.mp rim
  let T:=star M P hall i
  have far : ¬ f.val⊆originalBlock M.root:=fun sub=>
    (mem_interiorSites.mp (originalBlock_subset M.root (sub xf))) (D.boundary.owner_boundary o)
  obtain ⟨j,eq⟩:=T.face_complete f far (site.symm ▸ sf)
  have unique (k : Fin P.size) (hk : P.vertex k∈f.val) : k=i:=by
    have nq:=mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem k)).1)
    rw [fs] at hk
    rcases Finset.mem_insert.mp hk with e|ab
    · exact P.vertex.injective (e.trans site.symm)
    · rcases Finset.mem_insert.mp ab with e|e
      · exact False.elim (nq (e ▸ D.boundary.owner_boundary o))
      · exact False.elim (nq ((Finset.mem_singleton.mp e) ▸ D.boundary.owner_boundary _))
  refine ⟨i,?_⟩
  by_contra! bad
  have lo : 3≤T.length:=length_three M P hall i
  have len : T.length=3:=by change T.length-3≤0 at bad;omega
  have eqsites:=T.face_vertices j
  rw [eq] at eqsites
  have hj:=j.isLt
  by_cases zero : j.val=0
  · have prev : P.vertex (previous P i)∈f.val:=by
      rw [eqsites]
      have h0 : (⟨j.val,by omega⟩ : Fin T.length)=⟨0,by omega⟩:=Fin.ext zero
      rw [h0,T.first_eq];simp
    have e:=congrArg P.vertex (unique _ prev)
    have ne:=P.consecutive_ne D.normalizedCover (previous P i)
    rw [next_previous] at ne
    exact ne e
  · have last : j.val+1=T.length-1:=by omega
    have nxt : P.vertex (finRotate P.size i)∈f.val:=by
      rw [eqsites]
      have h1 : (⟨j.val+1,by omega⟩ : Fin T.length)=⟨T.length-1,by omega⟩:=Fin.ext last
      rw [h1,T.last_eq];simp
    exact (P.consecutive_ne D.normalizedCover i) (congrArg P.vertex (unique _ nxt)).symm

private theorem positive_run (hB : M.diagram.B=15) : ∃ i,0<width M P hall i := by
  let o : Fin M.diagram.B:=⟨0,by omega⟩
  exact positive_run_of_mixed M P hall o (no_owner_face_fifteen M.diagram hB
    (M.diagram.rho_lt.trans radius_lt_upperRadius) M.root (Classification.BoundaryFacePrices.face M.diagram o))

def shellAt (j : ℕ) : Fin P.size := ⟨j%P.size,Nat.mod_lt _ (by have :=P.size_ge_three;omega)⟩
def widths (j : ℕ) := width M P hall (shellAt M P j)
def walked (j : ℕ) := ∑ k∈Finset.range j,widths M P hall k
def start := index M P (previous P (shellAt M P 0))

theorem shell_step (j : ℕ) : shellAt M P (j+1)=finRotate P.size (shellAt M P j) := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  exact (Nat.mod_add_mod _ _ _).symm

private theorem index_prev (j : ℕ) : previous P (shellAt M P (j+1))=shellAt M P j:=by
  rw [shell_step];exact (finRotate P.size).symm_apply_apply _

theorem path_add (i : Fin M.diagram.B) (a b : ℕ) :
    path M.diagram (path M.diagram i a) b=path M.diagram i (a+b) := by
  rw [Nat.add_comm a b,Classification.ShortSeparator.path,Classification.ShortSeparator.path,Classification.ShortSeparator.path,Function.iterate_add_apply]

theorem before (hB : M.diagram.B=15) (j : ℕ) :
    path M.diagram (start M P) (walked M P hall j)=index M P (previous P (shellAt M P j)) := by
  induction j with
  | zero => simp [walked,start,Classification.ShortSeparator.path]
  | succ j ih =>
    simp only [walked,Finset.sum_range_succ]
    rw [←path_add,show (∑ k∈Finset.range j,widths M P hall k)=walked M P hall j from rfl,ih,index_prev]
    exact (run M P hall (shellAt M P j) hB).1

theorem range_sum (f : ℕ→ℕ) (n : ℕ) : ((List.range n).map f).sum=∑ i∈Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Finset.sum_range_succ,ih]

def word := (List.range P.size).map (widths M P hall)

theorem word_sum (hB : M.diagram.B=15) (small : P.size≤14) : (word M P hall).sum=15 := by
  let d:=walked M P hall P.size
  have total : (word M P hall).sum=d:=by
    change ((List.range P.size).map _).sum=∑ j∈Finset.range P.size,_
    exact range_sum _ _
  have q:=before M P hall hB P.size
  have eq : shellAt M P P.size=shellAt M P 0:=by apply Fin.ext;simp [shellAt]
  rw [eq] at q
  have periodic:=congrArg Fin.val q
  change ((finRotate M.diagram.B)^[d] (start M P)).val=(start M P).val at periodic
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val] at periodic
  let b := (start M P).val
  change (b + d) % M.diagram.B = b at periodic
  rw [hB] at periodic
  have pbound : b < 15 := by have := (start M P).isLt; omega
  have limit : d≤P.size*2:=by
    change (∑j∈Finset.range P.size,widths M P hall j)≤_
    exact (Finset.sum_le_sum (fun j _=>width_le M P hall (shellAt M P j) hB)).trans_eq (by simp)
  obtain ⟨i,pos⟩:=positive_run M P hall hB
  have rank : shellAt M P i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have lower : widths M P hall i.val≤d:=by
    apply Finset.single_le_sum (f:=widths M P hall) (fun _ _=>Nat.zero_le _)
    exact Finset.mem_range.mpr i.isLt
  have positive : 0<d:=(by simpa [widths,rank] using pos : 0<widths M P hall i.val).trans_le lower
  omega

theorem resolved (hB : M.diagram.B=15) (hk : P.size=11 ∨ P.size=12) : DiskCovering.N30.Lower.B15.Annulus.Resolved (word M P hall) := by
  apply DiskCovering.N30.Lower.B15.Annulus.receiver_cover
  · simpa [word] using hk
  · exact word_sum M P hall hB (by omega)
  · intro d hd
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hd
    exact width_le M P hall _ hB

end
end DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
