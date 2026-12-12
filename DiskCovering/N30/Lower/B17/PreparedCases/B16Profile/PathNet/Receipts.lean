module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Collar
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile
open DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile (OrientedRim)
open DiskCovering.N30.Lower.Classification (StrictModel)
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile (singles)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
open B15.PositiveCells.ShellFan
open scoped Classical BigOperators
noncomputable section

def ten (j : ℕ) : Fin 10 := ⟨j%10,by omega⟩

private theorem turn (j : ℕ) : ten (j+1)=finRotate 10 (ten j):=by
  apply Fin.ext
  rw [finRotate_val]
  exact (Nat.mod_add_mod _ _ _).symm

theorem subtotal (t : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Word) (j : ℕ) :
    DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t (j+1)=DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t j+(t (ten j)).val := by
  unfold DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before
  simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]; rfl

theorem recv_range (t : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Word) (all : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t 10=16) (p : Fin 16) :
    DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.receiver t p.val).val≤p.val ∧ p.val<DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t ((DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.receiver t p.val).val+1) := by
  have final : p.val<DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t (9+1):=all.symm ▸ p.isLt
  have ex : ∃ k : ℕ,p.val<DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t (k+1):=⟨9,final⟩
  let m:=Nat.find ex
  have last : p.val<DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t (m+1):=Nat.find_spec ex
  have small : m≤9:=Nat.find_min' ex final
  let i : Fin 10:=⟨m,by omega⟩
  have first : ∀ k<m,¬p.val<DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t (k+1):=fun _ h=>Nat.find_min ex h
  have found : ((List.finRange 10).find? (fun k=>decide (p.val<DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t (k.val+1))))=some i:=by
    rw [List.finRange]
    change List.find? _ (List.ofFn id) = some (id i)
    rw [List.find?_ofFn_eq_some_of_injective (f:=id) Function.injective_id]
    exact ⟨decide_eq_true last,fun k hk h=>first k.val hk (of_decide_eq_true h)⟩
  have chosen : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.receiver t p.val=i:=by simp [DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.receiver,found]
  rw [chosen];change DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t m≤p.val ∧ _
  refine ⟨?_,last⟩
  by_cases z : m=0
  · rw [z]; exact Nat.zero_le _
  · have low:=first (m-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤m)] at low
    omega

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (K : OrientedRim M P)

structure Collar where
  word : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Word
  start : Fin M.diagram.B
  total : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before word 10=16
  sso : ∀ i,P.support (K.edge i)=M.diagram.boundary.owner (path M.diagram start (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before word (i.val+1)))
  soo : ∀ p : Fin 16,P.vertex (K.edge (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.receiver word p.val))∈
    (DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face M.diagram (path M.diagram start p.val)).val

theorem collar (hall : originalBlock M.root=Q M.diagram) (hn : M.diagram.m=29) (hb : M.diagram.B=16) :
    Nonempty (Collar M P K) := by
  let D:=M.diagram
  let idx:=B15.PositiveCells.ShellFan.index M P
  let t : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Word:=fun i=>⟨width M P hall (K.edge i),by have lim:=width16 M P hall hn hb (K.edge i);omega⟩
  let b:=idx (previous P (K.edge 0))
  have next (j : ℕ) : previous P (K.edge (ten (j+1)))=K.edge (ten j):=by
    rw [turn,K.step];exact (finRotate P.size).symm_apply_apply _
  have identity (j : ℕ) : path D b (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t j)=idx (previous P (K.edge (ten j))):=by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [subtotal,←path_add M,next,ih]
      exact (run16 M P hall hn hb _).1
  have final:=identity 10
  have hten : ten 10=0:=rfl
  rw [hten] at final
  have loop:=congrArg Fin.val final
  change ((finRotate D.B)^[DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t 10] b).val=b.val at loop
  rw [finRotate_iterate_val] at loop
  have hb' : D.B = 16 := hb
  have bmod : (b.val+DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t 10)%16=b.val :=
    (congrArg (fun m=>(b.val+DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t 10)%m) hb'.symm).trans loop
  have bsmall : b.val < 16 := b.isLt.trans_eq hb'
  have upper (j : ℕ) : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t j≤2*j:=by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [subtotal]
      have sm:=(t (ten j)).isLt
      omega
  let o : Fin D.B:=⟨0,by omega⟩
  have single : DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face D o∈layer D (Q D) 1:=by
    rw [←singles D M.root hn hb (D.rho_lt.trans radius_lt_upperRadius)]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨j,pos⟩:=positive_run_of_mixed M P hall o (mixed D _ single)
  obtain ⟨i,e⟩:=K.bij.2 j
  have hit : ten i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have part : (t i).val≤DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t 10:=by
    rw [DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before,range_sum]
    have p:=Finset.single_le_sum (f:=fun j=>(t (ten j)).val) (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr i.isLt)
    rw [hit] at p;exact p
  have yes : 0<(t i).val:=by change 0<width M P hall (K.edge i);rwa [e]
  have sum : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t 10=16:=by have hi:=upper 10;omega
  refine ⟨⟨t,b,sum,?_,?_⟩⟩
  · intro i
    have s:=identity (i.val+1)
    rw [next,show ten i.val=i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at s
    rw [s];exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq D.boundary P _).symm
  · intro p
    let i:=DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.receiver t p.val
    obtain ⟨lo,hi⟩:=recv_range t sum p
    change DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t i.val≤p.val at lo
    change p.val<DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t (i.val+1) at hi
    have e : ten i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [subtotal,e] at hi
    let j:=p.val-DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t i.val
    have small : j<width M P hall (K.edge i):=by change j<(t i).val;dsimp only [j];omega
    have paid:=(run16 M P hall hn hb (K.edge i)).2 j small
    have eq:=identity i.val
    rw [e] at eq
    dsimp only [D,idx] at eq
    rw [←eq,path_add M,show DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t i.val+j=p.val by dsimp only [j];omega] at paid
    exact paid

end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile
