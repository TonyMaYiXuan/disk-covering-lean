module

public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Core
public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Net
public import DiskCovering.N30.Lower.B15.PositiveCells.ShellWord

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile
open DiskCovering.N30.Lower.Classification (StrictModel)
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile (singles)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
open B15.PositiveCells.ShellFan
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hall : originalBlock M.root=Q M.diagram) (hn : M.diagram.m=29) (hb : M.diagram.B=16)

include hn hb in
private theorem original_step (i : Fin P.size) (j : ℕ) (hj : j<width M P hall i) :
    let T:=star M P hall i
    let u:=serial M P hall i ⟨j,by unfold width at hj;omega⟩
    let v:=serial M P hall i ⟨j+1,by unfold width at hj;omega⟩
    v=M.diagram.boundary.next u ∧ DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face M.diagram u=T.face ⟨j+1,by unfold width at hj; dsimp only [T]; omega⟩ := by
  let D:=M.diagram
  let T:=star M P hall i
  have h : j<T.length-3:=hj
  let u:=serial M P hall i ⟨j,by dsimp only [T] at h; omega⟩
  let v:=serial M P hall i ⟨j+1,by dsimp only [T] at h; omega⟩
  let x:=D.boundary.owner u
  let y:=D.boundary.owner v
  let f:=T.face ⟨j+1,by omega⟩
  have vx : x=T.vertex ⟨j+1,by omega⟩:=serial_eq M P hall i _
  have vy : y=T.vertex ⟨j+1+1,by omega⟩:=serial_eq M P hall i _
  have xy : x≠y:=by rw [vx,vy];intro e;have n:=congrArg Fin.val (T.vertex.injective e);change j+1=j+1+1 at n;omega
  have labels : f.val={P.vertex i,x,y}:=by rw [vx,vy];exact T.face_vertices _
  have dir : (x,y)∈directedEdges (positiveTriangle f):=by
    apply (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover f)
      (show (P.vertex i,x)∈_ by rw [vx];exact T.face_direction _)
      (positiveTriangle_vertices f ▸ (show y∈f.val by rw [labels];simp))
      (by rw [vy];exact T.vertex_ne _) xy.symm).1
  have shell : P.vertex i∈Q D:=hall ▸ (Finset.mem_inter.mp (P.vertex_mem i)).1
  have act : f∈layer D (Q D) 1:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have e : f.val∩Q D={P.vertex i}:=by
      ext z
      rw [labels,Finset.mem_inter,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton,Finset.mem_singleton]
      constructor
      · rintro ⟨eq|eq|eq,inside⟩
        · exact eq
        · exact ((out D u) (by change x∈Q D; exact eq ▸ inside)).elim
        · exact ((out D v) (by change y∈Q D; exact eq ▸ inside)).elim
      · rintro rfl; exact ⟨Or.inl rfl,shell⟩
    rw [e,Finset.card_singleton]
  rw [←singles D M.root hn hb (D.rho_lt.trans radius_lt_upperRadius)] at act
  obtain ⟨a,_,ea⟩:=Finset.mem_image.mp act
  obtain ⟨af,bf,ne⟩:=boundary_labels D a
  rw [ea,labels] at af bf
  have which {q : Fin D.B} (inside : D.boundary.owner q∈({P.vertex i,x,y}:Finset _)) : q=u ∨ q=v:=by
    rw [Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at inside
    rcases inside with eq|eq|eq
    · exact ((out D q) (by change D.boundary.owner q∈Q D; exact eq.symm ▸ shell)).elim
    · exact Or.inl (D.boundary.owner_injective eq)
    · exact Or.inr (D.boundary.owner_injective eq)
  have order:=DiskCovering.N30.Lower.Classification.BoundaryFacePrices.directed D a
  rw [ea] at order
  rcases which af with aeq|aeq <;> rcases which bf with beq|beq
  · exact (ne (congrArg D.boundary.owner (aeq.trans beq.symm))).elim
  · exact ⟨beq.symm.trans (congrArg D.boundary.next aeq),
      (congrArg (DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face D) aeq.symm).trans ea⟩
  · change (D.boundary.owner a,D.boundary.owner (D.boundary.next a))∈_ at order
    rw [show D.boundary.next a=u from beq,aeq] at order
    exact (positive_no_reverse D.normalizedCover f dir order).elim
  · exact (ne (congrArg D.boundary.owner (aeq.trans beq.symm))).elim

include hn hb in
private theorem serial_path (i : Fin P.size) (j : ℕ) (hj : j≤width M P hall i) :
    serial M P hall i ⟨j,by have lo:=length_three M P hall i; unfold width at hj;omega⟩ =
      path M.diagram (B15.PositiveCells.ShellFan.index M P (previous P i)) j := by
  induction j with
  | zero => exact first_serial M P hall i
  | succ j ih =>
    have step:=(original_step M P hall hn hb i j (by omega)).1
    rw [path_step,←ih (by omega)]
    exact step

include hn hb in
theorem run16 (i : Fin P.size) :
    path M.diagram (B15.PositiveCells.ShellFan.index M P (previous P i)) (width M P hall i)=
      B15.PositiveCells.ShellFan.index M P i ∧
    ∀ j<width M P hall i,P.vertex i∈(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face M.diagram
      (path M.diagram (B15.PositiveCells.ShellFan.index M P (previous P i)) j)).val := by
  refine ⟨(serial_path M P hall hn hb i _ le_rfl).symm.trans (last_serial M P hall i),?_⟩
  intro j hj
  rw [←serial_path M P hall hn hb i j hj.le,(original_step M P hall hn hb i j hj).2,(star M P hall i).face_vertices]
  simp

include hn hb in
theorem width16 (i : Fin P.size) : width M P hall i≤2 := by
  let D:=M.diagram
  let T:=star M P hall i
  let w:=width M P hall i
  let start:=B15.PositiveCells.ShellFan.index M P (previous P i)
  let label (j : Fin w) : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.ports D (P.vertex i):=
    ⟨path D start j.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(run16 M P hall hn hb i).2 _ j.isLt⟩⟩
  have inj : Function.Injective label:=by
    intro u v e
    have raw:=congrArg (DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face D) (congrArg Subtype.val e)
    change DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face D (path D start u.val)=DiskCovering.N30.Lower.Classification.BoundaryFacePrices.face D (path D start v.val) at raw
    rw [←serial_path M P hall hn hb i _ u.isLt.le,←serial_path M P hall hn hb i _ v.isLt.le,
      (original_step M P hall hn hb i _ u.isLt).2,(original_step M P hall hn hb i _ v.isLt).2] at raw
    have eq:=congrArg Fin.val (T.face.injective raw)
    change u.val+1=v.val+1 at eq
    exact Fin.ext (by omega)
  have lower:=Fintype.card_le_of_injective label inj
  rw [Fintype.card_fin,Fintype.card_coe] at lower
  exact lower.trans (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.ports_le_two D (hall ▸ (Finset.mem_inter.mp (P.vertex_mem i)).1) hn hb (D.rho_lt.trans radius_lt_upperRadius))

end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile
