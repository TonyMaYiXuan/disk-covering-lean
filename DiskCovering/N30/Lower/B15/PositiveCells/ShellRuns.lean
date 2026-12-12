module

public import DiskCovering.N30.Lower.B15.PositiveCells.ShellFan

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.ShortCaps Classification.ShortSeparator Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hall : originalBlock M.root=interiorSites M.diagram.center)
variable (i : Fin P.size)

private theorem point_step (hB : M.diagram.B=15) (j : ℕ) (hj : j<width M P hall i) :
    let T:=star M P hall i
    let u:=serial M P hall i ⟨j,by unfold width at hj;omega⟩
    let v:=serial M P hall i ⟨j+1,by unfold width at hj;omega⟩
    v=M.diagram.boundary.next u ∧ Classification.BoundaryFacePrices.face M.diagram u=T.face ⟨j+1,by unfold width at hj;change j<T.length-3 at hj;omega⟩ := by
  let T:=star M P hall i
  have h : j<T.length-3:=hj
  let u:=serial M P hall i ⟨j,by change j<T.length-2;omega⟩
  let v:=serial M P hall i ⟨j+1,by change j+1<T.length-2;omega⟩
  let x:=M.diagram.boundary.owner u
  let y:=M.diagram.boundary.owner v
  let f:=T.face ⟨j+1,by omega⟩
  have xy : x≠y:=by
    intro eq
    change M.diagram.boundary.owner (serial M P hall i _)=M.diagram.boundary.owner (serial M P hall i _) at eq
    rw [serial_eq,serial_eq] at eq
    have hval:=congrArg Fin.val (T.vertex.injective eq)
    change j+1=j+1+1 at hval;omega
  have vx : x=T.vertex ⟨j+1,by omega⟩:=serial_eq M P hall i _
  have vy : y=T.vertex ⟨j+1+1,by omega⟩:=serial_eq M P hall i _
  have xf : x∈f.val:=by rw [vx,T.face_vertices];simp
  have yf : y∈f.val:=by rw [vy,T.face_vertices];simp
  have dir : (x,y)∈directedEdges (positiveTriangle f):=by
    apply (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid M.diagram.normalizedCover f)
      (show (P.vertex i,x)∈_ by rw [vx];exact T.face_direction _)
      (positiveTriangle_vertices f ▸ yf)
      (by rw [vy];exact T.vertex_ne _) xy.symm).1
  have adj:=Classification.ShortCaps.original_pair M.diagram xy xf yf
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  rcases fifteen_consecutive M.diagram hB hU adj with a|b
  · have step : M.diagram.boundary.next u=v:=(path_step M.diagram u 0).symm.trans a
    refine ⟨step.symm,?_⟩
    apply directed_edge_unique M.diagram.normalizedCover _ _ _ (Classification.BoundaryFacePrices.directed M.diagram u)
    rwa [step]
  · have step : M.diagram.boundary.next v=u:=(path_step M.diagram v 0).symm.trans b
    have neg:=boundary_face_directed M.diagram.boundary M.diagram.normalizedCover M.diagram.rho_half v f yf
      (show M.diagram.boundary.owner (M.diagram.boundary.next v)∈f.val by rw [step];exact xf)
    rw [step] at neg
    exact False.elim (positive_no_reverse M.diagram.normalizedCover f dir neg)

theorem order (hB : M.diagram.B=15) (j : ℕ) (hj : j≤width M P hall i) :
    serial M P hall i ⟨j,by have lo:=length_three M P hall i; unfold width at hj;omega⟩ =
      path M.diagram (index M P (previous P i)) j := by
  induction j with
  | zero => exact first_serial M P hall i
  | succ j ih =>
    have step:= (point_step M P hall i hB j (by omega)).1
    rw [path_step,←ih (by omega)]
    exact step

/-- The physical run advances the true boundary order by zero, one or two.
Its SOO faces all lie in the same original diagram. -/
theorem run (hB : M.diagram.B=15) :
    path M.diagram (index M P (previous P i)) (width M P hall i)=index M P i ∧
    ∀ j<width M P hall i,P.vertex i∈(Classification.BoundaryFacePrices.face M.diagram (path M.diagram (index M P (previous P i)) j)).val := by
  refine ⟨(order M P hall i hB _ le_rfl).symm.trans (last_serial M P hall i),?_⟩
  intro j hj
  rw [←order M P hall i hB j hj.le,(point_step M P hall i hB j hj).2,(star M P hall i).face_vertices]
  simp

end
end DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
