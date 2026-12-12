module

public import DiskCovering.N30.Lower.B15.PositiveCells.BandNames

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Classification.BoundaryFacePrices
open DiskCovering.N30.Lower.B15.Annulus hiding full
open DiskCovering.N30.Lower.B15.PositiveCells.HighLabels DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence Fin.NatCast
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=interiorSites M.diagram.center)
variable (hB : M.diagram.B=15) {b : ℕ} {r : Bool} {w : List ℕ}

def cellAt (rev : Bool) (a b c : Fin M.diagram.m) : Prop :=
  ∃ f : M.diagram.Face,(if rev then (b,a) else (a,b))∈directedEdges (positiveTriangle f) ∧ {a,b,c}=f.val

private theorem outer_cell {k : Fin M.diagram.B} {s : Fin M.diagram.m}
    (hs : s∉unitBoundaryCells M.diagram.center) (hk : s∈(face M.diagram k).val) :
    let a:=M.diagram.boundary.owner k
    let c:=M.diagram.boundary.owner (M.diagram.boundary.next k)
    cellAt M false a c s ∧ cellAt M true c a s := by
  let D:=M.diagram
  let a:=D.boundary.owner k
  let c:=D.boundary.owner (D.boundary.next k)
  let f:=face D k
  have ed:=directed D k
  obtain ⟨_,_,ha,hc,ac,_⟩:=directed_edge_owners D.normalizedCover f ed
  have av : a≠s:=fun eq=>hs (eq ▸ D.boundary.owner_boundary k)
  have cv : c≠s:=fun eq=>hs (eq ▸ D.boundary.owner_boundary _)
  have eq : {a,c,s}=f.val:=by
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro ha (And.intro hc hk)
    · rw [f.card];simp [a,c,av,cv,ac]
  exact ⟨⟨f,ed,eq⟩,⟨f,ed,by simpa only [Finset.insert_comm c a,a,c,D] using eq⟩⟩

theorem true_soo (H : Window M P full w b r) {j t : ℕ} (hj : j<w.length) (ht : t<w[j]) :
    let a:=countBefore w j+t
    cellAt M r (physicalOwner M P hB b r (a:Fin 15)) (physicalOwner M P hB b r ((a+1:ℕ):Fin 15))
      (physicalShell M P b r j) := by
  let D:=M.diagram
  let i:=shifted M P b r j
  let a:=countBefore w j+t
  let k:=if r then w[j]-(t+1) else t
  let s:=path D (index M P (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)) k
  let u:=if r then a+1 else a
  let v:=if r then a else a+1
  have off : k<width M P full i:=by rw [←H.2.2 j hj];cases r <;> dsimp [k] <;> omega
  have start : seat M P hB b r u=Fin.cast hB s:=by
    have h:=within_seat M P full hB H j t hj ht
    cases r <;> simpa only [a,u,k,s,i,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] using h
  have add1 : seat M P hB b r v=seat M P hB b r u+1:=by
    cases r <;> (simp [seat,u,v,travel,Nat.cast_add,Nat.cast_one]; abel)
  have finish : seat M P hB b r v=Fin.cast hB (D.boundary.next s):=
    add1.trans ((congrArg (fun q:Fin 15=>q+1) start).trans (owner_step M hB _).symm)
  have p (j : ℕ) (k : Fin D.B) (h : seat M P hB b r j=Fin.cast hB k) :
      physicalOwner M P hB b r (j:Fin 15)=D.boundary.owner k:=by
    change M.diagram.boundary.owner (Fin.cast hB.symm (seat M P hB b r j))=M.diagram.boundary.owner k
    exact congrArg M.diagram.boundary.owner (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h))
  have cell:=outer_cell M (k:=s) (s:=P.vertex i)
    (mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1))
    ((run M P full i hB).2 _ off)
  have left:=p u s start
  have right:=p v _ finish
  cases r with
  | false =>
    change cellAt M false (physicalOwner M P hB b false (u:Fin 15)) (physicalOwner M P hB b false (v:Fin 15)) (P.vertex i)
    rw [left,right];exact cell.1
  | true =>
    change cellAt M true (physicalOwner M P hB b true (v:Fin 15)) (physicalOwner M P hB b true (u:Fin 15)) (P.vertex i)
    rw [left,right];exact cell.2

private theorem inner_cell (i : Fin P.size) :
    let x:=P.vertex i
    let y:=P.vertex (finRotate P.size i)
    let o:=P.support i
    cellAt M false x o y ∧ cellAt M true y o x := by
  let x:=P.vertex i
  let y:=P.vertex (finRotate P.size i)
  let o:=P.support i
  let f:=P.outsideFace i
  have ed:=P.outside_edge i
  have neq (z : Fin P.size) : P.support i≠P.vertex z:=fun eq=>
    mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem z)).1) (eq ▸ P.support_outer i)
  have mem : o∈(positiveTriangle f).vertices:=by rw [positiveTriangle_vertices,P.outside_vertices];simp [o]
  have angles:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid M.diagram.normalizedCover f)
    ed mem (neq _) (neq _)
  have eq:=P.outside_vertices i
  exact ⟨⟨f,angles.1,by rw [eq];ext z;simp only [Finset.mem_insert,Finset.mem_singleton];tauto⟩,
    ⟨f,angles.2,by rw [eq];ext z;simp only [Finset.mem_insert,Finset.mem_singleton];tauto⟩⟩

theorem true_sso (H : Window M P full w b r) {j : ℕ} (hj : j<w.length)
    (join : DiskCovering.N30.Lower.B15.Annulus.full w=true ∨ j+1<w.length) :
    cellAt M r (physicalShell M P b r j) (physicalOwner M P hB b r ((countBefore w j+w[j]:ℕ):Fin 15))
      (physicalShell M P b r ((j+1)%w.length)) := by
  let i:=shifted M P b r j
  let n:=shifted M P b r (j+1)
  have same : shifted M P b r ((j+1)%w.length)=n:=by
    by_cases last : j+1=w.length
    · have small:=join.resolve_right (by omega)
      have all:=H.2.1 small
      dsimp [n];rw [last,all,Nat.mod_self]
      simpa only [Nat.zero_add] using (shifted_period M P b r 0).symm
    · rw [Nat.mod_eq_of_lt (by omega : j+1<w.length)]
  have step:=shifted_step M P b r j
  have phase:=after_seat M P full hB H j hj
  have at_o : physicalOwner M P hB b r ((countBefore w j+w[j]:ℕ):Fin 15)=
      P.support (if r then DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i else i) := by
    rw [←DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P (if r then DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i else i)]
    apply congrArg M.diagram.boundary.owner
    change Fin.cast hB.symm (seat M P hB b r _)=_
    rw [phase];simp [endAt,ShellFan.phase,i,index]
  change cellAt M r (P.vertex i) _ (P.vertex _)
  rw [same,at_o]
  cases r with
  | false =>
    change n=finRotate P.size i at step
    rw [step];exact (inner_cell M P i).1
  | true =>
    change finRotate P.size n=i at step
    have prev : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i=n:=by rw [←step];exact (finRotate P.size).symm_apply_apply _
    simp only [ite_true]
    rw [prev,←step]
    exact (inner_cell M P n).2

end
end DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
