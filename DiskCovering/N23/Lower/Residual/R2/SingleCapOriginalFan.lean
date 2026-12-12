module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapPlacement
public import DiskCovering.N23.Lower.Classification.B15ArcBlocks
public import DiskCovering.Geometry.Basic.OrthogonalPhase

@[expose] public section

/-! Away from the unit base, every peeled fan step is the original
successive owner step. Thus the seven-owner window has its complete
original lifted span, including a possible crossing of the chart cut. -/
namespace DiskCovering.N23.Lower.Residual.R2
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.B15ShortEars
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel
open scoped BigOperators Classical
noncomputable section

namespace SingleCapFrame
variable {D : StrictVoronoiCover} {P : D.B15Ear} (F : SingleCapFrame P)

theorem fanPosition_ne_base (i : Fin 7) (hi : i≠0)
    (k : Fin (D.fanLength (F.rimIndex i))) : P.fanOwner F.outside (F.rimIndex i) k.castSucc≠0 := by
  intro he
  let z : Fin (D.fanLength F.base):=⟨0,by rw [F.base_length];decide⟩
  have hz : P.fanPosition F.outside ⟨F.base,z⟩=0 := by
    change P.fanOwner F.outside F.base z.castSucc=0
    have hcast : z.castSucc=0 := Fin.ext rfl
    rw [hcast,F.first]
  have hp : P.fanPosition F.outside ⟨F.rimIndex i,k⟩=
      P.fanPosition F.outside ⟨F.base,z⟩ := he.trans hz.symm
  have h:=congrArg Sigma.fst (P.fanPosition_injective F.outside hp)
  exact hi (F.rimEquiv.injective (h.trans F.rimIndex_zero.symm))

theorem original_next (i : Fin 7) (hi : i≠0)
    (k : Fin (D.fanLength (F.rimIndex i))) :
    D.fanOwner F.outside (F.rimIndex i) k.succ=
      finRotate D.B (D.fanOwner F.outside (F.rimIndex i) k.castSucc) := by
  rw [P.original_fanOwner,P.fanOwner_next,Classification.PeeledFifteen.gamma_next,
    ite_eq_right (F.fanPosition_ne_base i hi k),P.index_next,P.original_fanOwner]

theorem original_iterate (i : Fin 7) (hi : i≠0)
    (k : Fin (D.fanLength (F.rimIndex i)+1)) :
    D.fanOwner F.outside (F.rimIndex i) k=
      advance (D.fanOwner F.outside (F.rimIndex i) 0) k.val := by
  refine Fin.induction ?_ ?_ k
  · rfl
  · intro j hj
    rw [F.original_next i hi j,hj]
    simp only [advance,Fin.val_castSucc,Fin.val_succ,Function.iterate_succ_apply']

theorem original_fan_set (i : Fin 7) (hi : i≠0) :
    D.fanOwners F.outside (F.rimIndex i)=
      Classification.B15ArcBlocks.window (D.fanOwner F.outside (F.rimIndex i) 0) (F.fan i+1) := by
  unfold Classification.StrictVoronoiCover.fanOwners Classification.B15ArcBlocks.window
  apply Finset.image_congr
  intro k _
  exact F.original_iterate i hi k

end SingleCapFrame

namespace SingleCapWindow
variable {D : StrictVoronoiCover} {P : D.B15Ear} {F : SingleCapFrame P}
  (W : SingleCapWindow F true)

def firstOwner : Fin D.B := D.fanOwner F.outside (F.rimIndex (start W.rev)) 0
def originalOwner (k : Fin 7) : Fin D.B := advance W.firstOwner k.val
def originalTurn (k : ℕ) : ℝ := D.ownerArcChart.lift ((W.firstOwner.val+k : ℕ) : ℤ)

theorem pair_lengths : D.fanLength (F.rimIndex (start W.rev))=3 ∧
    D.fanLength (F.rimIndex (finRotate 7 (start W.rev)))=3 := by
  change F.fan (start W.rev)=3 ∧ F.fan (finRotate 7 (start W.rev))=3
  have hf:=W.focus_length
  have ho:=W.other_length rfl
  cases hr : W.rev
  · change F.fan 1=3 ∧ F.fan 2=3
    exact ⟨by simpa only [hr,focus,Bool.false_eq_true,ite_false,ite_true] using hf,
      by simpa only [hr,other,Bool.false_eq_true,ite_false] using ho⟩
  · change F.fan 5=3 ∧ F.fan 6=3
    exact ⟨by simpa only [hr,other,ite_true] using ho,
      by simpa only [hr,focus,ite_true] using hf⟩

theorem pair_nonbase : start W.rev≠(0 : Fin 7) ∧ finRotate 7 (start W.rev)≠0 := by
  cases W.rev <;> decide +kernel

theorem originalOwner_injective : Function.Injective W.originalOwner := by
  intro i j he
  apply Fin.ext
  have h:=congrArg Fin.val he
  simp only [originalOwner,advance,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,P.boundary] at h
  have hi:=i.isLt
  have hj:=j.isLt
  have ha:=W.firstOwner.isLt
  simp only [P.boundary] at ha
  omega

theorem second_first : D.fanOwner F.outside
    (F.rimIndex (finRotate 7 (start W.rev))) 0=advance W.firstOwner 3 := by
  rw [←F.rimIndex_next,D.fanOwner_first,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply]
  rw [←D.fanOwner_last F.outside (F.rimIndex (start W.rev))]
  have h:=F.original_iterate (start W.rev) W.pair_nonbase.1
    (Fin.last (D.fanLength (F.rimIndex (start W.rev))))
  simpa only [Fin.val_last,W.pair_lengths.1,firstOwner] using h

theorem originalOwner_left (k : Fin 4) : W.originalOwner ⟨k.val,by omega⟩=
    D.fanOwner F.outside (F.rimIndex (start W.rev))
      ⟨k.val,by have h:=W.pair_lengths.1;have hk:=k.isLt;omega⟩ := by
  symm
  exact F.original_iterate _ W.pair_nonbase.1 _

theorem originalOwner_right (k : Fin 4) : W.originalOwner ⟨3+k.val,by omega⟩=
    D.fanOwner F.outside (F.rimIndex (finRotate 7 (start W.rev)))
      ⟨k.val,by have h:=W.pair_lengths.2;have hk:=k.isLt;omega⟩ := by
  rw [F.original_iterate _ W.pair_nonbase.2,W.second_first]
  unfold originalOwner advance
  rw [←Function.iterate_add_apply,Nat.add_comm k.val 3]

theorem cluster_original : W.cluster=Finset.univ.image W.originalOwner := by
  ext o
  constructor
  · intro ho
    change o∈D.fanOwners F.outside (F.rimIndex (start W.rev))∪
      D.fanOwners F.outside (finRotate D.centralBoundary.size (F.rimIndex (start W.rev))) at ho
    rw [F.rimIndex_next] at ho
    rcases Finset.mem_union.mp ho with ho | ho
    · obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp ho
      have hk : k.val<4 := by have h:=W.pair_lengths.1;have hh:=k.isLt;omega
      exact Finset.mem_image.mpr ⟨⟨k.val,by omega⟩,Finset.mem_univ _,W.originalOwner_left ⟨k.val,hk⟩⟩
    · obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp ho
      have hk : k.val<4 := by have h:=W.pair_lengths.2;have hh:=k.isLt;omega
      exact Finset.mem_image.mpr ⟨⟨3+k.val,by omega⟩,Finset.mem_univ _,W.originalOwner_right ⟨k.val,hk⟩⟩
  · intro ho
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp ho
    change W.originalOwner k∈D.fanOwners F.outside (F.rimIndex (start W.rev))∪
      D.fanOwners F.outside (finRotate D.centralBoundary.size (F.rimIndex (start W.rev)))
    rw [F.rimIndex_next]
    by_cases hk : k.val≤3
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨⟨k.val,by have h:=W.pair_lengths.1;omega⟩,Finset.mem_univ _,?_⟩
      exact (W.originalOwner_left ⟨k.val,by omega⟩).symm
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨⟨k.val-3,by have h:=W.pair_lengths.2;have hh:=k.isLt;omega⟩,Finset.mem_univ _,?_⟩
      have h:=W.originalOwner_right ⟨k.val-3,by have hh:=k.isLt;omega⟩
      have he : (⟨3+(k.val-3),by have hh:=k.isLt;omega⟩ : Fin 7)=k := Fin.ext (by
        change 3+(k.val-3)=k.val
        omega)
      rw [he] at h
      exact h.symm

theorem original_gap (k : ℕ) : W.originalTurn (k+1)-W.originalTurn k=
    (Energy.Analytic.RadialStrictVoronoiCover.arc D) (advance W.firstOwner k) := D.ownerArcChart_gap P.boundary W.firstOwner k

theorem mass_original_span : W.mass=W.originalTurn 7-W.originalTurn 0 := by
  rw [mass,W.cluster_original,Finset.sum_image]
  · have hg (k : Fin 7) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) (W.originalOwner k)=W.originalTurn (k.val+1)-W.originalTurn k.val :=
      (W.original_gap k.val).symm
    simp_rw [hg]
    rw [Fin.sum_univ_eq_sum_range (fun k => W.originalTurn (k+1)-W.originalTurn k) 7,
      Finset.sum_range_sub]
  · exact fun _ _ _ _ h=>W.originalOwner_injective h

theorem original_anchor (k : ℕ) : boundaryPoint (W.originalTurn k)=
    D.ownerArcChart.point (advance W.firstOwner k) := by
  rw [originalTurn,←D.ownerArcChart.anchors,D.ownerArcChart_index P.boundary]

theorem original_left_rod (k : Fin 7) :
    sqDist (boundaryPoint (W.originalTurn k.val))
      (D.ownerArcPoint (D.center (D.boundary.owner (W.originalOwner k))))≤U^2 := by
  rw [W.original_anchor,D.ownerArcChart_point]
  have h:=(D.anchor_rods (W.originalOwner k)).1
  have hr : D.rho^2≤U^2 := (sq_le_sq₀ D.radius_nonneg U_pos.le).mpr D.rho_lt.le
  change sqDist (D.ownerArcPoint _) (D.ownerArcPoint _)≤_
  rw [show sqDist (D.ownerArcPoint _) (D.ownerArcPoint _)=sqDist _ _ from
    DiskCovering.Geometry.Radial.BoundaryPhase.sqDist_rotatePoint _ _ _]
  exact h.trans hr

theorem original_right_rod (k : Fin 7) :
    sqDist (boundaryPoint (W.originalTurn (k.val+1)))
      (D.ownerArcPoint (D.center (D.boundary.owner (W.originalOwner k))))≤U^2 := by
  rw [W.original_anchor]
  have he : advance W.firstOwner (k.val+1)=finRotate D.B (W.originalOwner k) := by
    simp only [originalOwner,advance,Function.iterate_succ_apply']
  rw [he,D.ownerArcChart_point_next]
  have h:=cell_distance_le D.covering (D.boundary.switch_cells (W.originalOwner k)).1
  have hr : D.rho^2≤U^2 := (sq_le_sq₀ D.radius_nonneg U_pos.le).mpr D.rho_lt.le
  change sqDist (D.ownerArcPoint _) (D.ownerArcPoint _)≤_
  rw [show sqDist (D.ownerArcPoint _) (D.ownerArcPoint _)=sqDist _ _ from
    DiskCovering.Geometry.Radial.BoundaryPhase.sqDist_rotatePoint _ _ _]
  exact h.trans hr

theorem arc_point_length (p : Point) : length (D.ownerArcPoint p)=length p :=
  DiskCovering.Geometry.Basic.OrthogonalPhase.rotation_length _ _

end SingleCapWindow
end
end DiskCovering.N23.Lower.Residual.R2
