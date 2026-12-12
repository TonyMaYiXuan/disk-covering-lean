module

public import DiskCovering.N25.Lower.B15.NonWheel.SourceFaces

@[expose] public section

/-! A boundary owner cannot occupy both ends of an internal shell chord.
The labels here are in the same shell frame as the angular differences. -/
namespace DiskCovering.N25.Lower.B15.NonWheel
open DiskCovering.N25.Lower.Classification K9.Exterior.NineExterior DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section

def Core.compatible (t : Core) (w : Word) : Bool :=
  (List.finRange 15).all fun o=>(List.finRange 9).all fun i=>(List.finRange 9).all fun j=>
    decide ((K9.Exterior.NineExterior.CommonSupport.seesEnd w o i=true ∧ K9.Exterior.NineExterior.CommonSupport.seesEnd w o j=true ∧
      t.edge (K9.Core.NineCore.shellVertex i) (K9.Core.NineCore.shellVertex j)) →
      K9.Core.NineCore.rimEdge (K9.Core.NineCore.shellVertex i) (K9.Core.NineCore.shellVertex j))

theorem shoulder {ρ : ℝ} {C : Prepared25 ρ} {w : Word} (T : SparseOriginal C w)
    {o : Fin 15} {i : Fin 9} (h : K9.Exterior.NineExterior.CommonSupport.seesEnd w o i=true) :
    VoronoiAdjacent C.center (T.site (out o)) (T.site (shell i)) := by
  have different : T.site (out o) ≠ T.site (shell i) := by
    intro e
    have eqn := congrArg Fin.val (T.site.injective e)
    have := o.isLt
    change o.val=15+i.val at eqn
    omega
  have next : nextShell (prevShell i)=i := by
    apply Fin.ext
    have := i.isLt
    change ((i.val+8)%9+1)%9=i.val
    omega
  have inFace (j : Fin 9) (e : fanEnd w j=o) (mem : i=j ∨ i=nextShell j) :
      VoronoiAdjacent C.center (T.site (out o)) (T.site (shell i)) := by
    let f := T.boundary.outsideFace (T.edge j)
    refine ⟨different,f.witness,f.witness_mem C.general_position.no_three _ ?_,
      f.witness_mem C.general_position.no_three _ ?_⟩
    · rw [T.original,e]; simp
    · rw [T.original]; rcases mem with h|h <;> simp [h]
  obtain a|b := Bool.or_eq_true_iff.mp h
  · exact inFace i (beq_iff_eq.mp a) (Or.inl rfl)
  · exact inFace (prevShell i) (beq_iff_eq.mp b) (Or.inr next.symm)

theorem compatible {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : K9.Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9)
    (rev : Bool) {t : Core} (fits : Matches (K9.Exterior.NineExterior.FanBook.actualBook C D P hB m rev) t) :
    t.compatible (FaceWindows.W C D P hB m rev)=true := by
  let T := K9.Exterior.NineExterior.FanBook.actualBook C D P hB m rev
  let r := K9.Exterior.NineExterior.CanonicalWord.orientation m rev
  let K := K9.Exterior.NineExterior.Relabel.labels C D P hB _ (K9.Exterior.NineExterior.PhysicalWord.order (K9.Exterior.NineExterior.Relabel.supports C D P hB m) r) m
    (K9.Exterior.NineExterior.Relabel.matches_word C D P hB m r)
  have link (i : Fin 9) : T.site (shell i)=K9.Core.NineCore.Actual.label C D P
      (K9.Core.NineCore.shellVertex (K9.Exterior.NineExterior.Relabel.rim m i)) := by
    have hh := K.binding (K9.Core.NineCore.shellVertex i)
    change T.site (shell i)=K9.Core.NineCore.Actual.label C D P
      (K9.Exterior.NineExterior.Relabel.centerIndex m (K9.Core.NineCore.shellVertex i)) at hh
    have hi : (K9.Core.NineCore.shellVertex i).val < 9 := i.isLt
    rw [K9.Exterior.NineExterior.Relabel.centerIndex,dite_eq_left hi] at hh
    exact hh
  apply List.all_eq_true.mpr; intro o _
  apply List.all_eq_true.mpr; intro i _
  apply List.all_eq_true.mpr; intro j _
  apply decide_eq_true
  rintro ⟨one,two,adj⟩
  have ge := (fits _ _).mp adj
  change VoronoiAdjacent C.center (T.site (shell i)) (T.site (shell j)) at ge
  have left := shoulder T one
  have right := shoulder T two
  rw [link i,link j] at ge
  rw [link i] at left
  rw [link j] at right
  have outside := (C.boundary.owner_range (T.site (out o))).mpr ⟨T.ownerIndex o,T.owner o⟩
  have hh := K9.Exterior.NineExterior.CommonSupport.rim_of_shared C D P outside ge left right
  have hi := i.isLt; have hj := j.isLt; have hm := m.shift.isLt
  refine ⟨hi,hj,?_⟩
  obtain h|h := hh.2.2
  all_goals
    cases revm : m.reversed <;>
      simp only [K9.Core.NineCore.shellVertex,K9.Exterior.NineExterior.Relabel.rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,Fin.val_mk,
        revm,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> omega

end
end DiskCovering.N25.Lower.B15.NonWheel
