module

public import DiskCovering.N25.Lower.B15.NonWheel.SourceFaces

@[expose] public section

/-! A boundary owner cannot occupy both ends of an internal shell chord.
The labels here are in the same shell frame as the angular differences. -/
namespace DiskCovering.N25.B15.NonWheel
open Classification NineExterior CentralPatchBoundary UnitDiskVoronoi
open scoped Classical
noncomputable section

def Core.compatible (t : Core) (w : Word) : Bool :=
  (List.finRange 15).all fun o=>(List.finRange 9).all fun i=>(List.finRange 9).all fun j=>
    decide ((CommonSupport.seesEnd w o i=true ∧ CommonSupport.seesEnd w o j=true ∧
      t.edge (NineCore.shellVertex i) (NineCore.shellVertex j)) →
      NineCore.rimEdge (NineCore.shellVertex i) (NineCore.shellVertex j))

theorem shoulder {ρ : ℝ} {C : Prepared25 ρ} {w : Word} (T : SparseOriginal C w)
    {o : Fin 15} {i : Fin 9} (h : CommonSupport.seesEnd w o i=true) :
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
    (P : NineCore.Actual.Parameters C) (hB : C.boundary.count=15) (m : BoundaryPhase.CyclicMap 9)
    (rev : Bool) {t : Core} (fits : Matches (FanBook.actualBook C D P hB m rev) t) :
    t.compatible (FaceWindows.W C D P hB m rev)=true := by
  let T := FanBook.actualBook C D P hB m rev
  let r := CanonicalWord.orientation m rev
  let K := Relabel.labels C D P hB _ (PhysicalWord.order (Relabel.supports C D P hB m) r) m
    (Relabel.matches_word C D P hB m r)
  have link (i : Fin 9) : T.site (shell i)=NineCore.Actual.label C D P
      (NineCore.shellVertex (Relabel.rim m i)) := by
    have hh := K.binding (NineCore.shellVertex i)
    change T.site (shell i)=NineCore.Actual.label C D P
      (Relabel.centerIndex m (NineCore.shellVertex i)) at hh
    have hi : (NineCore.shellVertex i).val < 9 := i.isLt
    rw [Relabel.centerIndex,dite_eq_left hi] at hh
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
  have hh := CommonSupport.rim_of_shared C D P outside ge left right
  have hi := i.isLt; have hj := j.isLt; have hm := m.shift.isLt
  refine ⟨hi,hj,?_⟩
  obtain h|h := hh.2.2
  all_goals
    cases revm : m.reversed <;>
      simp only [NineCore.shellVertex,Relabel.rim,BoundaryPhase.CyclicMap.index,Fin.val_mk,
        revm,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> omega

end
end DiskCovering.N25.B15.NonWheel
