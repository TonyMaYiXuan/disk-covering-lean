module

public import DiskCovering.N26.Lower.Minimality.PhysicalChart

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.PhysicalInward
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality.LocalStars DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N26.Lower.Residual Residual.FanTopology
open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

def tip (i : Fin A.rim.size) := (DiskCovering.N26.Lower.Minimality.FullRim.inward_triangle A i).choose

theorem original (i : Fin A.rim.size) :
    let j := finRotate A.rim.size i
    let a := A.rim.vertex i
    let b := A.rim.vertex j
    let c := tip D A i
    let f := A.rim.insideFace i
    f.val={a,b,c} ∧ a≠b ∧ a≠c ∧ b≠c ∧ (a,b)∈directedEdges (positiveTriangle f) :=
  (DiskCovering.N26.Lower.Minimality.FullRim.inward_triangle A i).choose_spec

def edgeSites (i : Fin A.rim.size) : Finset (Fin A.rim.size) := {i,finRotate A.rim.size i}

theorem distinct_inside {i j : Fin A.rim.size} (apart : Disjoint (edgeSites D A i) (edgeSites D A j)) :
    A.rim.insideFace i≠A.rim.insideFace j := by
  intro eq
  let F := A.rim.insideFace i
  have pair (t : Fin A.rim.size) : (edgeSites D A t).image A.rim.vertex ⊆ (A.rim.insideFace t).val := by
    rw [(original D A t).1]
    simp [edgeSites]
  have sub : (edgeSites D A i ∪ edgeSites D A j).image A.rim.vertex ⊆ F.val := by
    rw [Finset.image_union]
    apply Finset.union_subset (pair i)
    simpa [F,eq] using pair j
  have count (t : Fin A.rim.size) : (edgeSites D A t).card=2 := Finset.card_pair (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := A.seven; omega) t).symm
  have four := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ A.rim.vertex.injective,Finset.card_union_of_disjoint apart,count,count,F.card] at four
  omega

/-- Each ordered query edge gets its own unconstrained third label.
The actual third sites may coincide with other sites in the chart. -/
def extend {r : Nat} (front : Faces) (offset : Nat) (ends : Fin r → Nat × Nat) : Faces :=
  front ++ List.ofFn (fun j : Fin r => (⟨(ends j).1,(ends j).2,offset+j.val⟩ : Face))

theorem owner_in_front {front : Faces} (T : B15.Physical.Residual.B15Physical.Chart D front) (j : Fin front.length)
    (has : front[j].a<15 ∨ front[j].b<15 ∨ front[j].c<15) :
    ∃ x∈(T.face j).val,x∈unitBoundaryCells D.center := by
  let t := front[j]
  let f := T.face j
  have both (a b : Nat) (h : (T.site a,T.site b)∈[(T.site t.a,T.site t.b),(T.site t.b,T.site t.c),(T.site t.c,T.site t.a)]) :
      T.site a∈f.val ∧ T.site b∈f.val := by
    have edge : orientPair T.reverse (T.site a,T.site b)∈directedEdges (positiveTriangle f) := by
      have listed : orientPair T.reverse (T.site a,T.site b)∈darts T.reverse T.site t := List.mem_map.mpr ⟨_,h,rfl⟩
      exact DiskCovering.N26.Lower.Combinatorics.FiniteLabels.mem_members.mp ((T.oriented j).mem_iff.mp listed)
    cases re : T.reverse with
    | false =>
      simp only [orientPair,re,Bool.false_eq_true,ite_false] at edge
      obtain ⟨_,_,x,y,_,_,_,_⟩ := directed_edge_owners D.normalizedCover f edge
      exact ⟨x,y⟩
    | true =>
      simp only [orientPair,re,ite_true] at edge
      obtain ⟨_,_,x,y,_,_,_,_⟩ := directed_edge_owners D.normalizedCover f edge
      exact ⟨y,x⟩
  have found {a : Nat} (low : a<15) (seen : T.site a∈f.val) :
      ∃ x∈f.val,x∈unitBoundaryCells D.center :=
    ⟨T.site a,seen,(T.owner ⟨a,low⟩).symm ▸ D.boundary.owner_boundary _⟩
  rcases has with a|b|c
  · exact found a (both t.a t.b (by simp)).1
  · exact found b (both t.a t.b (by simp)).2
  · exact found c (both t.b t.c (by simp)).2

/-- Extend an actual outside chart by original inside faces. All side
conditions other than the rim addresses concern the finite query itself. -/
def chart {front : Faces} (T : B15.Physical.Residual.B15Physical.Chart D front) {r : Nat} (offset : Nat)
    (ends : Fin r → Nat × Nat) (edge : Fin r → Fin A.rim.size)
    (high : 15≤offset)
    (front_bounds : ∀ t∈front,t.a<offset ∧ t.b<offset ∧ t.c<offset)
    (exterior : ∀ t∈front,t.a<15 ∨ t.b<15 ∨ t.c<15)
    (bounds : ∀ j,(ends j).1<offset ∧ (ends j).2<offset)
    (address : ∀ j,orientPair T.reverse (T.site (ends j).1,T.site (ends j).2)=
      (A.rim.vertex (edge j),A.rim.vertex (finRotate A.rim.size (edge j))))
    (apart : ∀ i j,i≠j → Disjoint (edgeSites D A (edge i)) (edgeSites D A (edge j))) :
    B15.Physical.Residual.B15Physical.Chart D (extend front offset ends) := by
  let q := extend front offset ends
  let src := fun (n : Nat) => if hn : n<offset then T.site n else
    if hh : n-offset<r then tip D A (edge ⟨n-offset,hh⟩) else A.root.val
  have same {n : Nat} (hn : n<offset) : src n=T.site n := by simp [src,hn]
  have fresh (j : Fin r) : src (offset+j.val)=tip D A (edge j) := by simp [src,j.isLt]
  have size : q.length=front.length+r := by simp [q,extend]
  let innerIndex (j : Fin q.length) (h : ¬j.val<front.length) : Fin r :=
    ⟨j.val-front.length,by have := j.isLt; omega⟩
  let F (j : Fin q.length) := if hj : j.val<front.length then T.face ⟨j.val,hj⟩ else
    A.rim.insideFace (edge (innerIndex j hj))
  have frontFace (j : Fin q.length) (hj : j.val<front.length) : F j=T.face ⟨j.val,hj⟩ := dite_eq_left hj
  have innerFace (j : Fin q.length) (hj : ¬j.val<front.length) :
      F j=A.rim.insideFace (edge (innerIndex j hj)) := dite_eq_right hj
  have clean (i : Fin front.length) (j : Fin r) : T.face i≠A.rim.insideFace (edge j) := by
    obtain ⟨x,mem,hx⟩ := owner_in_front D T i (exterior _ (List.getElem_mem i.isLt))
    intro eq
    rw [eq] at mem
    exact (mem_interiorSites.mp (originalBlock_subset A.root (A.rim.inside_subset _ mem))) hx
  refine ⟨T.reverse,T.arc,T.cyclic,src,(fun i => (same (i.isLt.trans_le high)).trans (T.owner i)),F,?_,?_⟩
  · intro i j eq
    by_cases hi : i.val<front.length <;> by_cases hj : j.val<front.length
    · rw [frontFace i hi,frontFace j hj] at eq
      exact Fin.ext (congrArg (fun x : Fin front.length => x.val) (T.distinct eq))
    · rw [frontFace i hi,innerFace j hj] at eq
      exact (clean _ _ eq).elim
    · rw [innerFace i hi,frontFace j hj] at eq
      exact (clean _ _ eq.symm).elim
    · rw [innerFace i hi,innerFace j hj] at eq
      by_contra neq
      have diff : innerIndex i hi≠innerIndex j hj := by
        intro sameIndex
        have sameVal : i.val-front.length=j.val-front.length := congrArg Fin.val sameIndex
        exact neq (Fin.ext (by omega))
      exact distinct_inside D A (apart _ _ diff) eq
  · intro j
    by_cases hj : j.val<front.length
    · let i : Fin front.length := ⟨j.val,hj⟩
      have elem : q[j]=front[i] := by
        change (front ++ List.ofFn (fun a : Fin r =>
          (⟨(ends a).1,(ends a).2,offset+a.val⟩ : Face)))[j.val]'(by exact j.isLt)=front[i.val]
        exact List.getElem_append_left hj
      have h := front_bounds front[i] (List.getElem_mem i.isLt)
      rw [elem]
      change (darts T.reverse src front[i]).Perm (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members (directedEdges (positiveTriangle (F j))))
      rw [frontFace j hj]
      simpa only [orientedTriangle,darts,same h.1,same h.2.1,same h.2.2] using T.oriented i
    · let i := innerIndex j hj
      let t : Face := ⟨(ends i).1,(ends i).2,offset+i.val⟩
      have elem : q[j]=t := by
        change (front ++ List.ofFn (fun a : Fin r =>
          (⟨(ends a).1,(ends a).2,offset+a.val⟩ : Face)))[j.val]'(by exact j.isLt)=t
        rw [List.getElem_append_right (Nat.le_of_not_gt hj),List.getElem_ofFn]
      rw [elem]
      have cut := original D A (edge i)
      obtain ⟨sh,ab,ac,bc,dir⟩ := cut
      have addr := address i
      have base : src t.c=tip D A (edge i) := fresh i
      have next : src t.a=T.site (ends i).1 := same (bounds i).1
      have last : src t.b=T.site (ends i).2 := same (bounds i).2
      have face : F j=A.rim.insideFace (edge i) := innerFace j hj
      rw [face]
      have member : src t.c∈(A.rim.insideFace (edge i)).val := by rw [base,sh]; simp
      cases rev : T.reverse with
      | false =>
        have pair : (src t.a,src t.b)=(A.rim.vertex (edge i),A.rim.vertex (finRotate A.rim.size (edge i))) := by
          rw [next,last]
          simpa only [orientPair,rev,Bool.false_eq_true,ite_false] using addr
        have ea : src t.a=A.rim.vertex (edge i) := congrArg Prod.fst pair
        have eb : src t.b=A.rim.vertex (finRotate A.rim.size (edge i)) := congrArg Prod.snd pair
        refine oriented_of_edge D.normalizedCover false src t _ ?_ ?_ ?_ member ?_
        · rw [ea,eb]; exact ab
        · rw [ea,base]; exact ac
        · rw [eb,base]; exact bc
        · change (src t.a,src t.b)∈directedEdges (positiveTriangle (A.rim.insideFace (edge i)))
          rw [ea,eb]; exact dir
      | true =>
        have pair : (src t.b,src t.a)=(A.rim.vertex (edge i),A.rim.vertex (finRotate A.rim.size (edge i))) := by
          rw [next,last]
          simpa only [orientPair,rev,ite_true] using addr
        have ea : src t.a=A.rim.vertex (finRotate A.rim.size (edge i)) := congrArg Prod.snd pair
        have eb : src t.b=A.rim.vertex (edge i) := congrArg Prod.fst pair
        refine oriented_of_edge D.normalizedCover true src t _ ?_ ?_ ?_ member ?_
        · rw [ea,eb]; exact ab.symm
        · rw [ea,base]; exact bc
        · rw [eb,base]; exact ac
        · change (src t.b,src t.a)∈directedEdges (positiveTriangle (A.rim.insideFace (edge i)))
          rw [ea,eb]; exact dir

end
end DiskCovering.N26.Lower.Minimality.PhysicalInward
