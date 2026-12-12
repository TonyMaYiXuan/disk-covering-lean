module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.Classification.SingleEarReading
public import DiskCovering.N28.Lower.Classification.AnnularReading

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.Classification.AnnularReading
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : DiskCovering.N28.Lower.Classification.OuterEar.Reading A hQ E)
variable {k N : Nat} {rev : Bool} (S : DiskCovering.N28.Lower.Classification.AnnularReading.Reading k A.rim.size rev)

def raw : List Nat := List.ofFn (fun i : Fin k=>T.advances (S.map i))
def run (i : Fin k) := ((raw T S).take i.val).sum

def localOffset (i : Fin k) (l : Fin (A.advance (S.map i)+1)) : Nat :=
  if rev then T.advances (S.map i)-T.ownerPrefix (S.map i) l.rev.val else T.ownerPrefix (S.map i) l.val

theorem prefix_le (i : Fin A.rim.size) (j : Fin (A.advance i+1)) : T.ownerPrefix i j.val≤T.advances i := by
  have hj:=j.isLt
  unfold DiskCovering.N28.Lower.Classification.OuterEar.Reading.ownerPrefix DiskCovering.N28.Lower.Classification.OuterEar.Reading.advances
  split_ifs <;> omega

private theorem chooseOuter [NeZero N] (hb : C.count=N) (hk : 0<k) :
    ∃ O : DiskCovering.N28.Lower.Classification.AnnularReading.Reading N C.count rev,
      (∀ j : Fin k,left A S j=O.map (Fin.ofNat N (run T S j))) ∧
      ∀ j : Fin k,A.rim.support (S.edge j)=C.owner (O.map (Fin.ofNat N (run T S j+T.advances (S.map j)))) := by
  obtain ⟨O,head,support⟩ := bounds_of_step A S T.advances hb hk T.support_advance
  refine ⟨O,head,?_⟩
  intro j
  have hj : j.val<(raw T S).length := by simp [raw]
  have h := support j
  change A.rim.support (S.edge j)=C.owner (O.map (Fin.ofNat N (((raw T S).take (j.val+1)).sum))) at h
  rw [List.take_succ_eq_append_getElem hj,List.sum_append,List.sum_singleton] at h
  simpa only [run,raw,List.getElem_ofFn] using h

/-- Coordinates for every retained SOO and SSO, the cut OOO, and its original
17 or 18 boundary switches share the same original owner and shell numbering. -/
structure Faces [NeZero N] (O : DiskCovering.N28.Lower.Classification.AnnularReading.Reading N C.count rev) : Prop where
  node : ∀ (i : Fin k) (j : Fin (A.advance (S.map i)+1)),
    A.ownerAt hQ (S.map i) (if rev then j.rev else j)=
      O.map (Fin.ofNat N (run T S i+localOffset T S i j))
  middle : ∀ (i : Fin k) (j : Fin (A.advance (S.map i))), ∃ f : VoronoiFace d,
    f.val={A.rim.vertex (S.map i),C.owner (O.map (Fin.ofNat N (run T S i+localOffset T S i j.castSucc))),
      C.owner (O.map (Fin.ofNat N (run T S i+localOffset T S i j.succ)))}
  rim : ∀ i : Fin k, ∃ f : VoronoiFace d,f.val={A.rim.vertex (S.map i),A.rim.vertex (S.map (finRotate k i)),
      C.owner (O.map (Fin.ofNat N (run T S i+T.advances (S.map i))))}
  support : ∀ j : Fin k,A.rim.support (S.edge j)=C.owner (O.map (Fin.ofNat N (run T S j+T.advances (S.map j))))

set_option maxHeartbeats 800000 in
/-- The actual marked fan restores one unit of original advancement, so the
coordinate of its omitted owner is determined by the true SOO slot itself. -/
theorem actual_faces [NeZero N] (hb : C.count=N) (hk : 0<k) :
    ∃ O : DiskCovering.N28.Lower.Classification.AnnularReading.Reading N C.count rev,Faces T S O := by
  obtain ⟨O,head,support⟩:=chooseOuter T S hb hk
  let R:=finRotate C.count
  have next:C.next=⇑R := funext (boundary_next_eq_finRotate C)
  have node (i : Fin k) (j : Fin (A.advance (S.map i)+1)) :
      A.ownerAt hQ (S.map i) (if rev then j.rev else j)=O.map (Fin.ofNat N (run T S i+localOffset T S i j)) := by
    rw [←adds,←head]
    cases rev
    · simp only [Bool.false_eq_true,ite_false,localOffset,move,left]
      simpa only [next] using T.owner_at (S.map i) j
    · simp only [ite_true,localOffset,move,left]
      have hs:=T.support_advance (S.map i)
      rw [next] at hs
      rw [T.owner_at,next,hs]
      let p:=T.ownerPrefix (S.map i) j.rev.val
      let a:=T.advances (S.map i)-p
      have total : a+p=T.advances (S.map i) := Nat.sub_add_cancel (prefix_le T (S.map i) j.rev)
      change R^[p] _ = R.symm^[a] (R^[T.advances (S.map i)] _)
      rw [←total,Function.iterate_add_apply]
      exact (R.left_inv'.iterate _ _).symm
  refine ⟨O,⟨node,?_,?_,support⟩⟩
  · intro i j
    let t : Fin (A.advance (S.map i)):=if rev then j.rev else j
    refine ⟨A.middleFace (S.map i) t,?_⟩
    rw [←node i j.castSucc,←node i j.succ]
    cases rev
    · simp only [Bool.false_eq_true,ite_false,A.ownerAt_eq]
      exact (A.star (S.map i)).face_vertices _
    · simp only [ite_true,Fin.rev_castSucc,Fin.rev_succ,A.ownerAt_eq]
      rw [Finset.pair_comm ((A.star (S.map i)).vertex (A.slot (S.map i) j.rev.succ))]
      exact (A.star (S.map i)).face_vertices
        ⟨j.rev.val+1,by have h:=j.rev.isLt; change j.rev.val < (A.star (S.map i)).length - 3 at h; omega⟩
  · intro i
    refine ⟨A.rim.outsideFace (S.edge i),?_⟩
    rw [A.rim.outside_vertices,support]
    have st:=S.step i
    cases rev
    · simp only [AnnularReading.Reading.edge,Bool.false_eq_true,ite_false]
      rw [st]
    · simp only [AnnularReading.Reading.edge,ite_true] at st ⊢
      rw [st,Finset.insert_comm]
def cutOffset (reverse : Bool) := if reverse then T.cut.2.rev.val else T.cut.2.val

theorem offset_eq (i : Fin k) (j : Fin (A.advance (S.map i)+1)) :
    localOffset T S i j=j.val+if S.map i=T.cut.1 ∧ cutOffset T rev<j.val then 1 else 0 := by
  have hj:=j.isLt
  have hc:=T.cut.2.isLt
  by_cases e:S.map i=T.cut.1
  · have a:=congrArg A.advance e
    cases rev <;> simp only [localOffset,cutOffset,DiskCovering.N28.Lower.Classification.OuterEar.Reading.advances,DiskCovering.N28.Lower.Classification.OuterEar.Reading.ownerPrefix,e,
      Bool.false_eq_true,ite_false,ite_true,true_and,Fin.val_rev] at *; split_ifs <;> omega
  · cases rev <;> simp only [localOffset,cutOffset,DiskCovering.N28.Lower.Classification.OuterEar.Reading.advances,DiskCovering.N28.Lower.Classification.OuterEar.Reading.ownerPrefix,e,
      Bool.false_eq_true,ite_false,ite_true,false_and,Nat.add_zero,Fin.val_rev]; omega

/-- In either orientation the omitted original circle label is the middle
of the two physical steps in the uniquely marked SOO port. -/
theorem ear_positions [NeZero N] {O : DiskCovering.N28.Lower.Classification.AnnularReading.Reading N C.count rev} (H : Faces T S O) :
    ∃ i : Fin k, S.map i=T.cut.1 ∧
      let start:=run T S i+cutOffset T rev
      O.map (Fin.ofNat N (start+1))=C.next T.start ∧ E.val.val={C.owner (O.map (Fin.ofNat N start)),C.owner (O.map (Fin.ofNat N (start+1))),
        C.owner (O.map (Fin.ofNat N (start+2)))} := by
  have : NeZero C.count := ⟨by have := T.start.isLt; omega⟩
  let i:=S.map.symm T.cut.1
  have eq : S.map i=T.cut.1:=S.map.apply_symm_apply _
  let c:Fin (A.advance (S.map i)):=Fin.cast (congrArg A.advance eq).symm T.cut.2
  let j:Fin (A.advance (S.map i)):=if rev then c.rev else c
  let s:Steps A:=⟨S.map i,c⟩
  have pair : s=T.cut := (DiskCovering.N28.Lower.Classification.OuterEar.Reading.step_eq (A:=A) _ _).2 ⟨eq,rfl⟩
  have ends (u : Steps A) (h : u=T.cut) : A.ownerAt hQ u.1 u.2.castSucc=T.start ∧
      A.ownerAt hQ u.1 u.2.succ=C.next (C.next T.start) := by subst u; exact ⟨T.first,T.last⟩
  obtain ⟨first,last⟩:=ends s pair
  have off : j.val=cutOffset T rev := by
    cases rev <;> simp [j,c,cutOffset,Fin.val_rev,eq]
  have pre : localOffset T S i j.castSucc=cutOffset T rev := by rw [offset_eq,Fin.val_castSucc,off]; simp
  let b:=run T S i+cutOffset T rev
  have beginAt : O.map (Fin.ofNat N b)=if rev then C.next (C.next T.start) else T.start := by
    have h:=H.node i j.castSucc
    rw [pre] at h
    cases rev
    · exact h.symm.trans first
    · simp only [j,ite_true,Fin.rev_castSucc,Fin.rev_rev] at h
      exact h.symm.trans last
  have travel (a : Nat) : O.map (Fin.ofNat N (b+a))=(move C.count rev)^[a] (O.map (Fin.ofNat N b)) :=
    (adds O b a).symm
  refine ⟨i,eq,?_,?_⟩
  · change O.map (Fin.ofNat N (b+1))=C.next T.start
    rw [travel 1,beginAt]
    cases rev <;> simp [move,(boundary_next_eq_finRotate C), sub_eq_add_neg, add_assoc]
  change E.val.val={C.owner (O.map (Fin.ofNat N b)),C.owner (O.map (Fin.ofNat N (b+1))),
    C.owner (O.map (Fin.ofNat N (b+2)))}
  rw [travel 1,travel 2,beginAt,T.ear]
  cases rev
  · simp [move,(boundary_next_eq_finRotate C),Function.iterate_succ_apply']
  · ext x
    simp [move, (boundary_next_eq_finRotate C), Function.iterate_succ_apply', sub_eq_add_neg,
      add_assoc, or_comm, or_assoc]

theorem ear_vertices [NeZero N] {O : DiskCovering.N28.Lower.Classification.AnnularReading.Reading N C.count rev} (H : Faces T S O) :
    ∃ i : Fin k, S.map i=T.cut.1 ∧
      let start:=run T S i+cutOffset T rev
      E.val.val={C.owner (O.map (Fin.ofNat N start)),C.owner (O.map (Fin.ofNat N (start+1))),
        C.owner (O.map (Fin.ofNat N (start+2)))} :=by
  obtain ⟨i,eq,_,h⟩:=ear_positions T S H
  exact ⟨i,eq,h⟩

end
end DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus
