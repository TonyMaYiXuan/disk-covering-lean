module

public import DiskCovering.N28.Lower.Classification.OwnerReading
public import DiskCovering.Geometry.Basic.OrthogonalPhase
public import DiskCovering.Energy.Graph.BoundaryResponse
public import DiskCovering.Energy.SupportCapacity.BoundaryArcResource

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.AnnularReading
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.Basic.OrthogonalPhase
open scoped BigOperators

noncomputable section

theorem next_eq_rotate {n : ℕ} {d : Fin n → Point} (C : BoundaryCycle d) :
    C.next = ⇑(finRotate C.count) :=
  funext fun i => Fin.ext (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm

structure Reading (n m : ℕ) (rev : Bool) where
  map : Fin n ≃ Fin m
  step : ∀ i, if rev then finRotate m (map (finRotate n i))=map i
    else map (finRotate n i)=finRotate m (map i)

def Reading.edge {n m : ℕ} {rev} (E : Reading n m rev) (i : Fin n) : Fin m :=
  if rev then E.map (finRotate n i) else E.map i

theorem area_read {n m : ℕ} {rev} (E : Reading n m rev) (p : Fin m → Point) :
    (∑ i, cross (reflected rev (p (E.map i))) (reflected rev (p (E.map (finRotate n i))))) =
    ∑ j,cross (p j) (p (finRotate m j)) := by
  cases rev
  · have hs (i) : E.map (finRotate n i)=finRotate m (E.map i) := E.step i
    simpa only [reflected,Bool.false_eq_true,ite_false,hs] using
      E.map.sum_comp (fun j => cross (p j) (p (finRotate m j)))
  · let F := (finRotate n).trans E.map
    have h (i : Fin n) : cross (reflected true (p (E.map i))) (reflected true (p (E.map (finRotate n i)))) =
        cross (p (F i)) (p (finRotate m (F i))) := by
      change cross (reflect _) (reflect _)=cross _ _
      rw [reflect_cross]
      change -cross (p (E.map i)) (p (E.map (finRotate n i))) =
        cross (p (E.map (finRotate n i))) (p (finRotate m (E.map (finRotate n i))))
      rw [show finRotate m (E.map (finRotate n i))=E.map i from E.step i]
      dsimp [cross]; ring
    simp_rw [h]
    exact F.sum_comp (fun j => cross (p j) (p (finRotate m j)))

theorem switch_step {n : ℕ} {d : Fin n → Point} (C : BoundaryCycle d) (i : Fin C.count) :
    cross (C.switch i) (C.switch (C.next i))=Real.sin (2*Real.pi*(Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (C.next i)) ∧
    sqDist (C.switch i) (C.switch (C.next i))=2*(1-Real.cos (2*Real.pi*(Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (C.next i))) := by
  rw [C.switch_eq_next_start i]
  let a := C.turns (C.next i).castSucc
  let b := C.turns (C.next i).succ
  change cross (boundaryPoint a) (boundaryPoint b)=Real.sin (2*Real.pi*(b-a)) ∧
    sqDist (boundaryPoint a) (boundaryPoint b)=2*(1-Real.cos (2*Real.pi*(b-a)))
  constructor
  · simp only [boundaryPoint,cross,mul_sub,Real.sin_sub]; ring
  · exact Energy.Graph.BoundaryResponse.circle_chord a b

def move (n : ℕ) (rev : Bool) : Equiv.Perm (Fin n) :=
  if rev then (finRotate n).symm else finRotate n

private theorem commutes {n m rev} (E : Reading n m rev) (i : Fin n) :
    E.map (finRotate n i)=move m rev (E.map i) := by
  cases rev
  · exact E.step i
  · exact (finRotate m).injective ((show finRotate m (E.map (finRotate n i))=E.map i from E.step i).trans
      ((finRotate m).apply_symm_apply (E.map i)).symm)

theorem adds {N m : Nat} [NeZero N] {rev} (E : Reading N m rev) (a b : ℕ) :
    (move m rev)^[b] (E.map (Fin.ofNat N a))=E.map (Fin.ofNat N (a+b)) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply',ih,←commutes]
    apply congrArg E.map
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change ((a+b)%N+1)%N=(a+(b+1))%N
    simp only [Nat.mod_add_mod,Nat.add_assoc]

def around {N m : ℕ} [NeZero N] (hm : m=N) (p : Fin m) (rev : Bool) : Reading N m rev := by
  subst m
  cases rev
  · refine ⟨finCycle p,?_⟩
    intro i
    change finRotate N i+p=finRotate N (i+p)
    simp only [finRotate_apply]
    abel
  · let f : Fin N ≃ Fin N :=
      ⟨fun i => p-i,fun i => p-i,sub_sub_cancel p,sub_sub_cancel p⟩
    refine ⟨f,?_⟩
    intro i
    change finRotate N (p-finRotate N i)=p-i
    simp only [finRotate_apply]
    abel

theorem around_zero {N m : ℕ} [NeZero N] (hm : m=N) (p : Fin m) (rev : Bool) :
    (around hm p rev).map 0=p := by
  subst m
  cases rev <;> simp [around,finCycle]

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {k : ℕ} {rev : Bool} (S : Reading k A.rim.size rev)

def word : List Nat := List.ofFn (fun i : Fin k => A.advance (S.map i))

@[simp] theorem word_length : (word A S).length=k := by simp [word]

def left (i : Fin k) : Fin C.count :=
  A.supportOwner (if rev then S.map i else Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (S.map i))

def right (i : Fin k) : Fin C.count := A.supportOwner (S.edge i)

theorem left_next (i : Fin k) : left A S (finRotate k i)=right A S i := by
  cases rev
  · have h : S.map (finRotate k i)=finRotate _ (S.map i) := S.step i
    change A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (S.map (finRotate k i))) =
      A.supportOwner (S.map i)
    rw [h,Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply]
  · rfl

theorem oriented_step (g : Fin A.rim.size→Nat)
    (step : ∀ t,A.supportOwner t=C.next^[g t] (A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim t)))
    (i : Fin k) : right A S i=(move C.count rev)^[g (S.map i)] (left A S i) := by
  have h := step (S.map i)
  have hn := next_eq_rotate C
  rw [hn] at h
  cases rev
  · exact h
  · have he : S.map (finRotate k i)=Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (S.map i) := by
      apply (finRotate A.rim.size).injective
      rw [Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous]
      exact S.step i
    change A.supportOwner (S.map (finRotate k i))=((finRotate C.count).symm)^[g (S.map i)] (A.supportOwner (S.map i))
    rw [he,h]
    exact ((finRotate C.count).left_inv'.iterate _ _).symm

private theorem move_step (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (i : Fin k) : right A S i=(move C.count rev)^[A.advance (S.map i)] (left A S i) :=
  oriented_step A S A.advance (A.support_advance hQ ho) i

/-- Choose the initial original owner at the previous shell edge and integrate
the actual fan lengths along the oriented shell. No match of boundary labels
or prefix-support correspondence is a premise of this constructor. -/
theorem bounds_of_step (g : Fin A.rim.size→Nat) {N : Nat} [NeZero N] (hb : C.count=N) (hk : 0<k)
    (step : ∀ t,A.supportOwner t=C.next^[g t] (A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim t))) :
    ∃ O : Reading N C.count rev, (∀ j : Fin k, left A S j=
      O.map (Fin.ofNat N (((List.ofFn (fun j => g (S.map j))).take j.val).sum))) ∧
      ∀ j : Fin k, A.rim.support (S.edge j)=
        C.owner (O.map (Fin.ofNat N (((List.ofFn (fun j => g (S.map j))).take (j.val+1)).sum))) := by
  let w := List.ofFn (fun j => g (S.map j))
  let start : Fin k := ⟨0,hk⟩
  let O := around hb (left A S start) rev
  have tail (i : Fin k) (h : left A S i=O.map (Fin.ofNat N ((w.take i.val).sum))) :
      right A S i=O.map (Fin.ofNat N ((w.take (i.val+1)).sum)) := by
    have hi : i.val<w.length := by simpa only [w,List.length_ofFn] using i.isLt
    have hg : w[i.val]=g (S.map i) := by simp [w]
    rw [oriented_step A S g step,h,adds,List.take_succ_eq_append_getElem hi,List.sum_append,
      List.sum_singleton,hg]
  have head (j : ℕ) (hj : j<k) : left A S ⟨j,hj⟩=O.map (Fin.ofNat N ((w.take j).sum)) := by
    induction j with
    | zero =>
      change left A S start=O.map (Fin.ofNat N ((w.take 0).sum))
      rw [List.take_zero,List.sum_nil,Fin.ofNat_zero]
      exact (around_zero hb (left A S start) rev).symm
    | succ j ih =>
      let u : Fin k := ⟨j,by omega⟩
      have hx : finRotate k u=⟨j+1,hj⟩ := Fin.ext (by
        rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]; exact Nat.mod_eq_of_lt hj)
      exact (congrArg (left A S) hx.symm).trans ((left_next A S u).trans (tail u (ih u.isLt)))
  refine ⟨O,fun j => head j.val j.isLt,fun j => ?_⟩
  rw [←A.supportOwner_eq]
  exact congrArg C.owner (tail j (head j.val j.isLt))

theorem exists_bounds {N : Nat} [NeZero N] (hb : C.count=N) (hk : 0<k)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) :
    ∃ O : Reading N C.count rev, (∀ j : Fin k, left A S j=
      O.map (Fin.ofNat N (((word A S).take j.val).sum))) ∧
      ∀ j : Fin k, A.rim.support (S.edge j)=
        C.owner (O.map (Fin.ofNat N (((word A S).take (j.val+1)).sum))) :=
  bounds_of_step A S A.advance hb hk (A.support_advance hQ ho)

/-- The shell order and the prefix sum determine both endpoints of each
original SOO and the shared owner of the following SSO, in either direction. -/
structure Faces {N : Nat} [NeZero N] (O : Reading N C.count rev) : Prop where
  middle : ∀ (i : Fin k) (j : Fin (A.advance (S.map i))), ∃ f : VoronoiFace d,
    f.val={A.rim.vertex (S.map i),C.owner (O.map (Fin.ofNat N (((word A S).take i.val).sum+j.val))),
      C.owner (O.map (Fin.ofNat N (((word A S).take i.val).sum+(j.val+1))))}
  rim : ∀ i : Fin k, ∃ f : VoronoiFace d,f.val={A.rim.vertex (S.map i),
    A.rim.vertex (S.map (finRotate k i)),C.owner (O.map (Fin.ofNat N (((word A S).take (i.val+1)).sum)))}

  support : ∀ i : Fin k,A.rim.support (S.edge i)=
    C.owner (O.map (Fin.ofNat N (((word A S).take (i.val+1)).sum)))

theorem actual_faces {N : Nat} [NeZero N] (hb : C.count=N) (hk : 0<k)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) :
    ∃ O : Reading N C.count rev,Faces A S O := by
  obtain ⟨O,head,support⟩ := exists_bounds A S hb hk hQ ho
  let R := finRotate C.count
  have next : C.next=⇑R := next_eq_rotate C
  have node (i : Fin k) (j : Fin (A.advance (S.map i)+1)) :
      A.ownerAt hQ (S.map i) (if rev then j.rev else j)=
        O.map (Fin.ofNat N (((word A S).take i.val).sum+j.val)) := by
    rw [←adds,←head]
    cases rev
    · simp only [Bool.false_eq_true,ite_false,move,left]
      simpa only [next] using A.ownerAt_iterate hQ ho (S.map i) j
    · simp only [ite_true,move,left]
      have hs := A.support_advance hQ ho (S.map i)
      rw [next] at hs
      rw [A.ownerAt_iterate hQ ho,next,hs]
      have hsum : j.val+j.rev.val=A.advance (S.map i) := by
        change j.val+(A.advance (S.map i)+1-(j.val+1))=_
        have := j.isLt
        omega
      let o := A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (S.map i))
      have split : (⇑R)^[A.advance (S.map i)] o =
          (⇑R)^[j.val] ((⇑R)^[j.rev.val] o) :=
        (congrArg (fun t : Nat => (⇑R)^[t] o) hsum.symm).trans
          (Function.iterate_add_apply _ _ _ _)
      exact ((R.left_inv'.iterate j.val) ((⇑R)^[j.rev.val] o)).symm.trans
        (congrArg (fun p => (⇑R.symm)^[j.val] p) split.symm)
  refine ⟨O,⟨?_,?_,support⟩⟩
  · intro i j
    let t : Fin (A.advance (S.map i)) := if rev then j.rev else j
    refine ⟨A.middleFace (S.map i) t,?_⟩
    have l := node i j.castSucc
    have r := node i j.succ
    simp only [Fin.val_castSucc,Fin.val_succ] at l r
    rw [←l,←r]
    cases rev
    · simp only [Bool.false_eq_true,ite_false,A.ownerAt_eq]
      exact (A.star (S.map i)).face_vertices _
    · simp only [ite_true,Fin.rev_castSucc,Fin.rev_succ]
      rw [Finset.pair_comm, A.ownerAt_eq, A.ownerAt_eq]
      exact (A.star (S.map i)).face_vertices _
  · intro i
    refine ⟨A.rim.outsideFace (S.edge i),?_⟩
    rw [A.rim.outside_vertices,support]
    have st := S.step i
    cases rev
    · simp only [Bool.false_eq_true,ite_false] at st
      simp only [Reading.edge,Bool.false_eq_true,ite_false]
      rw [st]
    · simp only [Reading.edge,ite_true] at st ⊢
      rw [st,Finset.insert_comm]

end
end DiskCovering.N28.Lower.Classification.AnnularReading
