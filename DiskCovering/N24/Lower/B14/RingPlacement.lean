module

public import DiskCovering.N24.Lower.B14.PlacedStress

@[expose] public section

namespace DiskCovering.N24.Lower.B14.PlacedStress
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical
noncomputable section

/-- A single orientation acts on both rings. The starting outer and
inner labels are independent, so a cyclic cut may be taken anywhere. -/
structure Placement {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) where
  rev : Bool
  O : Fin 14 ≃ Fin D.B
  S : Fin C.rim.size ≃ Fin C.rim.size
  owner_next : ∀ i,if rev then D.boundary.next (O (finRotate 14 i))=O i
    else D.boundary.next (O i)=O (finRotate 14 i)
  shell_next : ∀ i,if rev then finRotate C.rim.size (S (finRotate C.rim.size i))=S i
    else finRotate C.rim.size (S i)=S (finRotate C.rim.size i)

theorem add_next {n : ℕ} [NeZero n] (b i : Fin n) :
    finRotate n (b+i)=b+finRotate n i := by
  apply Fin.ext
  simp only [finRotate_val,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

theorem minus_next {n : ℕ} [NeZero n] (b i : Fin n) :
    finRotate n (b-finRotate n i)=b-i := by
  have one (k : Fin n) : finRotate n k=k+1 := by
    apply Fin.ext
    rw [finRotate_val,Fin.val_add]
    change (k.val+1)%n=(k.val+(1%n))%n
    rw [Nat.add_mod_mod]
  rw [one,one]; abel

def cyclic {n : ℕ} [NeZero n] (b : Fin n) (rev : Bool) : Fin n ≃ Fin n :=
  if rev then
    { toFun := fun i => b - i
      invFun := fun i => b - i
      left_inv := fun i => sub_sub_cancel b i
      right_inv := fun i => sub_sub_cancel b i }
  else Equiv.addLeft b

def placement {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
    (hb : D.B=14) (o : Fin 14) (s : Fin C.rim.size) (rev : Bool) : Placement D C := by
  letI := s.neZero
  have cast_next (i : Fin 14) : D.boundary.next (i.cast hb.symm)=(finRotate 14 i).cast hb.symm := by
    apply Fin.ext; change (i.val+1)%D.B=(finRotate 14 i).val; rw [finRotate_val,hb]
  refine ⟨rev,(cyclic o rev).trans (finCongr hb.symm),cyclic s rev,?_,?_⟩
  · intro i; cases rev
    · simp only [Bool.false_eq_true, ite_false]
      change D.boundary.next ((o+i).cast hb.symm)=(o+finRotate 14 i).cast hb.symm
      rw [cast_next,add_next]
    · simp only [ite_true]
      change D.boundary.next ((o-finRotate 14 i).cast hb.symm)=(o-i).cast hb.symm
      rw [cast_next,minus_next]
  · intro i; cases rev
    · simp only [Bool.false_eq_true, ite_false]
      change finRotate C.rim.size (s+i)=s+finRotate C.rim.size i
      exact add_next s i
    · simp only [ite_true]
      change finRotate C.rim.size (s-finRotate C.rim.size i)=s-i
      exact minus_next s i

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D} (P : Placement D C)

def Placement.anchor (i : Fin 14) : Fin D.B := if P.rev then P.O (finRotate 14 i) else P.O i
def ownerId (i : Fin 14) : Fin 24 := ⟨i.val,by have := i.isLt; omega⟩
def anchorPin (i : Fin 14) : Fin 80 := ⟨24+i.val,by have := i.isLt; omega⟩
def shellPin (i : Fin C.rim.size) : Fin 80 := ⟨14+i.val,by have := C.upper; have := i.isLt; omega⟩

/-- The witness for the original forward or reversed pair is the very
same original switch for both assigned centers. -/
theorem Placement.anchor_ends (i : Fin 14) :
    (P.O i=P.anchor i ∧ P.O (finRotate 14 i)=D.boundary.next (P.anchor i)) ∨
    (P.O (finRotate 14 i)=P.anchor i ∧ P.O i=D.boundary.next (P.anchor i)) := by
  have d := P.owner_next i
  cases H : P.rev
  · left; simp only [Placement.anchor,H,Bool.false_eq_true,ite_false] at d ⊢; exact ⟨True.intro,d.symm⟩
  · right; simp only [Placement.anchor,H,ite_true] at d ⊢; exact ⟨True.intro,d.symm⟩

theorem Placement.anchor_cycle (z : Fin 80→Point) (pin : ∀ i,z (anchorPin i)=D.boundary.switch (P.anchor i)) :
    Cycle P.rev z (List.ofFn (fun i : Fin 14=>(anchorPin i,anchorPin (finRotate 14 i))))
      (fun i=>boundaryPoint (D.boundary.turns i.castSucc)) D.boundary.switch := by
  let e := (finRotate 14).trans P.O
  -- Cast the ring type once so list order stays the order of the wire payload.
  have hb : D.B=14 := by
    have h := Fintype.card_congr P.O
    simpa only [Fintype.card_fin] using h.symm
  let cast := finCongr hb
  let E := cast.trans e
  let fn (i : Fin D.B) := (anchorPin (cast i),anchorPin (finRotate 14 (cast i)))
  have ls : (List.ofFn (fun i : Fin 14=>(anchorPin i,anchorPin (finRotate 14 i))))=List.ofFn fn := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, hb]
    · intro i h₁ h₂
      simp only [List.getElem_ofFn]
      rfl
  refine ⟨E,fn,ls,?_⟩
  intro i
  let k := cast i
  change Matches P.rev (z (anchorPin k)) (z (anchorPin (finRotate 14 k)))
    (boundaryPoint (D.boundary.turns (P.O (finRotate 14 k)).castSucc)) (D.boundary.switch (P.O (finRotate 14 k)))
  rw [pin,pin]
  have a := P.owner_next k
  have b := P.owner_next (finRotate 14 k)
  cases H : P.rev
  · simp only [Matches,Placement.anchor,H,Bool.false_eq_true,ite_false] at a b ⊢
    exact ⟨(D.boundary.switch_eq_next_start (P.O k)).trans (by rw [a]),True.intro⟩
  · simp only [Matches,Placement.anchor,H,ite_true] at a b ⊢
    exact ⟨True.intro,(D.boundary.switch_eq_next_start _).trans (by rw [b])⟩

theorem Placement.rim_cycle (z : Fin 80→Point)
    (pin : ∀ i,z (shellPin (C:=C) i)=D.center (C.rim.vertex (P.S i))) :
    Cycle P.rev z (List.ofFn (fun i : Fin C.rim.size =>
      (shellPin (C:=C) i,shellPin (C:=C) (finRotate C.rim.size i))))
      (fun i=>D.center (C.rim.vertex i)) (fun i=>D.center (C.rim.vertex (finRotate C.rim.size i))) := by
  cases H : P.rev
  · refine ⟨P.S,_,rfl,?_⟩
    intro i
    have t := P.shell_next i
    simp only [H,Bool.false_eq_true,ite_false] at t
    simp only [Matches,Bool.false_eq_true,ite_false,pin,t,and_self]
  · refine ⟨(finRotate C.rim.size).trans P.S,_,rfl,?_⟩
    intro i
    have t := P.shell_next i
    simp only [H,ite_true] at t
    simp only [Matches,ite_true,Equiv.trans_apply,pin,t,and_self]

end
end DiskCovering.N24.Lower.B14.PlacedStress
