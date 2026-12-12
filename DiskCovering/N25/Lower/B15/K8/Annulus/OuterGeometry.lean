module

public import DiskCovering.N25.Lower.B15.K8.Annulus.RouteModel
public import DiskCovering.N25.Lower.B15.TwoEars.Actual

@[expose] public section

/-! Choose the shell isometry once on the true supporter increments. The
owner frame then follows by summing those increments around the fifteen
responsibility arcs. An admitted mark is an interior slot missed by a
particular original shell site. -/
namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary hiding rim
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Enumeration K9.Exterior.SupportOrder.NineExterior
open DoubleFan.Balanced (Shell Anchor)
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (hd : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.center).card=2)

local instance : NeZero C.centralBoundary.size :=
  ⟨by have := C.centralBoundary.size_ge_three; omega⟩

abbrev size := Classification.GeneralCentralCoreActual.boundary_size C C.centralBoundary (DoubleFan.Central.parameters C hB hd)
abbrev prof := DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.Profile C C.centralBoundary hB
abbrev idx (j : Shell) := Fin.cast (size C hB hd).symm j
variable (P : prof C hB)

def rawWord (i : Shell) : Nat := P.lift.increment (idx C hB hd i)
def supp (i : Shell) : Anchor := Fin.cast hB (C.centralSupporter C.centralBoundary (idx C hB hd i))

theorem nextIndex (j : Shell) : idx C hB hd (j+1)=finRotate C.centralBoundary.size (idx C hB hd j) := by
  apply Fin.ext
  simp only [idx,Fin.val_add,Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,size C hB hd]
  rfl

def plusOf (back : Bool) (a d : Anchor) : Anchor := if back then a-d else a+d

def ownerAt (M : CyclicMap 15) (a : Anchor) : Fin C.boundary.count :=
  Fin.cast hB.symm (⟨M.index a.val,M.index_lt _⟩ : Anchor)

theorem val_index (m : CyclicMap 15) (a : Anchor) :
    (⟨m.index a.val,m.index_lt _⟩ : Anchor)=plusOf m.reversed m.shift a := by
  have := a.isLt; have := m.shift.isLt
  apply Fin.ext
  cases h : m.reversed <;> simp [DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,plusOf,h,Fin.val_add,Fin.val_sub]; omega

theorem increment (j : Shell) :
    supp C hB hd (j+1)=plusOf P.lift.reverse (supp C hB hd j)
      (Fin.ofNat 15 (rawWord C hB hd P j)) := by
  let t := idx C hB hd j
  have pos := DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.length_eq C C.centralBoundary P.lift t
  have near := P.bounded t
  have a := lt_of_lt_of_le (C.centralSupporter C.centralBoundary t).isLt hB.le
  have b := lt_of_lt_of_le
    (C.centralSupporter C.centralBoundary (finRotate C.centralBoundary.size t)).isLt hB.le
  apply Fin.ext
  cases hr : P.lift.reverse <;>
    simp only [DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.start,DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.finish,hr,ite_true,Bool.false_eq_true,ite_false,
      K9.Exterior.SupportOrder.NineExterior.Arc.position,hB] at pos <;>
    simp only [supp,plusOf,rawWord,nextIndex,hr,Bool.false_eq_true,ite_false,ite_true,Fin.val_cast,
      Fin.val_add,Fin.val_sub,Fin.val_ofNat,t] at * <;> omega

variable (m : CyclicMap 8)

def direction : Bool := if m.reversed then !P.lift.reverse else P.lift.reverse
def w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word := action m (rawWord C hB hd P)
def rimSite (i : Shell) := C.centralBoundary.vertex (idx C hB hd (rim m i+1))
def first (i : Shell) := supp C hB hd (if m.reversed then rim m i+1 else rim m i)
def frame : CyclicMap 15 := ⟨first C hB hd m 0,direction C hB P m⟩

theorem rim_next (i : Shell) : rim m (i+1)=if m.reversed then rim m i-1 else rim m i+1 := by
  have := i.isLt; have := m.shift.isLt
  apply Fin.ext
  cases hr : m.reversed <;> simp [rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr,Fin.val_add,Fin.val_sub] <;> omega

theorem next_first (i : Shell) :
    first C hB hd m (i+1)=plusOf (direction C hB P m) (first C hB hd m i)
      (Fin.ofNat 15 (w C hB hd P m i)) := by
  have t := increment C hB hd P (rim m i)
  cases hm : m.reversed <;> cases hr : P.lift.reverse <;>
    simp [first,rim_next,hm,hr,direction,w,action,plusOf] at t ⊢ <;> rw [t]
  all_goals abel

theorem owned_prefix (i : Shell) :
    Fin.cast hB (ownerAt C hB (frame C hB hd P m) (left (w C hB hd P m) i))=first C hB hd m i := by
  let W := w C hB hd P m
  let d := direction C hB P m
  let f := first C hB hd m
  have recurrence (n : Nat) : plusOf d (f 0) (Fin.ofNat 15 («prefix» W n))=f (Fin.ofNat 8 n) := by
    induction n with
    | zero => cases d <;> simp [«prefix»,plusOf]
    | succ n ih =>
      have step := next_first C hB hd P m (Fin.ofNat 8 n)
      change f (Fin.ofNat 8 n+1)=plusOf d (f (Fin.ofNat 8 n))
        (Fin.ofNat 15 (W (Fin.ofNat 8 n))) at step
      have advance : Fin.ofNat 8 (n+1)=Fin.ofNat 8 n+1 := (Fin.ofNat_add n (1 : Shell)).symm
      have prefixAdd : Fin.ofNat 15 («prefix» W (n+1))=
          Fin.ofNat 15 («prefix» W n)+Fin.ofNat 15 (W (Fin.ofNat 8 n)) := by
        apply Fin.ext
        simp [«prefix»,Fin.val_add,Nat.add_mod_mod,Nat.mod_add_mod]
      rw [prefixAdd,advance,step,←ih]
      cases d <;> simp only [plusOf,Bool.false_eq_true,ite_true,ite_false] <;> abel
  change (⟨(frame C hB hd P m).index _,_⟩ : Anchor)=_
  rw [val_index]
  have back : Fin.ofNat 8 i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [frame,left,W,f,d,back] using recurrence i.val

def jAt (i : Shell) := idx C hB hd (rim m i)

theorem slot (i : Shell) {t : Nat} (ht : t≤w C hB hd P m i) :
    ownerAt C hB (frame C hB hd P m) (K9.Exterior.SupportOrder.NineExterior.Arc.point (left (w C hB hd P m) i) t)=
    K9.Exterior.SupportOrder.NineExterior.Arc.point (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.start C C.centralBoundary P.lift (jAt C hB hd m i))
      (if direction C hB P m then w C hB hd P m i-t else t) := by
  let j := jAt C hB hd m i
  let M := frame C hB hd P m
  let W := w C hB hd P m
  let a := left W i
  have anchored := congrArg Fin.val (owned_prefix C hB hd P m i)
  have along := congrArg Fin.val (increment C hB hd P (rim m i))
  have hi := P.bounded j
  have st := lt_of_lt_of_le (C.centralSupporter C.centralBoundary j).isLt hB.le
  have en := lt_of_lt_of_le
    (C.centralSupporter C.centralBoundary (finRotate C.centralBoundary.size j)).isLt hB.le
  have ha := a.isLt
  have sh := M.shift.isLt
  apply Fin.ext
  cases hr : P.lift.reverse <;> cases hm : m.reversed <;>
    simp only [ownerAt,frame,first,direction,DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.start,plusOf,hr,hm,Bool.false_eq_true,
      ite_false,ite_true,Bool.not_false,Bool.not_true,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,K9.Exterior.SupportOrder.NineExterior.Arc.point,Fin.val_mk,
      Fin.val_cast,supp,nextIndex,Fin.val_add,Fin.val_sub,Fin.val_ofNat,
      w,action,rawWord,jAt,hB] at anchored along ht ⊢ <;>
    dsimp only [j,jAt,M,W,a,w,action,rawWord] at * <;> omega

def Fan (i : Shell) (a : Anchor) := VoronoiAdjacent C.center
  (C.boundary.owner (ownerAt C hB (frame C hB hd P m) a)) (rimSite C hB hd m i)

theorem paid (i : Shell) {a : Anchor} (ht : K9.Exterior.SupportOrder.NineExterior.Arc.position (left (w C hB hd P m) i) a≤w C hB hd P m i) :
    Fan C hB hd P m i a ∨ DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.Ear C (ownerAt C hB (frame C hB hd P m) a) := by
  let W := w C hB hd P m
  let t := K9.Exterior.SupportOrder.NineExterior.Arc.position (left W i) a
  have map := slot C hB hd P m i ht
  rw [K9.Exterior.SupportOrder.NineExterior.Arc.point_position] at map
  let q := if direction C hB P m then W i-t else t
  have small : q≤W i := by dsimp only [q]; split_ifs <;> omega
  have covered := P.original (jAt C hB hd m i) q small
  change _ ∨ _ ∧ _ ∧ _ at covered
  rw [←map] at covered
  rcases covered with forward | hole
  · left
    simpa [Fan,rimSite,jAt,nextIndex,Classification.Annulus.OnFan] using forward
  · exact Or.inr hole.1

theorem ends (i : Shell) : Fan C hB hd P m i (left (w C hB hd P m) i) ∧
    Fan C hB hd P m i (right (w C hB hd P m) i) := by
  let W := w C hB hd P m
  let j := jAt C hB hd m i
  let M := frame C hB hd P m
  let start := DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.start C C.centralBoundary P.lift j
  let finish := DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.finish C C.centralBoundary P.lift j
  have e := Classification.Annulus.endpoints_on C C.centralBoundary (finRotate C.centralBoundary.size j)
    (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.endpoints C C.centralBoundary P.lift j)
  have endpoint : K9.Exterior.SupportOrder.NineExterior.Arc.point start (W i)=finish := by
    change K9.Exterior.SupportOrder.NineExterior.Arc.point _ (P.lift.increment j)=_; rw [DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.length_eq,K9.Exterior.SupportOrder.NineExterior.Arc.point_position]
  have canon : right W i=K9.Exterior.SupportOrder.NineExterior.Arc.point (left W i) (W i) := by
    apply Fin.ext
    simp [right,K9.Exterior.SupportOrder.NineExterior.Arc.point,Fin.val_add,Nat.add_mod_mod]
  have zero : ownerAt C hB M (K9.Exterior.SupportOrder.NineExterior.Arc.point (left W i) 0) =
      K9.Exterior.SupportOrder.NineExterior.Arc.point start (if direction C hB P m then W i-0 else 0) :=
    slot C hB hd P m i (t:=0) (Nat.zero_le _)
  have last : ownerAt C hB M (K9.Exterior.SupportOrder.NineExterior.Arc.point (left W i) (W i)) =
      K9.Exterior.SupportOrder.NineExterior.Arc.point start (if direction C hB P m then W i-W i else W i) :=
    slot C hB hd P m i (t:=W i) (Nat.le_refl _)
  change Classification.Annulus.OnFan C C.centralBoundary (idx C hB hd (rim m i+1))
      (ownerAt C hB M (left W i)) ∧
    Classification.Annulus.OnFan C C.centralBoundary (idx C hB hd (rim m i+1)) (ownerAt C hB M (right W i))
  rw [nextIndex, canon, last, ← K9.Exterior.SupportOrder.NineExterior.Arc.point_zero (left W i), zero]
  cases rev : direction C hB P m
  · simp only [Bool.false_eq_true,ite_false,K9.Exterior.SupportOrder.NineExterior.Arc.point_zero,endpoint]
    simpa only [j,jAt,start,finish] using e
  · simp only [ite_true,Nat.sub_zero,Nat.sub_self,K9.Exterior.SupportOrder.NineExterior.Arc.point_zero,endpoint]
    simpa only [j,jAt,start,finish] using e.symm

theorem owner_injective (M : CyclicMap 15) : Function.Injective (ownerAt C hB M) := by
  intro a b eqn
  have e := congrArg Fin.val eqn
  have := M.shift.isLt; have := a.isLt; have := b.isLt
  apply Fin.ext
  cases hr : M.reversed <;> simp only [ownerAt,Fin.val_cast,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,
    hr,Bool.false_eq_true,ite_true,ite_false] at e <;> omega

structure Marks where
  tip : Option Anchor
  eligible : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing.eligible (w C hB hd P m) tip=true
  trueEar : ∀a,tip=some a → DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.Ear C (ownerAt C hB (frame C hB hd P m) a)
  trueFan : ∀i a,
    (Layout.Pattern.mk (w C hB hd P m) tip 0 0).onFan i a=true → Fan C hB hd P m i a

theorem marks : Nonempty (Marks C hB hd P m) := by
  let W := w C hB hd P m
  let fan := Fan C hB hd P m
  let M := frame C hB hd P m
  let Missing (i : Shell) (a : Anchor) := K9.Exterior.SupportOrder.NineExterior.Arc.position (left W i) a≤W i ∧ ¬fan i a
  have fix (i : Shell) (a : Anchor) (miss : Missing i a) : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.Ear C (ownerAt C hB M a) :=
    (paid C hB hd P m i miss.1).resolve_left miss.2
  have unique {a b : Anchor} (ea : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.Ear C (ownerAt C hB M a))
      (eb : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.Ear C (ownerAt C hB M b)) : a=b :=
    owner_injective C hB M (DiskCovering.N25.Lower.B15.TwoEars.unique C hB ea eb)
  have chooseTip (t : Option Anchor) (all : ∀i a,Missing i a → t=some a)
      (i : Shell) (a : Anchor) (on : (Layout.Pattern.mk W t 0 0).onFan i a=true) : fan i a := by
    have member : a=left W i ∨ a=right W i ∨ K9.Exterior.SupportOrder.NineExterior.Arc.position (left W i) a≤W i ∧ t≠some a :=
      of_decide_eq_true on
    have hw := ends C hB hd P m i
    rcases member with rfl | rfl | ⟨pos,ok⟩
    · exact hw.1
    · exact hw.2
    · by_contra bad; exact ok (all i a ⟨pos,bad⟩)
  by_cases missing : ∃i a,Missing i a
  · obtain ⟨i,a,miss⟩ := missing
    refine ⟨⟨some a,?_,?_,chooseTip (some a) ?_⟩⟩
    · apply List.any_eq_true.mpr
      refine ⟨i,List.mem_finRange i,decide_eq_true ?_⟩
      have lo : a≠left W i := fun eqn=>miss.2 (eqn ▸ (ends C hB hd P m i).1)
      have hi : a≠right W i := fun eqn=>miss.2 (eqn ▸ (ends C hB hd P m i).2)
      have reach := K9.Exterior.SupportOrder.NineExterior.Arc.point_position (left W i) a
      have bound : K9.Exterior.SupportOrder.NineExterior.Arc.position (left W i) a≤W i := miss.1
      change 0<K9.Exterior.SupportOrder.NineExterior.Arc.position (left W i) a ∧ K9.Exterior.SupportOrder.NineExterior.Arc.position (left W i) a<W i
      constructor
      · by_contra! hn
        rw [show K9.Exterior.SupportOrder.NineExterior.Arc.position (left W i) a=0 by omega,K9.Exterior.SupportOrder.NineExterior.Arc.point_zero] at reach
        exact lo reach.symm
      · by_contra! hn
        rw [show K9.Exterior.SupportOrder.NineExterior.Arc.position (left W i) a=W i by omega] at reach
        apply hi
        rw [←reach]
        apply Fin.ext
        simp [right,K9.Exterior.SupportOrder.NineExterior.Arc.point,Fin.val_add,Nat.add_mod_mod]
    · intro b hb
      cases hb
      exact fix i a miss
    · intro j b mb
      exact congrArg some (unique (fix i a miss) (fix j b mb))
  · exact ⟨⟨none,rfl,fun a h=>by contradiction,
        chooseTip none (fun i a h=>False.elim (missing ⟨i,a,h⟩))⟩⟩

end
end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart
