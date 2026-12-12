module

public import DiskCovering.N24.Lower.B16.FanGeometry

@[expose] public section

namespace DiskCovering.N24.Lower.B16.FanExit
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B16.RoutedFans DiskCovering.N24.Lower.B16.ProfileDirectory DiskCovering.N24.Lower.B16.CoreFamilies DiskCovering.N24.Lower.B16.OriginalRodLabels DiskCovering.N24.Lower.B16.CapRows DiskCovering.N24.Lower.B16.FanCount DiskCovering.N24.Lower.B16.ShellFans
open scoped BigOperators Classical
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (hb : D.B=16) (C : ActualAnnulus D)
    (G : Geometry D hb C)

private abbrev ord := shellOrder (D:=D) (C:=C) G.action
private abbrev len (i : Fin 7) := steps D C hb (ord D hb C G i)
private abbrev flip := DiskCovering.N24.Lower.B16.FanExit.Geometry.reverse D hb C G
private abbrev offset := DiskCovering.N24.Lower.B16.FanExit.Geometry.selectedOffset D hb C G

private def physical (i : Fin 7) (j : ℕ) (hj : j<len D hb C G i) : Position D C hb :=
  ⟨ord D hb C G i,⟨if flip D hb C G then len D hb C G i-1-j else j,by dsimp only [len] at hj ⊢; split <;> omega⟩⟩

private def actualNode (i : Fin 7) (j : ℕ) (hj : j≤len D hb C G i) :=
  DiskCovering.N24.Lower.B16.FanPath.node D C hb (ord D hb C G i) ⟨if flip D hb C G then len D hb C G i-j else j,by dsimp only [len] at hj ⊢; split <;> omega⟩

private def nodeIndex (i : Fin 7) (j : ℕ) (hj : j≤len D hb C G i) : Port :=
  ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) ⟨actualNode D hb C G i j hj,DiskCovering.N24.Lower.B16.FanPath.node_boundary D C hb _ _⟩).cast hb

private def signedStep (rev : Bool) (n : ℕ) : Port := if rev then -(Fin.ofNat 16 n) else Fin.ofNat 16 n

private theorem signed_add (rev : Bool) (m n : ℕ) :
    signedStep rev (m+n)=signedStep rev m+signedStep rev n := by
  have add : Fin.ofNat 16 (m+n) = Fin.ofNat 16 m + Fin.ofNat 16 n := by
    apply Fin.ext
    simp only [Fin.val_ofNat,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]
  cases rev <;> simp only [signedStep,Bool.false_eq_true,ite_false,ite_true,add,neg_add]

private theorem at_index (i : Fin 7) (j : ℕ) (hj : j≤len D hb C G i) :
    D.boundary.owner (DiskCovering.N24.Lower.B16.PathExclusion.port D hb (nodeIndex D hb C G i j hj))=actualNode D hb C G i j hj :=
  (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _

private theorem movement (hr : R≤comparisonRadius) (i : Fin 7) (j : ℕ) (hj : j<len D hb C G i) :
    nodeIndex D hb C G i (j+1) hj=nodeIndex D hb C G i j hj.le+
      signedStep (flip D hb C G) (physicalSpan D C hb (physical D hb C G i j hj)) := by
  let p:=physical D hb C G i j hj
  obtain ⟨left,right⟩:=DiskCovering.N24.Lower.B16.FanPath.endpoints D C hb p
  have adv:=DiskCovering.N24.Lower.B16.OwnerSpans.endpoint D C hb p (DiskCovering.N24.Lower.B16.OwnerSpans.positive D C hb hr p)
  have end_idx:=congrArg Fin.val (D.owner_injective adv)
  change (D.boundary.next^[physicalSpan D C hb p] (DiskCovering.N24.Lower.B16.CapBoundary.owners D C hb p).1).val=(DiskCovering.N24.Lower.B16.CapBoundary.owners D C hb p).2.val at end_idx
  rw [DiskCovering.N24.Lower.Geometry.GuardPocket.step_val] at end_idx
  simp only [hb] at end_idx
  have first:=at_index D hb C G i j hj.le
  have last:=at_index D hb C G i (j+1) hj
  let u:=nodeIndex D hb C G i j hj.le
  let v:=nodeIndex D hb C G i (j+1) hj
  let n:=physicalSpan D C hb p
  by_cases rev : flip D hb C G=true
  · have ordA : actualNode D hb C G i j hj.le=DiskCovering.N24.Lower.B16.FanPath.node D C hb p.1 p.2.succ := by
      apply congrArg (DiskCovering.N24.Lower.B16.FanPath.node D C hb _)
      apply Fin.ext
      simp only [physical,p,rev,ite_true,Fin.val_succ]
      omega
    have ordB : actualNode D hb C G i (j+1) hj=DiskCovering.N24.Lower.B16.FanPath.node D C hb p.1 p.2.castSucc := by
      apply congrArg (DiskCovering.N24.Lower.B16.FanPath.node D C hb _)
      apply Fin.ext
      simp only [physical,p,rev,ite_true,Fin.val_castSucc]
      omega
    have U:=congrArg Fin.val (D.owner_injective ((first.trans ordA).trans right.symm))
    have V:=congrArg Fin.val (D.owner_injective ((last.trans ordB).trans left.symm))
    change u.val=(DiskCovering.N24.Lower.B16.CapBoundary.owners D C hb p).2.val at U
    change v.val=(DiskCovering.N24.Lower.B16.CapBoundary.owners D C hb p).1.val at V
    change v=u+signedStep (flip D hb C G) n
    rw [signedStep,ite_eq_left rev,←sub_eq_add_neg]
    apply Fin.ext
    rw [Fin.val_sub,Fin.val_ofNat]
    change (_+n)%16=_ at end_idx
    have uv:=u.isLt
    have vv:=v.isLt
    omega
  · have ordA : actualNode D hb C G i j hj.le=DiskCovering.N24.Lower.B16.FanPath.node D C hb p.1 p.2.castSucc := by
      apply congrArg (DiskCovering.N24.Lower.B16.FanPath.node D C hb _);apply Fin.ext
      simp [p,physical,rev]
    have ordB : actualNode D hb C G i (j+1) hj=DiskCovering.N24.Lower.B16.FanPath.node D C hb p.1 p.2.succ := by
      apply congrArg (DiskCovering.N24.Lower.B16.FanPath.node D C hb _);apply Fin.ext
      simp [p,physical,rev]
    have U:=congrArg Fin.val (D.owner_injective ((first.trans ordA).trans left.symm))
    have V:=congrArg Fin.val (D.owner_injective ((last.trans ordB).trans right.symm))
    change u.val=(DiskCovering.N24.Lower.B16.CapBoundary.owners D C hb p).1.val at U
    change v.val=(DiskCovering.N24.Lower.B16.CapBoundary.owners D C hb p).2.val at V
    change v=u+signedStep (flip D hb C G) n
    rw [signedStep,ite_eq_right rev]
    apply Fin.ext
    rw [Fin.val_add,Fin.val_ofNat]
    change (_+n)%16=_ at end_idx
    omega

private def progress (p : DiskCovering.N24.Lower.B16.Profile.Row) (k : ℕ) (i : Fin 7) (j : ℕ) :=
  j+(if 0<digit p.y i.val ∧ k<j then 1 else 0)

private theorem marked (hr : R≤comparisonRadius) (p : DiskCovering.N24.Lower.B16.Profile.Row)
    (one : (source G.family).ears≤1) (pt : p.t=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G))
    (py : p.y=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G)) (i : Fin 7) (j : ℕ) (hj : j<len D hb C G i) :
    physicalSpan D C hb (physical D hb C G i j hj)=2 ↔ 0<digit p.y i.val ∧ j=offset D hb C G := by
  let E:=DiskCovering.N24.Lower.B16.CapBudget.ears (physicalSpan D C hb)
  let s:=ord D hb C G i
  let v:=physical D hb C G i j hj
  have l : E.card≤1:=G.earCount.symm.trans_le one
  have dit:=(DiskCovering.N24.Lower.B16.FanExit.Geometry.digits D hb C G hr p pt py i).2
  have active : 0<digit p.y i.val ↔ ∃ k : Fin (steps D C hb s),physicalSpan D C hb ⟨s,k⟩=2 := by
    rw [dit,fanEars,Finset.card_pos]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,(Finset.mem_filter.mp hk).2⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  constructor
  · intro cap
    have mem : v∈E:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,cap⟩
    have nonempty : E.Nonempty:=⟨v,mem⟩
    have eq:=Finset.card_le_one.mp l v mem (Classical.choose nonempty) (Classical.choose_spec nonempty)
    refine ⟨active.mpr ⟨v.2,cap⟩,?_⟩
    change j=(if h : E.Nonempty then _ else 0)
    rw [dite_eq_left nonempty,←eq]
    by_cases rev : flip D hb C G=true
    · simp only [v,physical,rev,ite_true,len] at *
      have bound : j < steps D C hb (ord D hb C G i) := hj
      omega
    · simp only [v,physical,rev,Bool.false_eq_true,ite_false]
  · rintro ⟨yes,rfl⟩
    obtain ⟨k,cap⟩:=active.mp yes
    let e : Position D C hb:=⟨s,k⟩
    have mem : e∈E:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,cap⟩
    have nonempty : E.Nonempty:=⟨e,mem⟩
    have eq:=Finset.card_le_one.mp l e mem (Classical.choose nonempty) (Classical.choose_spec nonempty)
    have slot : offset D hb C G=(if flip D hb C G then steps D C hb s-1-k.val else k.val) := by
      change (if h : E.Nonempty then _ else 0)=_
      rw [dite_eq_left nonempty,←eq]
    have old : (physical D hb C G i (offset D hb C G) hj).2=k := by
      apply Fin.ext
      dsimp only [physical]
      rw [slot]
      by_cases rev : flip D hb C G=true
      · simp only [rev,ite_true]
        have bound := k.isLt
        dsimp only [s,len] at *
        omega
      · simp only [rev,Bool.false_eq_true,ite_false]
    have same : physical D hb C G i (offset D hb C G) hj=e :=
      congrArg (Sigma.mk s) old
    exact same.symm ▸ cap
private theorem base_node (i : Fin 7) :
    actualNode D hb C G i 0 (Nat.zero_le _)=
      if flip D hb C G then C.rim.support (ord D hb C G i)
      else C.rim.support (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim (ord D hb C G i)) := by
  obtain ⟨first,last⟩:=DiskCovering.N24.Lower.B16.FanPath.ends D C hb (ord D hb C G i)
  by_cases rev : flip D hb C G=true
  · simpa only [actualNode,rev,ite_true,Nat.sub_zero,Fin.last,len] using last
  · simp only [actualNode,rev,Bool.false_eq_true,ite_false]
    convert first using 2
    apply Fin.ext
    simp

private theorem end_node (i : Fin 7) :
    actualNode D hb C G i (len D hb C G i) le_rfl=
      if flip D hb C G then C.rim.support (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim (ord D hb C G i))
      else C.rim.support (ord D hb C G i) := by
  obtain ⟨first,last⟩:=DiskCovering.N24.Lower.B16.FanPath.ends D C hb (ord D hb C G i)
  by_cases rev : flip D hb C G=true
  · simp only [actualNode,rev,ite_true,Nat.sub_self]
    convert first using 2
    apply Fin.ext
    simp
  · simpa only [actualNode,rev,Bool.false_eq_true,ite_false,Fin.last,len] using last

private theorem joins (i : Fin 7) :
    nodeIndex D hb C G (finRotate 7 i) 0 (Nat.zero_le _)=nodeIndex D hb C G i (len D hb C G i) le_rfl := by
  let n:=finRotate 7 i
  have move:=shellMove (D:=D) (C:=C) G.action i
  have same : actualNode D hb C G n 0 (Nat.zero_le _)=actualNode D hb C G i (len D hb C G i) le_rfl := by
    rw [base_node,end_node]
    by_cases fw : G.action.val<7
    · simp only [ite_eq_left fw] at move
      have rev : flip D hb C G=false:=by simp only [flip,DiskCovering.N24.Lower.B16.FanExit.Geometry.reverse,decide_eq_false_iff_not];omega
      simp only [rev,Bool.false_eq_true,ite_false]
      exact congrArg C.rim.support (by rw [←move];exact (finRotate C.rim.size).symm_apply_apply _)
    · simp only [ite_eq_right fw] at move
      have rev : flip D hb C G=true:=by simp only [flip,DiskCovering.N24.Lower.B16.FanExit.Geometry.reverse,decide_eq_true_eq];omega
      simp only [rev,ite_true]
      exact congrArg C.rim.support (by rw [←move];exact ((finRotate C.rim.size).symm_apply_apply _).symm)
  have ports:=D.owner_injective (((at_index D hb C G n 0 (Nat.zero_le _)).trans same).trans
    (at_index D hb C G i (len D hb C G i) le_rfl).symm)
  apply Fin.ext
  have values := congrArg Fin.val ports
  exact values

private theorem local_count (hr : R≤comparisonRadius) (p : DiskCovering.N24.Lower.B16.Profile.Row)
    (one : (source G.family).ears≤1) (pt : p.t=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G))
    (py : p.y=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G)) (i : Fin 7) :
    progress p (offset D hb C G) i (len D hb C G i)=digit p.t i.val+digit p.y i.val := by
  obtain ⟨dt,dy⟩:=DiskCovering.N24.Lower.B16.FanExit.Geometry.digits D hb C G hr p pt py i
  have all:=ear_partition_public D hb C
  have yb:=Finset.single_le_sum (f:=fanEars D hb C) (fun v _=>Nat.zero_le (fanEars D hb C v)) (Finset.mem_univ (ord D hb C G i))
  rw [all,←G.earCount,←dy] at yb
  rw [dt]
  by_cases has : 0<digit p.y i.val
  · obtain ⟨k,mem⟩:=Finset.card_pos.mp (show 0<fanEars D hb C (ord D hb C G i) by rw [←dy];exact has)
    let n:=len D hb C G i
    let j:=if flip D hb C G then n-1-k.val else k.val
    have kn : k.val<n:=k.isLt
    have bound : j<n:=by dsimp only [j];split <;> omega
    have pos : (physical D hb C G i j bound).2=k := by
      apply Fin.ext
      by_cases rev : flip D hb C G=true
      · simp only [physical,j,rev,ite_true,n,len] at *
        omega
      · simp only [physical,j,rev,Bool.false_eq_true,ite_false]
    have inc : physicalSpan D C hb (physical D hb C G i j bound)=2 := by
      rw [show physical D hb C G i j bound=⟨ord D hb C G i,k⟩ from congrArg (Sigma.mk _) pos]
      exact (Finset.mem_filter.mp mem).2
    have here:=(marked D hb C G hr p one pt py i j bound).mp inc
    have off : offset D hb C G<len D hb C G i:=here.2 ▸ bound
    simp only [progress,ite_eq_left (And.intro has off)]
    dsimp only [len,ord] at *
    omega
  · simp only [progress,has,false_and,ite_false]
    dsimp only [len,ord] at *
    omega

private theorem local_index (hr : R≤comparisonRadius) (p : DiskCovering.N24.Lower.B16.Profile.Row)
    (one : (source G.family).ears≤1) (pt : p.t=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G))
    (py : p.y=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G)) (i : Fin 7) (j : ℕ) (bound : j≤len D hb C G i) :
    nodeIndex D hb C G i j bound=nodeIndex D hb C G i 0 (Nat.zero_le _)+
      signedStep (flip D hb C G) (progress p (offset D hb C G) i j) := by
  induction j with
  | zero => simp [progress,signedStep]
  | succ j ih =>
    let f:=physical D hb C G i j bound
    have step:=movement D hb C G hr i j bound
    have marked':=marked D hb C G hr p one pt py i j bound
    have small:=G.short f
    have positive:=DiskCovering.N24.Lower.B16.OwnerSpans.positive D C hb hr f
    have one_or_two : physicalSpan D C hb f=1 ∨ physicalSpan D C hb f=2 := by
      dsimp only [physicalSpan] at small ⊢
      omega
    have exactStep : progress p (offset D hb C G) i (j+1)=
        progress p (offset D hb C G) i j+physicalSpan D C hb f := by
      rcases one_or_two with h|h
      · have wrong : ¬(0<digit p.y i.val ∧ j=offset D hb C G):=by
          intro eq;have:=marked'.mpr eq;change physicalSpan D C hb f=2 at this;omega
        unfold progress
        rw [h]
        split_ifs <;> omega
      · have hit:=marked'.mp h
        unfold progress
        rw [h]
        split_ifs <;> omega
    rw [step,ih (by omega),exactStep,signed_add,add_assoc]

private theorem global_index (hr : R≤comparisonRadius) (p : DiskCovering.N24.Lower.B16.Profile.Row)
    (one : (source G.family).ears≤1) (pt : p.t=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G))
    (py : p.y=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G)) (i : Fin 7) :
    nodeIndex D hb C G i 0 (Nat.zero_le _)=DiskCovering.N24.Lower.B16.FanExit.Geometry.base D hb C G+
      signedStep (flip D hb C G) (start p i.val) := by
  refine Fin.induction ?_ (fun k ih=>?_) i
  · have eq : nodeIndex D hb C G 0 0 (Nat.zero_le _)=DiskCovering.N24.Lower.B16.FanExit.Geometry.base D hb C G := by
      by_cases rev : flip D hb C G=true <;> simp [nodeIndex,actualNode,DiskCovering.N24.Lower.B16.FanExit.Geometry.base,rev,flip,Fin.last]
    simpa [start,signedStep] using eq
  · have rot : finRotate 7 k.castSucc=k.succ := by
      apply Fin.ext
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      exact Nat.mod_eq_of_lt k.succ.isLt
    have endIdx:=local_index D hb C G hr p one pt py k.castSucc (len D hb C G k.castSucc) le_rfl
    rw [local_count D hb C G hr p one pt py,ih] at endIdx
    have seam:=joins D hb C G k.castSucc
    rw [rot] at seam
    have next : start p k.succ.val=start p k.castSucc.val+(digit p.t k.val+digit p.y k.val) := by
      simp [start,List.range_succ]
    have val : k.castSucc.val = k.val := rfl
    rw [seam,endIdx,next,val,add_assoc,←signed_add]

private def ownerAt (n : ℕ) := D.boundary.owner (DiskCovering.N24.Lower.B16.PathExclusion.port D hb
  (DiskCovering.N24.Lower.B16.FanExit.Geometry.base D hb C G+signedStep (flip D hb C G) n))

private theorem label_owner (n : ℕ) : DiskCovering.N24.Lower.B16.FanExit.Geometry.address D hb C G (n%16)=ownerAt D hb C G n := by
  rw [DiskCovering.N24.Lower.B16.FanExit.Geometry.address,dite_eq_left (Nat.mod_lt _ (by decide : 0<16))]
  apply congrArg D.boundary.owner
  apply Fin.ext
  by_cases rev : flip D hb C G=true
  · change (DiskCovering.N24.Lower.B16.CyclicClock.owner (DiskCovering.N24.Lower.B16.FanExit.Geometry.base D hb C G) (flip D hb C G) ⟨n%16,_⟩).val=_
    simp only [signedStep,rev,ite_true,←sub_eq_add_neg,DiskCovering.N24.Lower.B16.PathExclusion.port,Fin.val_cast,
      Fin.val_sub,Fin.val_ofNat,DiskCovering.N24.Lower.B16.CyclicClock.owner]
    omega
  · change (DiskCovering.N24.Lower.B16.CyclicClock.owner (DiskCovering.N24.Lower.B16.FanExit.Geometry.base D hb C G) (flip D hb C G) ⟨n%16,_⟩).val=_
    simp only [signedStep,rev,Bool.false_eq_true,ite_false,DiskCovering.N24.Lower.B16.PathExclusion.port,Fin.val_cast,
      Fin.val_add,Fin.val_ofNat,DiskCovering.N24.Lower.B16.CyclicClock.owner]

private theorem label_node (hr : R≤comparisonRadius) (p : DiskCovering.N24.Lower.B16.Profile.Row)
    (one : (source G.family).ears≤1) (pt : p.t=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G))
    (py : p.y=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G)) (i : Fin 7) (j : ℕ) (bound : j≤len D hb C G i) :
    ownerAt D hb C G (start p i.val+progress p (offset D hb C G) i j)=actualNode D hb C G i j bound := by
  have step:=local_index D hb C G hr p one pt py i j bound
  rw [global_index D hb C G hr p one pt py,add_assoc,←signed_add] at step
  rw [ownerAt,←step]
  exact at_index D hb C G i j bound
private theorem label_shell (i : Fin 7) :
    DiskCovering.N24.Lower.B16.FanExit.Geometry.address D hb C G (16+i.val)=C.rim.vertex (ord D hb C G i) :=
  (innerAddress D hb C G (Fin.castAdd 1 i)).trans (shellSlot D C G.labels G.action i)

private theorem triple_image {α : Type*} [DecidableEq α] (f : ℕ→α) (x y z : ℕ) :
    (triple x y z).image f={f x,f y,f z} := by simp [triple]

private theorem header (hr : R≤comparisonRadius) (p : DiskCovering.N24.Lower.B16.Profile.Row)
    (one : (source G.family).ears≤1) (pt : p.t=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G))
    (py : p.y=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G)) (i : Fin 7) :
    (triple ((start p i.val)%16) (16+(i.val+6)%7) (16+i.val)).image (DiskCovering.N24.Lower.B16.FanExit.Geometry.address D hb C G)∈DiskCovering.N24.Lower.B16.FanPath.faces D C hb := by
  let z : Fin 7:=⟨(i.val+6)%7,by omega⟩
  let s:=ord D hb C G i
  let t:=ord D hb C G z
  have next : finRotate 7 z=i := by
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    dsimp only [z]
    have:=i.isLt
    omega
  have rel:=shellMove (D:=D) (C:=C) G.action z
  have node:=label_node D hb C G hr p one pt py i 0 (Nat.zero_le _)
  rw [show progress p (offset D hb C G) i 0=0 by simp [progress],add_zero,base_node] at node
  rw [triple_image,label_owner,node,show 16+(i.val+6)%7=16+z.val from rfl,label_shell,label_shell]
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  by_cases fw : G.action.val<7
  · simp only [ite_eq_left fw,next] at rel
    have rev : flip D hb C G=false:=by simp only [flip,DiskCovering.N24.Lower.B16.FanExit.Geometry.reverse,decide_eq_false_iff_not];omega
    have prev : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim s=t := by
      change (finRotate C.rim.size).symm _=_
      have advance : finRotate C.rim.size t = s := rel
      exact (congrArg (finRotate C.rim.size).symm advance.symm).trans
        ((finRotate C.rim.size).symm_apply_apply t)
    apply Finset.mem_image.mpr
    refine ⟨t,Finset.mem_univ _,?_⟩
    simp only [DiskCovering.N24.Lower.B16.FanPath.rim,rev,ite_false,Bool.false_eq_true,rel,prev,t,s]
    ext v;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  · simp only [ite_eq_right fw,next] at rel
    have rev : flip D hb C G=true:=by simp only [flip,DiskCovering.N24.Lower.B16.FanExit.Geometry.reverse,decide_eq_true_eq];omega
    apply Finset.mem_image.mpr
    refine ⟨s,Finset.mem_univ _,?_⟩
    simp only [DiskCovering.N24.Lower.B16.FanPath.rim,rev,ite_true,rel,s]
    ext v;simp only [Finset.mem_insert,Finset.mem_singleton];tauto

private theorem strip_shape (hr : R≤comparisonRadius) (p : Position D C hb) :
    DiskCovering.N24.Lower.B16.FanPath.strip D C hb p={C.rim.vertex p.1,D.boundary.owner (DiskCovering.N24.Lower.B16.CapBoundary.owners D C hb p).1,
      D.boundary.owner (DiskCovering.N24.Lower.B16.CapBoundary.owners D C hb p).2} := by
  obtain ⟨left,right⟩:=DiskCovering.N24.Lower.B16.FanPath.endpoints D C hb p
  have a : DiskCovering.N24.Lower.B16.FanPath.node D C hb p.1 p.2.castSucc = DiskCovering.N24.Lower.B16.FanPath.atStep D C hb p.1 p.2.val :=
    DiskCovering.N24.Lower.B16.FanPath.node_eq D C hb hr p.1 p.2.val p.2.isLt.le
  have b : DiskCovering.N24.Lower.B16.FanPath.node D C hb p.1 p.2.succ = DiskCovering.N24.Lower.B16.FanPath.atStep D C hb p.1 (p.2.val+1) :=
    DiskCovering.N24.Lower.B16.FanPath.node_eq D C hb hr p.1 (p.2.val+1) p.2.isLt
  rw [left,right,a,b]
  rfl

private theorem physical_pair (i : Fin 7) (j : ℕ) (hj : j<len D hb C G i) :
    let pos:=physical D hb C G i j hj
    let a:=D.boundary.owner (DiskCovering.N24.Lower.B16.CapBoundary.owners D C hb pos).1
    let b:=D.boundary.owner (DiskCovering.N24.Lower.B16.CapBoundary.owners D C hb pos).2
    (if flip D hb C G then b else a)=actualNode D hb C G i j hj.le ∧
      (if flip D hb C G then a else b)=actualNode D hb C G i (j+1) hj := by
  let f:=physical D hb C G i j hj
  obtain ⟨left,right⟩:=DiskCovering.N24.Lower.B16.FanPath.endpoints D C hb f
  by_cases rev : flip D hb C G=true
  · simp only [rev,ite_true]
    constructor
    · apply right.trans
      apply congrArg (DiskCovering.N24.Lower.B16.FanPath.node D C hb _)
      apply Fin.ext
      simp only [physical,f,rev,ite_true,Fin.val_succ]
      omega
    · apply left.trans
      apply congrArg (DiskCovering.N24.Lower.B16.FanPath.node D C hb _)
      apply Fin.ext
      simp only [physical,f,rev,ite_true,Fin.val_castSucc]
      omega
  · simp only [rev,Bool.false_eq_true,ite_false]
    constructor
    · apply left.trans
      apply congrArg (DiskCovering.N24.Lower.B16.FanPath.node D C hb _)
      apply Fin.ext
      simp [physical,f,rev]
    · apply right.trans
      apply congrArg (DiskCovering.N24.Lower.B16.FanPath.node D C hb _)
      apply Fin.ext
      simp [physical,f,rev]

private theorem middle_owner {i : Fin D.B} (n : ℕ)
    (hi : D.boundary.owner i=(if flip D hb C G then ownerAt D hb C G (n+2) else ownerAt D hb C G n)) :
    D.boundary.owner (D.boundary.next i)=ownerAt D hb C G (n+1) := by
  apply congrArg D.boundary.owner
  apply Fin.ext
  rw [(DiskCovering.N24.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary),DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  simp only [hb]
  by_cases rev : flip D hb C G=true
  · simp only [rev,ite_true] at hi
    have U:=congrArg Fin.val (D.owner_injective hi)
    simp only [DiskCovering.N24.Lower.B16.PathExclusion.port,Fin.val_cast,rev,signedStep,ite_true,←sub_eq_add_neg,
      Fin.val_sub,Fin.val_ofNat] at U ⊢
    omega
  · simp only [rev,Bool.false_eq_true,ite_false] at hi
    have U:=congrArg Fin.val (D.owner_injective hi)
    simp only [DiskCovering.N24.Lower.B16.PathExclusion.port,Fin.val_cast,rev,signedStep,Bool.false_eq_true,ite_false,
      Fin.val_add,Fin.val_ofNat] at U ⊢
    omega

private theorem segment (hr : R≤comparisonRadius) (p : DiskCovering.N24.Lower.B16.Profile.Row)
    (one : (source G.family).ears≤1) (pt : p.t=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G))
    (py : p.y=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G)) (i : Fin 7) (j : ℕ) (hj : j<len D hb C G i) :
    let k:=offset D hb C G
    let n:=start p i.val+j+(if 0<digit p.y i.val ∧ k<j then 1 else 0)
    let ear:=0<digit p.y i.val ∧ j=k
    let face:=triple (16+i.val) (n%16) ((n+(if ear then 2 else 1))%16)
    face.image (DiskCovering.N24.Lower.B16.FanExit.Geometry.address D hb C G)∈DiskCovering.N24.Lower.B16.FanPath.faces D C hb ∧
      (ear → (triple (n%16) ((n+1)%16) ((n+2)%16)).image (DiskCovering.N24.Lower.B16.FanExit.Geometry.address D hb C G)∈DiskCovering.N24.Lower.B16.FanPath.faces D C hb) := by
  let k:=offset D hb C G
  let n:=start p i.val+j+(if 0<digit p.y i.val ∧ k<j then 1 else 0)
  let ear:=0<digit p.y i.val ∧ j=k
  let f:=physical D hb C G i j hj
  have n0 : n=start p i.val+progress p k i j:=by dsimp only [n,progress];omega
  have n1 : n+(if ear then 2 else 1)=start p i.val+progress p k i (j+1) := by
    dsimp only [n,ear,progress]
    split_ifs <;> omega
  have left0:=label_node D hb C G hr p one pt py i j hj.le
  have right0:=label_node D hb C G hr p one pt py i (j+1) hj
  have begin : ownerAt D hb C G n=actualNode D hb C G i j hj.le := by rw [n0]; exact left0
  have finish : ownerAt D hb C G (n+(if ear then 2 else 1))=actualNode D hb C G i (j+1) hj := by rw [n1]; exact right0
  obtain ⟨first,second⟩:=physical_pair D hb C G i j hj
  let a:=(DiskCovering.N24.Lower.B16.CapBoundary.owners D C hb f).1
  let b:=(DiskCovering.N24.Lower.B16.CapBoundary.owners D C hb f).2
  have m0 : (if flip D hb C G then D.boundary.owner b else D.boundary.owner a)=ownerAt D hb C G n:=first.trans begin.symm
  have m1 : (if flip D hb C G then D.boundary.owner a else D.boundary.owner b)=
      ownerAt D hb C G (n+(if ear then 2 else 1)):=second.trans finish.symm
  change ((triple _ _ _).image _∈_) ∧ (ear → _)
  constructor
  · rw [triple_image,label_shell,label_owner,label_owner]
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨f,Finset.mem_univ _,?_⟩
    rw [strip_shape D hb C hr f]
    change {C.rim.vertex (ord D hb C G i),D.boundary.owner a,D.boundary.owner b}=
      {C.rim.vertex (ord D hb C G i),ownerAt D hb C G n,ownerAt D hb C G (n+(if ear then 2 else 1))}
    rw [←m0,←m1]
    by_cases rev : flip D hb C G=true <;> simp only [rev,Bool.false_eq_true,ite_true,ite_false];
      (ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
  · intro jump
    have cap:=(marked D hb C G hr p one pt py i j hj).mpr jump
    have inc : f∈DiskCovering.N24.Lower.B16.CapBudget.ears (physicalSpan D C hb):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,cap⟩
    rw [ite_eq_left jump] at m1
    have start : D.boundary.owner a=if flip D hb C G then ownerAt D hb C G (n+2) else ownerAt D hb C G n := by
      by_cases rev : flip D hb C G=true
      · simpa only [rev,ite_true] using m1
      · simpa only [rev,Bool.false_eq_true,ite_false] using m0
    have middle:=middle_owner D hb C G n start
    rw [triple_image,label_owner,label_owner,label_owner]
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨f,inc,?_⟩
    change {D.boundary.owner a,D.boundary.owner (D.boundary.next a),D.boundary.owner b}=
      {ownerAt D hb C G n,ownerAt D hb C G (n+1),ownerAt D hb C G (n+2)}
    rw [middle,←m0,←m1]
    by_cases rev : flip D hb C G=true <;> simp only [rev,Bool.false_eq_true,ite_true,ite_false];
      (ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)

/-- Transport every row in the zero-price fan roster using its actual
indexed nodes and its unique physical ear offset in the common shell chart. -/
theorem Geometry.alignment (hr : R≤comparisonRadius) (p : DiskCovering.N24.Lower.B16.Profile.Row)
    (one : (source G.family).ears≤1) (pt : p.t=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.counts D hb C G))
    (py : p.y=encode (DiskCovering.N24.Lower.B16.FanExit.Geometry.earCounts D hb C G)) : DiskCovering.N24.Lower.B16.FanExit.Geometry.aligned D hb C G p := by
  intro i tri ht
  rcases List.mem_cons.mp ht with rfl|tail
  · exact header D hb C G hr p one pt py i
  · obtain ⟨j,hj,inc⟩:=List.mem_flatMap.mp tail
    have bound:=List.mem_range.mp hj
    rw [(DiskCovering.N24.Lower.B16.FanExit.Geometry.digits D hb C G hr p pt py i).1] at bound
    have rows:=segment D hb C G hr p one pt py i j bound
    let k:=offset D hb C G
    by_cases ear : 0<digit p.y i.val ∧ j=k
    · simp only [k,offset] at ear
      simp only [ite_eq_left ear,List.mem_cons,List.not_mem_nil,or_false] at inc
      rcases inc with rfl|rfl
      · simpa only [k,offset,ite_eq_left ear] using rows.1
      · exact rows.2 ear
    · simp only [k,offset] at ear
      simp only [ite_eq_right ear,List.mem_singleton] at inc
      subst tri
      simpa only [k,offset,ite_eq_right ear] using rows.1


end
end DiskCovering.N24.Lower.B16.FanExit
