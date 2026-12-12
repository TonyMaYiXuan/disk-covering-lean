module

public import DiskCovering.N25.Lower.B15.NonWheel.Source

@[expose] public section

/-! A priced frame is chosen in the coordinates of the word and the
catalogue core. Its single test uses the same actual owner on both halves
of an OSS edge and transports the filled pocket only in that frame. -/
namespace DiskCovering.N25.Lower.B15.NonWheel
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary K9.Exterior.NineExterior DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase

inductive AngularPrice where
  | support (k : Fin 14)
  | short (k : Fin 57)
  | endpoint (k : Fin 23)
  deriving Inhabited

def AngularPrice.spec : AngularPrice → K9.Exterior.NineExterior.AngularRoles.Spec
  | .support k => (K9.Exterior.Angles.NineExterior.supports k).val
  | .short k => (K9.Exterior.Angles.NineExterior.certified k).val
  | .endpoint k => (K9.Exterior.Endpoints.NineExterior.certified k).val

structure AngularTicket where
  price : AngularPrice
  frame : CyclicMap 9

def angleCheckFaces (w : Word) (fs : Finset (Finset Nat)) (ticket : AngularTicket) : Bool :=
  K9.Exterior.NineExterior.AngularRoles.matches ticket.price.spec (fanEnd w) fs ticket.frame &&
    ticket.price.spec.chords.all (fun z=>decide (z.2≤7))

def angleCheck (w : Word) (t : Core) (ticket : AngularTicket) : Bool := angleCheckFaces w t.faces ticket

def joinMap (m q : CyclicMap 9) : CyclicMap 9 :=
  ⟨K9.Exterior.NineExterior.Relabel.rim m q.shift, if m.reversed then !q.reversed else q.reversed⟩

theorem join_edge (m q : CyclicMap 9) (i : Fin 9) :
    K9.Exterior.NineExterior.AngularFrame.atEdge (joinMap m q) i=K9.Exterior.NineExterior.AngularFrame.atEdge m (K9.Exterior.NineExterior.AngularFrame.atEdge q i) := by
  apply Fin.ext
  have := i.isLt
  have := m.shift.isLt
  have := q.shift.isLt
  cases hm : m.reversed <;> cases hq : q.reversed <;>
    simp [joinMap,K9.Exterior.NineExterior.AngularFrame.atEdge,K9.Exterior.NineExterior.Relabel.rim,K9.Exterior.NineExterior.Relabel.edgeLabel,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,nextShell,hm,hq] <;> omega

theorem join_start (m q : CyclicMap 9) (s : Fin 9) (n : Nat) (_hi : n≤7) :
    K9.Exterior.NineExterior.AngularFrame.beginning (joinMap m q) s n=SourceFaces.orderPair m (K9.Exterior.NineExterior.AngularFrame.beginning q s n) n := by
  apply Fin.ext
  have := s.isLt
  have := m.shift.isLt
  have := q.shift.isLt
  cases hm : m.reversed <;> cases hq : q.reversed <;>
    simp [joinMap,K9.Exterior.NineExterior.AngularFrame.beginning,SourceFaces.orderPair,K9.Exterior.NineExterior.Relabel.rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,K9.Exterior.NineExterior.Pocket.atStep,hm,hq] <;> omega

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : K9.Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

theorem physical_owners (m : CyclicMap 9) (rev : Bool) (q : CyclicMap 9) (i j : Fin 9) :
    K9.Exterior.NineExterior.AngularFrame.owner C D P (joinMap m q) i=K9.Exterior.NineExterior.AngularFrame.owner C D P (joinMap m q) j ↔
      fanEnd (FaceWindows.W C D P hB m rev) (K9.Exterior.NineExterior.AngularFrame.atEdge q i)=
      fanEnd (FaceWindows.W C D P hB m rev) (K9.Exterior.NineExterior.AngularFrame.atEdge q j) := by
  let a := K9.Exterior.NineExterior.Relabel.supports C D P hB m
  let dir := K9.Exterior.NineExterior.CanonicalWord.orientation m rev
  let l := K9.Exterior.NineExterior.AngularFrame.atEdge q i
  let r := K9.Exterior.NineExterior.AngularFrame.atEdge q j
  have one := K9.Exterior.NineExterior.PhysicalWord.original_end a dir l
  have two := K9.Exterior.NineExterior.PhysicalWord.original_end a dir r
  rw [K9.Exterior.NineExterior.AngularFrame.owner,K9.Exterior.NineExterior.AngularFrame.owner,join_edge,join_edge]
  change K9.Exterior.NineExterior.RimTurns.owner C D P (K9.Exterior.NineExterior.AngularFrame.atEdge m l)=K9.Exterior.NineExterior.RimTurns.owner C D P (K9.Exterior.NineExterior.AngularFrame.atEdge m r) ↔ _
  let v (j : Fin 9) := fanEnd (K9.Exterior.NineExterior.PhysicalWord.word a dir) j
  change (K9.Exterior.NineExterior.PhysicalWord.order a dir).index (v l).val=(a l).val at one
  change (K9.Exterior.NineExterior.PhysicalWord.order a dir).index (v r).val=(a r).val at two
  have realEq : K9.Exterior.NineExterior.RimTurns.owner C D P (K9.Exterior.NineExterior.AngularFrame.atEdge m l)=K9.Exterior.NineExterior.RimTurns.owner C D P (K9.Exterior.NineExterior.AngularFrame.atEdge m r) ↔
      (a l).val=(a r).val :=
    ⟨fun e => congrArg (Fin.val : Fin C.boundary.count → Nat) e, fun e => Fin.ext e⟩
  rw [realEq,←one,←two]
  change (K9.Exterior.NineExterior.PhysicalWord.order a dir).index (v l).val=(K9.Exterior.NineExterior.PhysicalWord.order a dir).index (v r).val ↔ v l=v r
  constructor
  · intro z
    apply Fin.ext
    have hl := (v l).isLt
    have hr := (v r).isLt
    have hs := (a 8).isLt
    cases hd : dir <;> simp [K9.Exterior.NineExterior.PhysicalWord.order,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hd] at z <;> omega
  · intro eqn; rw [eqn]

include hB in
theorem AngularPrice.impossible (p : AngularPrice) (m : CyclicMap 9)
    (h : K9.Exterior.NineExterior.AngularRoles.Domain C D P m p.spec) : False := by
  cases p with
  | support i => exact (K9.Exterior.Angles.NineExterior.supports i).property C D P hB m h
  | short i => exact (K9.Exterior.Angles.NineExterior.certified i).property C D P hB m h
  | endpoint i => exact (K9.Exterior.Endpoints.NineExterior.certified i).property C D P hB m h

theorem Source.angular_domain (S : Source C D P hB) (q : CyclicMap 9) (spec : K9.Exterior.NineExterior.AngularRoles.Spec)
    (matched : K9.Exterior.NineExterior.AngularRoles.matches spec (fanEnd (FaceWindows.W C D P hB S.map S.reversed)) S.core.faces q=true)
    (small : spec.chords.all (fun z=>decide (z.2≤7))=true) :
    K9.Exterior.NineExterior.AngularRoles.Domain C D P (joinMap S.map q) spec := by
  let m := S.map
  obtain ⟨owners,pockets⟩ := Bool.and_eq_true_iff.mp matched
  constructor
  · intro i j
    exact (physical_owners C D P hB m S.reversed q i j).trans (of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp owners i (List.mem_finRange i)) j (List.mem_finRange j)))
  · intro z hz
    have bound := of_decide_eq_true (List.all_eq_true.mp small z hz)
    have paid := List.all_eq_true.mp pockets z hz
    have transfer := SourceFaces.fold_transport C D P hB m S.reversed S.matches
      (K9.Exterior.NineExterior.AngularFrame.beginning q z.1 z.2) z.2 bound 6 0 z.2 (by omega) le_rfl paid
    rw [join_start m q z.1 z.2 bound]
    cases hr : m.reversed <;> simpa only [hr,ite_true,Bool.false_eq_true,ite_false,Nat.sub_self,Nat.sub_zero] using transfer

theorem Source.angle_impossible (S : Source C D P hB) (t : AngularTicket)
    (hit : angleCheck (FaceWindows.W C D P hB S.map S.reversed) S.core t=true) : False := by
  obtain ⟨matched,small⟩ := Bool.and_eq_true_iff.mp hit
  exact AngularPrice.impossible C D P hB t.price _ (Source.angular_domain C D P hB S t.frame t.price.spec matched small)

end
end DiskCovering.N25.Lower.B15.NonWheel
