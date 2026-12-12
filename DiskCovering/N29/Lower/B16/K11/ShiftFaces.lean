module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
public import DiskCovering.N29.Lower.B16.K11.WordFaces
public import DiskCovering.N29.Lower.B16.OuterElevenCatalog
public import DiskCovering.N29.Lower.B16.K11.PortWitness
public import DiskCovering.N29.Lower.B16.RingAdvances
public import DiskCovering.N29.Lower.B16.ShiftIntervals

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (apex_at_address)
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Leaf.Classification.SixteenLeaf.Trace.RunBook (turnHand)
open Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee (Triple row)
open scoped BigOperators Classical Fin.NatCast
def Stamp (w : S→Nat) (b : Bool) (a : S) : Prop:=
  (∀ t : Fin 27,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Owns (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw w b a) ((row ((table w).get t)).image (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite w b a))) ∧
  ∀ j : O,let u:=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell b a (support w j)
    ∃ t : Fin 4,t.val<DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw w b a u ∧
      ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw w b a) u.val+t.val:Nat):O)=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset w b a) b j
instance (w : S→Nat) (b : Bool) (a : S) : Decidable (Stamp w b a):=by unfold Stamp;infer_instance

def net (w : S→Nat) : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Network 27 27:=
  ⟨table w,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite,fun _=>0⟩
def ends (w : S→Nat) :=Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.edge (net w)
theorem ends_at (s : O) (f : Bool) (i : O) :
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner s f i=(if f then DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand s f i+1 else DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand s f i) ∧
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner s f (i+1)=(if f then DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand s f i else DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand s f i+1) :=by
  cases f
  · simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand,turnHand,add_assoc]
  · simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand,turnHand]
    constructor <;> abel

def handPerm (s : O) (f : Bool) : O≃O where
  toFun:=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand s f
  invFun i:=if f then s-i-1 else i-s
  left_inv i:=by cases f <;> simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand,turnHand]
  right_inv i:=by cases f <;> simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand,turnHand]

noncomputable section
variable {n : Nat} {d : Fin n→Point} {m : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {hb : (positiveOwners d).card=16}

def lab (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i : Site) : Fin n:=
  if h:i.val<11 then v (W.perm ⟨i.val,h⟩) else ownerAt D hb (W.start+(⟨i.val-11,by omega⟩:O))
@[simp] theorem lab_shell (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (j : S) :
    lab W (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j)=v (W.perm j):=by simp [lab,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite,j.isLt]
@[simp] theorem lab_owner (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (j : O) :
    lab W (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=11) j)=ownerAt D hb (W.start+j):=by simp [lab,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite]

theorem true_face (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {t : Finset Site} (ht : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Owns W.g t) :
    t.image (lab W)∈D.labels.1:=by
  obtain ⟨j,h|⟨k,act,h⟩⟩:=ht
  · rw [h,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellRow];simp only [Finset.image_insert,Finset.image_singleton,lab_shell,lab_owner]
    have eq:=congrArg (Finset.image v) (W.endpoints j)
    simp only [Finset.image_insert,Finset.image_singleton] at eq
    have reorder (t z c : Fin n) : ({t,z,c}:Finset (Fin n))=insert c {t,z}:=by ext;simp;tauto
    have hf:=A.shellFaces (W.shellPort j)
    rw [shellSide,finRotate_apply,reorder,eq,W.port] at hf
    simpa only [reorder] using hf
  · rw [h,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerRow];simp only [Finset.image_insert,Finset.image_singleton,lab_shell,lab_owner]
    simpa only [add_assoc] using W.faces j k.val act

theorem label_shell (w : S→Nat) (b : Bool) (a j : S) :
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite w b a (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j)=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell b a j):=by
  simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite,j.isLt]
theorem label_owner (w : S→Nat) (b : Bool) (a : S) (j : O) :
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite w b a (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=11) j)=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset w b a) b j):=by
  simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite]

def sourceLabel (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (w : S→Nat) (b : Bool) (a : S) (i : Site) :=
  lab W (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite w b a i)
def addr (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (w : S→Nat) (b : Bool) (a : S) : O≃Index d:=
  ((handPerm (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset w b a) b).trans (Equiv.addLeft W.start)).trans (slot hb)

theorem actual_third (A : Full D Q v o) (Z : Autonomous d m r D.labels Q) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (w : S→Nat) (b : Bool) (a : S) (stamp : Stamp w b a)
    (same : W.g=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw w b a) (j : O) :
    A.third (addr W w b a j)=sourceLabel W w b a (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (support w j)):=by
  obtain ⟨t,h,pos⟩:=stamp.2 j
  rw [←same] at h pos
  have q:=apex_at_address A Z W none h
  rw [pos] at q
  change A.third (slot hb (W.start+DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset w b a) b j))=lab W (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite w b a (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (support w j)))
  rw [label_shell,lab_shell];exact q
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Leaf.Classification.SixteenLeaf.Trace.RunBook
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {m : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {hb : (positiveOwners d).card=16}

structure Placed (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (w : S→Nat) (b : Bool) (a : S) where
  z : Node→Point
  gap : O→ℝ
  order : K9.Classification.SixteenNinePlain.Ordered (z∘anchor) gap
  hands : ∀ j,z (anchor j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (switchPoint D.turns (addr W w b a j))
  sites : ∀ x,z (center x)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (sourceLabel W w b a x))
  actual : ∀ t : Fin 27,(Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table w).get t)).image (sourceLabel W w b a)∈D.labels.1
  faceCost : ∀ t : Fin 27,∀ i∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table w).get t),sqDist (z (center i)) (z (face t))≤r^2
  equalFace : ∀ t : Fin 27,∀ i∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table w).get t),∀ j∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table w).get t),
    sqDist (z (center i)) (z (face t))=sqDist (z (center j)) (z (face t))
  seams : ∀ j : O,sqDist (z (own j)) (z (anchor j))≤r^2 ∧ sqDist (z (own (j+1))) (z (anchor j))≤r^2
  equalHand : ∀ j : O,sqDist (z (anchor j)) (z (own j))=sqDist (z (anchor j)) (z (own (j+1)))
  rods : ∀ e : Fin 113,sqDist (z (ends w e).1) (z (ends w e).2)≤r^2

theorem owner_ends (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (w : S→Nat) (b : Bool) (a : S) (j : O) :
    sourceLabel W w b a (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite j)=D.owner (if b then cycleNext (addr W w b a j) else addr W w b a j) ∧
    sourceLabel W w b a (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (j+1))=D.owner (if b then addr W w b a j else cycleNext (addr W w b a j)):=by
  let s:=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset w b a
  have ix : addr W w b a j=slot hb (W.start+DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand s b j):=rfl
  have nx : cycleNext (addr W w b a j)=slot hb (W.start+(DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand s b j+1)) := by
    rw [ix]
    calc
      _ = slot hb ((W.start+DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand s b j)+1) := slot_next hb _
      _ = _ := by rw [add_assoc]
  obtain ⟨u,t⟩:=ends_at s b j
  simp only [sourceLabel,label_owner,lab_owner,ownerAt]
  change D.owner (slot hb (W.start+DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner s b j))=_ ∧ D.owner (slot hb (W.start+DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner s b (j+1)))=_
  rw [u,t,nx,ix];cases b <;> simp

theorem realize (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (Y : Measured A) (M : CappedMinimum 29 n r d)
    (w : S→Nat) (b : Bool) (a : S) (ok : Stamp w b a) (same : W.g=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw w b a) : Nonempty (Placed W w b a):=by
  let label:=sourceLabel W w b a
  let tri:=fun t : Fin 27=>Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table w).get t)
  have actual (t : Fin 27) : (tri t).image label∈D.labels.1:=by
    have good:=ok.1 t;rw [←same] at good
    have face_mem := true_face A W good
    rw [Finset.image_image] at face_mem
    exact face_mem
  obtain ⟨witness,wp⟩ : ∃ f : Fin 27→Point,∀ t,∀ x∈tri t,sqDist (d (label x)) (f t)≤r^2 ∧
          ∀ y∈tri t,sqDist (d (label x)) (f t)=sqDist (d (label y)) (f t):=by
    have one (t : Fin 27) : ∃ h,∀ x∈tri t,sqDist (d (label x)) h≤r^2 ∧
          ∀ y∈tri t,sqDist (d (label x)) h=sqDist (d (label y)) h:=by
      obtain ⟨h,_,hit⟩:=D.face_rods M.covering (actual t)
      refine ⟨h,?_⟩;intro x hx
      have lx:=hit _ (Finset.mem_image_of_mem label hx)
      refine ⟨lx.1,?_⟩;intro y hy
      rw [sqDist_swap (d (label x)) h,sqDist_swap (d (label y)) h]
      exact le_antisymm (lx.2 _) ((hit _ (Finset.mem_image_of_mem label hy)).2 _)
    exact Classical.axiomOfChoice one
  let s:=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset w b a
  let H:=fun j=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (switchPoint D.turns (addr W w b a j))
  let z:=fun i : Node=>if u:i.val<16 then H ⟨i.val,u⟩
    else if t:i.val<43 then Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (label ⟨i.val-16,by omega⟩)) else Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (witness ⟨i.val-43,by omega⟩)
  have anc (j : O) : z (anchor j)=H j:=by simp [z,anchor,j.isLt]
  have site (x : Site) : z (center x)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (label x)):=by simp [z,center,show 16+x.val<43 by omega]
  have wit (t : Fin 27) : z (face t)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (witness t):=by simp [z,face,show ¬43+t.val<16 by omega]
  have handEq (j : O) : W.drawing.hand (s+turnHand b j)=switchPoint D.turns (addr W w b a j):=W.anchor _
  obtain ⟨gap,order⟩:=ordering b _ _ (shift W.drawing.ordered s)
  have ord : K9.Classification.SixteenNinePlain.Ordered (z∘anchor) gap:=by simpa only [Function.comp_def,anc,H,handEq] using order
  have cost (t : Fin 27) (x) (hx : x∈tri t) : sqDist (z (center x)) (z (face t))≤r^2:=by
    rw [site,wit,dist_orient];exact (wp t x hx).1
  have seam (j : O) : sqDist (z (own j)) (z (anchor j))≤r^2 ∧ sqDist (z (own (j+1))) (z (anchor j))≤r^2:=by
    have pairs:=owner_ends W w b a j
    obtain ⟨_,tie,cap⟩:=Y.anchor (addr W w b a j)
    have c₁:=(sqDist_swap _ _).trans_le cap
    have c₂:=(sqDist_swap _ _).trans_le (tie.symm.trans_le cap)
    simp only [own,site,anc,H,label,dist_orient,pairs.1,pairs.2]
    cases b <;> first | exact ⟨c₁,c₂⟩ | exact ⟨c₂,c₁⟩
  have sameHand (j : O) : sqDist (z (anchor j)) (z (own j))=sqDist (z (anchor j)) (z (own (j+1))):=by
    obtain ⟨first,last⟩:=owner_ends W w b a j
    have tie:=(Y.anchor (addr W w b a j)).2.1
    simp only [own,site,anc,H,label,dist_orient,first,last]
    cases b <;> first | exact tie | exact tie.symm
  refine ⟨⟨z,gap,ord,anc,site,actual,cost,?_,seam,sameHand,?_⟩⟩
  · intro t i hi j hj;rw [site,site,wit,dist_orient,dist_orient];exact (wp t i hi).2 j hj
  · intro e;by_cases h:e.val<81
    · simp only [ends,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.edge,dite_eq_left h]
      apply cost
      split_ifs <;> simp [net,tri,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row]
    · simp only [ends,Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.edge,dite_eq_right h]
      split_ifs <;> first | exact (seam _).1 | exact (seam _).2

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot vsub)
open Geometry.Rod (orient orient_cyclic)

open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Fin.NatCast

/-- A source is one reference ring and the set of its independently movable interfaces. -/
structure Recipe where
  sourceIndex : Fin 790
  reference : Nat
  movable : Nat
  flags : Nat
  start : S
  reverse : Bool
  deriving Inhabited

def word (x : Recipe) := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.word 11 x.reference
def moves (x : Recipe) (j : S) := x.flags.testBit j.val
def advance (x : Recipe) := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shiftedAdvance (word x) (moves x)
def cut (x : Recipe) (j : S) := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.ownerPrefix (word x) j.val + word x j

/-- Resolve the two virtual vertices in the reference coordinates. -/
def displacedOwner (x : Recipe) (j : S) : Fin 16 := (cut x j + (moves x j).toNat : Nat)
def displacedShell (x : Recipe) (j : S) : S := if moves x j then j else j+1
def ownerOf (x : Recipe) (i : Fin 16) : S :=
  match (List.finRange 11).find? (fun j => x.movable.testBit j.val && decide (cut x j = i.val)) with
  | some j => displacedShell x j
  | none => support (word x) i

def originalSite (x : Recipe) : Site → Site := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldSite (advance x) x.reverse x.start

/-- The first sixteen triples are SOO faces in reference owner order. The
remaining eleven are SSO faces in reference shell order. -/
abbrev Triple := Site × Site × Site

def orderedTriple (x : Recipe) (f : Fin 27) : Triple :=
  let original := originalSite x
  if h : f.val < 16 then
    let i : Fin 16 := ⟨f.val,h⟩
    (original (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite i),original (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (i+1)),original (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (ownerOf x i)))
  else
    let j : S := ⟨f.val-16,by omega⟩
    (original (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j),original (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (displacedOwner x j)),original (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (j+1)))

def originalTriple (x : Recipe) (f : Fin 27) : Finset Site :=
  Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row (orderedTriple x f)

def correctedTriple (x : Recipe) (f : Fin 27) : Triple :=
  let (a,b,c) := orderedTriple x f
  if x.reverse then (a,c,b) else (a,b,c)

def canonicalTriple (x : Recipe) (i : Id) (f : Fin 27) : Triple :=
  if h : f.val < 16 then
    ownerTriangle (g i) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.offset (advance x) x.reverse x.start) x.reverse ⟨f.val,h⟩)
  else
    let j : S := ⟨f.val-16,by omega⟩
    shellTriangle (g i) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell x.reverse x.start (if x.reverse then j+1 else j))

def turn (t : Triple) : Triple := (t.2.1,t.2.2,t.1)
def Cyclic (u v : Triple) : Prop := u = v ∨ u = turn v ∨ u = turn (turn v)
instance (u v : Triple) : Decidable (Cyclic u v) := by unfold Cyclic; infer_instance

noncomputable def doubleArea (z : Site → Point) (t : Triple) : ℝ :=
  Geometry.Rod.orient (z t.1) (z t.2.1) (z t.2.2)

theorem area_of_cyclic (z : Site → Point) (u v : Triple) (cyc : Cyclic u v) :
    doubleArea z u = doubleArea z v := by
  have one (t : Triple) : doubleArea z t = doubleArea z (turn t) :=
    Geometry.Rod.orient_cyclic _ _ _
  rcases cyc with e | e | e
  · rw [e]
  · exact (congrArg (doubleArea z) e).trans (one v).symm
  · exact (congrArg (doubleArea z) e).trans ((one v).trans (one (turn v))).symm

def addresses (x : Recipe) (i : Id) : Array (Fin 27) :=
  let faces := (table (g i)).map Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row
  Array.ofFn fun f : Fin 27 =>
    let sought := originalTriple x f
    ((List.finRange 27).find? fun t => decide (faces.get t = sought)).getD 0

def Good (x : Recipe) (i : Id) : Prop :=
  let a := addresses x i
  let faces := (table (g i)).map Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row
  (∀ j, g i j = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (advance x) x.reverse x.start j) ∧
  (∀ j : S, moves x j = true → x.movable.testBit j.val = true) ∧
  (∀ f : Fin 27, originalTriple x f = faces.get (a.getD f.val 0)) ∧
  (List.ofFn (fun f : Fin 27 => a.getD f.val 0)).Nodup ∧
  ∀ f, Cyclic (correctedTriple x f) (canonicalTriple x i f)

instance (x : Recipe) (i : Id) : Decidable (Good x i) := by unfold Good; infer_instance

/-- Prices may use either auxiliary coordinate at a movable interface. One
of the two choices of deviations vanishes identically in its realized pose. -/
theorem zero_products (x : Recipe) (j : S) (q : Fin 16 → Point) (s : S → Point)
    (left right : Bool) :
    let i : Fin 16 := (cut x j : Nat)
    let y := q (displacedOwner x j)
    let z := s (displacedShell x j)
    let p := if left then vsub z (s (j+1)) else vsub y (q i)
    let t := if right then vsub z (s j) else vsub y (q (i+1))
    dot p t = 0 ∧ cross p t = 0 := by
  cases f : moves x j <;> cases left <;> cases right <;>
    simp [displacedOwner, displacedShell, f, vsub, dot, cross, Nat.cast_add]

variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S → Fin n} {hb : (positiveOwners d).card = 16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}

/-- Every shifted face is witnessed by an actual original face at the same
placement, and its three rods have the same squared length. -/
def Paid (x : Recipe) (i : Id) (Z : Placed W (g i) b a) : Prop :=
  Function.Bijective (fun f : Fin 27 => (addresses x i).getD f.val 0) ∧
  (∀ f, doubleArea (Z.z ∘ center) (correctedTriple x f) =
    doubleArea (Z.z ∘ center) (canonicalTriple x i f)) ∧
  ∀ f : Fin 27, let t := (addresses x i).getD f.val 0
    (originalTriple x f).image (sourceLabel W (g i) b a) ∈ D.labels.1 ∧
    (∀ k ∈ originalTriple x f, sqDist (Z.z (center k)) (Z.z (face t)) ≤ r^2) ∧
    ∀ k ∈ originalTriple x f, ∀ l ∈ originalTriple x f,
      sqDist (Z.z (center k)) (Z.z (face t)) = sqDist (Z.z (center l)) (Z.z (face t))

theorem paid (x : Recipe) (i : Id) (Z : Placed W (g i) b a) (ok : Good x i) : Paid x i Z := by
  have inj := List.nodup_ofFn.mp ok.2.2.2.1
  refine ⟨⟨inj, Finite.injective_iff_surjective.mp inj⟩, fun f =>
    area_of_cyclic _ _ _ (ok.2.2.2.2 f), ?_⟩
  intro f
  let t := (addresses x i).getD f.val 0
  have matchFace : originalTriple x f = Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table (g i)).get t) := by
    simpa [t, Vector.get] using ok.2.2.1 f
  dsimp only
  rw [matchFace]
  exact ⟨Z.actual t, Z.faceCost t, Z.equalFace t⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted
