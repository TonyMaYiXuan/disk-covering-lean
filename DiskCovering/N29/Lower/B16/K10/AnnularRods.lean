module

public import DiskCovering.N29.Lower.B16.K10.OuterDispatch
public import DiskCovering.N29.Lower.B16.ShiftWinding
public import DiskCovering.Geometry.Circle.CircleSampleCount
meta import DiskCovering.N29.Lower.B16.K10.OuterDispatch
meta import DiskCovering.N29.Lower.B16.ShiftWinding

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
open Geometry.Basic (length sqNorm)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open scoped BigOperators Fin.NatCast

abbrev Shell := Fin 10
abbrev Hand := Fin 16
abbrev Site := Fin 26
abbrev Face := Fin 26

def owner (j : Hand) : Node := ⟨16+j.val,by omega⟩
def shell (j : Shell) : Node := ⟨32+j.val,by omega⟩
def face (j : Face) : Node := ⟨42+j.val,by omega⟩
def node (v : Site) : Node :=
  if h : v.val < 10 then shell ⟨v.val,h⟩ else owner ⟨v.val-10,by omega⟩

def faces (word : List Nat) : Array (Finset Site) :=
  let run := fun j : Shell => word.getD j.val 0
  let outer := (List.finRange 10).flatMap fun j =>
    (List.range (run j)).map fun t => DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerRow run j t
  let inner := (List.finRange 10).filterMap fun j =>
    if j.val < word.length then some (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellRow run j) else none
  (outer ++ inner).toArray

def stamp (g : Shell → Nat) (sh : Shell → Shell) (o : Hand) (b : Bool) (word : List Nat) : Prop :=
  ∀ j : Face, j.val < (faces word).size →
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Owns g (((faces word).getD j.val ∅).image (fun t =>
      if h : t.val < 10 then DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (sh ⟨t.val,h⟩)
      else DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner o b ⟨t.val-10,by omega⟩)))
instance (g sh o b word) : Decidable (stamp g sh o b word) := by unfold stamp; infer_instance

def fromSite (sh : Shell → Shell) (o : Hand) (b : Bool) (v : Site) : Site :=
  if h : v.val < 10 then DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (sh ⟨v.val,h⟩)
  else DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner o b ⟨v.val-10,by omega⟩)

def unitLeg (s : Leg) (u v : Node) := s.a = u ∧ s.b = v ∧ s.costSq = 1
def coveredLeg (word : List Nat) (s : Leg) : Prop :=
  (∃ i : Hand, unitLeg s (anchor i) (owner i) ∨ unitLeg s (anchor i) (owner (i+1))) ∨
  (∃ j : Face, j.val < (faces word).size ∧ ∃ i ∈ (faces word).getD j.val ∅,
    unitLeg s (face j) (node i)) ∨
  (∃ j : Shell, s.a = shell j ∧ s.b = shell (j+1) ∧ s.costSq = 4)
instance (s : Leg) (u v : Node) : Decidable (unitLeg s u v) := by unfold unitLeg; infer_instance
instance (word : List Nat) (s : Leg) : Decidable (coveredLeg word s) := by unfold coveredLeg; infer_instance

/-- A source row which charges a common annulus contains just the two contacts
at each anchor, original triangle circumradii and omitted shell diameters. -/
def rodsOK (row : Row) := row.legs.all (fun s => decide (coveredLeg row.word s))

def pose (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a j : Shell) := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell f a (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.position x j.val)
def flip (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) := Bool.xor x.flip f
def shift (g : Shell → Nat) (start : Shell) (b : Bool) : Hand :=
  ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g start.val + (if b then g start else 0) : Nat) : Hand)

def sector (word : List Nat) (i : Hand) : Shell :=
  ((List.finRange 10).find? (fun j => decide (i.val < (word.take (j.val+1)).sum))).getD 0

def indexedApices (g : Shell → Nat) (sh : Shell → Shell) (b : Bool) (o : Hand) (word : List Nat) : Prop :=
  ∀ j : Hand, j.val < word.sum →
    let s := sh (sector word j)
    ∃ t : Fin 4, t.val < g s ∧ ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g s.val+t.val:Nat):Hand) = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand o b j

instance (g sh b o word) : Decidable (indexedApices g sh b o word) := by unfold indexedApices; infer_instance

def chartOK (g : Shell → Nat) (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a : Shell) (word : List Nat) : Bool :=
  let sh := pose x f a
  let b := flip x f
  let o := shift g (sh 0) b
  decide (stamp g sh o b word ∧ (∀ j, sh (j+1) = (if b then sh j-1 else sh j+1)) ∧ indexedApices g sh b o word)

def test (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) : Bool :=
  match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => true
  | some x => match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none => false
    | some row => if row.kind < 2 then
      rodsOK row && decide (∀ (f : Bool) (a : Shell),
        chartOK (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a) x f a row.word = true)
      else true

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem charts : ∀ i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id, test i = true := by native_decide

noncomputable section

def points (hands : Hand → Point) (own : Hand → Point) (rim : Shell → Point) (wit : Face → Point) (i : Node) : Point :=
  if h : i.val < 16 then hands ⟨i.val,h⟩
  else if h : i.val < 32 then own ⟨i.val-16,by omega⟩
  else if h : i.val < 42 then rim ⟨i.val-32,by omega⟩
  else if h : i.val < 68 then wit ⟨i.val-42,by omega⟩
  else (0,0)

structure Measured (row : Row) (r : ℝ) where
  z : Node → Point
  rods : ∀ s ∈ row.legs, sqDist (z s.a) (z s.b) ≤ (s.costSq:ℝ)*r^2
  units : ∀ i : Hand, sqNorm (z (anchor i)) = 1
  winding : DiskCovering.N29.Lower.B16.Classification.SixteenWind.form (z ∘ anchor) ≤ 0

structure Frame {g : Shell → Nat} {r : ℝ} (C : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (row : Row)
    (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a : Shell) extends Measured row r where
  apexAddress : indexedApices g (pose x f a) (flip x f) (shift g (pose x f a 0) (flip x f)) row.word
  handAt : ∀ j, z (anchor j) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (C.hand (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand (shift g (pose x f a 0) (flip x f)) (flip x f) j))
  ownerAt : ∀ j, z (owner j) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (C.outer (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner (shift g (pose x f a 0) (flip x f)) (flip x f) j))
  shellAt : ∀ j, z (shell j) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (C.inner (pose x f a j))

theorem realize {g : Shell → Nat} {r : ℝ} (C : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (row : Row)
    (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a : Shell) (ok : rodsOK row = true)
    (chart : chartOK g x f a row.word = true) : Nonempty (Frame C row x f a) := by
  classical
  let sh := pose x f a
  let b := flip x f
  let o := shift g (sh 0) b
  let F := faces row.word
  have h : stamp g sh o b row.word ∧ (∀ j,sh (j+1) = (if b then sh j-1 else sh j+1)) ∧ indexedApices g sh b o row.word :=
    of_decide_eq_true chart
  have one (t : Face) : ∃ p : Point, t.val < F.size →
      ∀ i ∈ F.getD t.val ∅, sqDist (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.location C (fromSite sh o b i)) p ≤ r^2 := by
    by_cases used : t.val < F.size
    · obtain ⟨w,hw⟩ := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.actual_row C (h.1 t used)
      exact ⟨w,fun _ i hi => hw _ (Finset.mem_image_of_mem _ hi)⟩
    · exact ⟨(0,0),fun ht => (used ht).elim⟩
  choose witness paid using one
  let hands := fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (C.hand (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand o b i))
  let own := fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (C.outer (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner o b i))
  let rim := fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (C.inner (sh j))
  let z := points hands own rim (fun t => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (witness t))
  have zh (i : Hand) : z (anchor i) = hands i := by simp [z,points,anchor,i.isLt]
  have zo (i : Hand) : z (owner i) = own i := by simp [z,points,owner,show 16+i.val<32 by omega]
  have zs (j : Shell) : z (shell j) = rim j := by
    simp [z,points,shell,show ¬32+j.val<16 by omega,show ¬32+j.val<32 by omega,show 32+j.val<42 by omega]
  have zf (j : Face) : z (face j) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (witness j) := by
    simp [z,points,face,show ¬42+j.val<16 by omega,show ¬42+j.val<32 by omega,
      show ¬42+j.val<42 by omega,show 42+j.val<68 by omega]
  have zn (i : Site) : z (node i) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.location C (fromSite sh o b i)) := by
    by_cases hi : i.val < 10
    · simp [node,fromSite,hi,zs,rim]
    · simp [node,fromSite,hi,zo,own]
  obtain ⟨angle,ordered⟩ := Leaf.Classification.SixteenLeaf.Trace.RunBook.ordering b _ _ (Leaf.Classification.SixteenLeaf.Trace.RunBook.shift C.ordered o)
  have order : K9.Classification.SixteenNinePlain.Ordered (z ∘ anchor) angle := by
    simpa only [Function.comp_def,zh,hands,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand] using ordered
  refine ⟨⟨⟨z,?_,order.unit_length,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.ordered_wind order⟩,h.2.2,zh,zo,zs⟩⟩
  intro s mem
  have spec : coveredLeg row.word s := of_decide_eq_true (List.all_eq_true.mp ok s mem)
  rcases spec with ⟨i,hs⟩ | ⟨t,lt,i,hi,hs⟩ | ⟨j,ha,hb,hc⟩
  · have pair : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner o b i=(if b then DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand o b i+1 else DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand o b i) ∧
        DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner o b (i+1)=(if b then DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand o b i else DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand o b i+1) := by
      cases b
      · simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand,Leaf.Classification.SixteenLeaf.Trace.RunBook.turnHand,add_assoc]
      · constructor <;> simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand,Leaf.Classification.SixteenLeaf.Trace.RunBook.turnHand] <;> abel
    have seam := C.seam (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldHand o b i)
    rcases hs with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;>
      rw [ha,hb,hc,zh,zo] <;> simp only [hands,own,dist_orient,Rat.cast_one,one_mul] <;> rw [sqDist_swap]
    · rw [pair.1];split <;> first | exact seam.1 | exact seam.2
    · rw [pair.2];split <;> first | exact seam.1 | exact seam.2
  · rcases hs with ⟨ha,hb,hc⟩
    rw [ha,hb,hc,zf,zn,dist_orient,sqDist_swap]
    simpa using paid t lt i hi
  · rw [ha,hb,hc,zs,zs]
    simp only [rim,dist_orient,Rat.cast_ofNat]
    have edge (p : Shell) : sqDist (C.inner p) (C.inner (p+1)) ≤ 4*r^2 := by
      obtain ⟨w,hw⟩ := C.shell p
      exact Geometry.Circle.CircleSampleCount.same_disk_distance ((sqDist_swap _ _).trans_le (hw _ (by simp)))
        ((sqDist_swap _ _).trans_le (hw _ (by simp)))
    rw [h.2.1 j];cases b
    · exact edge _
    · simpa only [ite_true,sub_add_cancel,sqDist_swap (C.inner (sh j-1)) (C.inner (sh j))] using edge (sh j-1)

/-- Select the original row and construct all of its priced physical rod
witnesses whenever its certificate uses the annulus alone. -/
theorem original {r : ℝ} {g : Shell → Nat} (C : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r)
    (active : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Active g rfl) :
    ∃ (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (row : Row), DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x = some row ∧ row.kind < 4 ∧
      (row.kind < 2 → Nonempty (Measured row r)) := by
  obtain ⟨⟨i,f,a⟩,live,measured⟩ := active
  have word : g = DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a := funext measured
  have route := DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.complete i
  rw [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.test,ite_eq_left live] at route
  cases he : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => simp [he] at route
  | some x =>
    cases hs : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none => simp [he,hs] at route
    | some row =>
      have read : row.kind < 4 ∧ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.prefixFits (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) x row := by
        simpa [he,hs] using route
      refine ⟨x,row,hs,read.1,?_⟩
      intro shallow
      have cert := charts i
      simp only [test,he,hs,ite_eq_left shallow, Bool.and_eq_true_iff, decide_eq_true_eq] at cert
      have actual : chartOK g x f a row.word = true := by rw [word]; exact cert.2 f a
      obtain ⟨z⟩ := realize C row x f a cert.1 actual
      exact ⟨z.toMeasured⟩

theorem reject_groups {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {row : Row} (fromBook : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x = some row)
    {r : ℝ} (hr : 0 ≤ r) (cap : r ≤ (Root.cap:ℝ)) (m : Measured row r)
    (groups : ∀ g ∈ row.groups.tail, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval m.z g.1.terms ≤ (g.1.cap:ℝ)*r^2) : False :=
  DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.reject_choice (c := ⟨0,[],0,x.block,x.slot⟩) fromBook hr cap ⟨m.rods,m.units,m.winding,groups⟩

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
