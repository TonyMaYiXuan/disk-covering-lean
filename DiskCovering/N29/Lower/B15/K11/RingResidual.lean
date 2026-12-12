module

public import DiskCovering.N29.Lower.B15.K11.CorePortPhysical
public import DiskCovering.N29.Lower.B15.K11.ResponseExit
public import DiskCovering.N29.Lower.B15.K11.RingGate
public import DiskCovering.N29.Lower.B15.K11.MarkedOrbits
meta import DiskCovering.N29.Lower.B15.K11.CorePortPhysical
meta import DiskCovering.N29.Lower.B15.K11.ResponseExit
meta import DiskCovering.N29.Lower.B15.K11.RingGate
meta import DiskCovering.N29.Lower.B15.K11.MarkedOrbits

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners switchPoint)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Frame O Reading count ownerAt slot total)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full side)
open Geometry.Rod (orient)
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def PortBounds {g : S→ℕ} (D : PhysicalDiagram d mark r) (U : Placement g r) : Prop :=
  ∀ (g : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Group) (id : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Disk) (k : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Key), DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.rowAt g id = some k →
    ∀ (label : Fin 14 → Fin n) (τ : Point → Point),
    (∀ x y,sqDist (τ x) (τ y)=sqDist x y) →
    (∀ i : S,U.center (inside i)=τ (d (label (i.castAdd 3)))) →
    (∀ j : Fin 15,∃ f∈D.labels.1,∀ e : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Rod,e.val/3=j.val → label (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.labelAt k e)∈f) →
    DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.original k=id ∧ (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.band k).val=(DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.groupBand g).toNat ∧
    DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.raw (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.band k) (U.center∘inside)≤(DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.den (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.band k):ℝ)*r^2

theorem port_bounds (D : PhysicalDiagram d mark r) {g : S→ℕ} (U : Placement g r) (M : CappedMinimum 29 n r d) :
    PortBounds D U := fun _ _ _ found label τ isom same cells => DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.from_address found M label (U.center∘inside) τ isom same cells

def endOwner (g : S→ℕ) (j : S) : O := ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt g j.val+g j:ℕ):O)
structure RawSites {hb : (positiveOwners d).card=15} (A : Full D Q v o)
    (g : S→ℕ) (s : O) (c : S→Fin m) : Prop where
  third : ∀ j (t : ℕ),t<g j → A.third (slot hb (s+((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt g j.val+t:ℕ):O)))=v (c j)
  exterior : ∀ j,({v (c j),v (c (j+1)),ownerAt D hb (s+endOwner g j)} : Finset (Fin n))∈D.labels.1

theorem raw_original {v o : S→Fin n} {hb : (positiveOwners d).card=15} {A : Full D Q v o}
    {T : Frame 11} (R : Reading A hb T) (P : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Course T) :
    RawSites (hb:=hb) A (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P) P.start (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.site P) := by
  let C:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.cursor P.localSteps P.start
  constructor
  · intro j t h
    let i : O := ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P) j.val+t:ℕ):O)
    have eq : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P) j.val=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.before C j.val :=
      DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.prefix_sum P j.isLt.le
    have c := DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.sector C (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.monotone P.localSteps P.start) (j:=j.val) (t:=t) h
    have lt : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.before C j.val+t<DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.before C (j.val+1) := by
      rw [DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.before_step]
      change t<DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.histogram C j.val at h
      omega
    have upper : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.before C (j.val+1)≤15 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have val : i.val=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.before C j.val+t := by
      change (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P) j.val+t)%15=_
      rw [eq,Nat.mod_eq_of_lt (lt.trans_le upper)]
    rw [R.address.rim];apply congrArg v
    change T.side (P.start+i)=_
    rw [P.sides];change DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.point _ _ (C i.val)=_;rw [val,c];rfl
  · intro j
    let e:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.edge (T.side P.start) P.flip j.val
    have atEdge : T.port e=P.start+endOwner (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P) j := by
      rw [P.switches,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.before_step,←DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.prefix_sum P j.isLt.le];rfl
    have eq := congrArg (Finset.image v) (P.pairs j)
    simp only [Finset.image_insert,Finset.image_singleton] at eq
    change ({v e,v (e+1)}:Finset (Fin n))={v (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.site P j),v (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.site P (j+1))} at eq
    have actual:=A.shellFaces e
    have nn : finRotate 11 e=e+1 := (by decide : ∀ i : S,finRotate 11 i=i+1) e
    have add (x y z : Fin n) : ({x,y,z}:Finset (Fin n))=insert z {x,y} := by ext k;simp;tauto
    change ({v e,v (finRotate 11 e),o e}:Finset (Fin n))∈D.labels.1 at actual
    rw [nn,R.address.shell e,atEdge,add (v e) (v (e+1)),eq,←add] at actual
    exact actual

/-- The actual shell, owners and handovers of an eleven-shell full annulus live on
one of the 197 original residual addresses. The witnesses retain the exact
owner rotation and the same physical reflection on all points. -/
def Residual {hb : (positiveOwners d).card=15} (A : Full D Q v o) (T : Frame m) :=
  ∀ size : m=11, ∃ (g : S→ℕ) (idx : Id) (f : Bool) (a : S) (B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Drawn g r) (U : Placement (gAt idx) r)
    (s : O) (c : S→Fin m),
    price idx=(-1) ∧ (∀ j,g j=raw idx f a j) ∧
    RawSites (hb:=hb) A g s c ∧ zeroes (gAt idx)=count T 0 ∧
    (∃ (b : Bool) (t : S),∀ j,c j=finCongr size.symm (if b then t-j else t+j)) ∧
    Function.Bijective c ∧ (∀ j,B.inner j=d (v (c j))) ∧
    (∀ i,B.outer i=d (ownerAt D hb (s+i))) ∧ (∀ i,B.hand i=switchPoint D.turns (slot hb (s+i))) ∧
    U.center=(fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (coord B (oldSite idx f a j))) ∧
    U.anchor=(fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (B.hand (oldHand (offset idx f a) f i))) ∧
    PortBounds D U ∧ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Required idx.val U.anchor r ∧
    ∀ eq : idx = 425, let W : Placement (gAt 425) r := eq ▸ U
      ∀ (i : Fin 8) (z : Fin 3 → Point), DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425.MatchingCore W i z →
        ∃ V : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425.Placed (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425.source i) r,
          (∀ x, V.center x = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425.flip i) (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425.centerAt W z (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425.pullback (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425.flip i) x))) ∧
          (∀ j, V.anchor j = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425.flip i) (W.anchor (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425.hand (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425.flip i) j)))

set_option maxHeartbeats 800000 in
theorem original {A : Full D Q v o} {T : Frame m} {hb : (positiveOwners d).card=15}
    (R : Reading A hb T) (H : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A T) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) : Residual (hb:=hb) A T := by
  have hr:=M.covering.1
  intro size;subst m
  obtain ⟨_,P,B,shell,owner,hand,src⟩ := H
  let e := DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.spin (T.side P.start) P.flip
  have slot (j) : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P j = DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T (e j) :=
    (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.actual_lengths P j).trans (congrArg (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T) (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.spin_eq P j))
  have cap (j) : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P j ≤ 2 := (slot j).trans_le (R.caps _)
  have total : (∑ j,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P j) = 15 := by
    simp only [slot]; exact (e.sum_comp (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T)).trans R.exactSum
  have zeros : zeroes (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P) = count T 0 := by
    have p := e.sum_comp (fun j => if DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j=0 then (1:ℕ) else 0)
    change (∑ j : S,if DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T (e j)=0 then 1 else 0)=(∑ j : S,if DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j=0 then 1 else 0) at p
    simpa only [zeroes,count,slot,Finset.sum_boole,Nat.cast_id] using p
  obtain ⟨_,_,cls,pose⟩ := table_address (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P) cap total (zeros.trans_le (R.eleven rfl).1)
  let addr := (address (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P)).toNat
  let idx := index addr
  let f := decide (addr/11%2 ≠ 0)
  let a : S := (addr%11 : Nat)
  have g : ∀ j,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P j=raw idx f a j := by
    intro j
    by_cases dir : addr/11%2=0 <;> simpa [raw,idx,f,a,axis,dir,addr] using pose j
  have checks := Bool.and_eq_true_iff.mp (all_prices idx)
  obtain ⟨U,pv,pa⟩ := placement B idx f a (of_decide_eq_true checks.1) g
  rcases cls with rest|pos
  · have bij : Function.Bijective (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.site P) := by
      have eq := funext (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.spin_eq P)
      rw [eq];exact Equiv.bijective _
    have fixed : ∀ (id : Id) (rev : Bool) (u : S),zeroes (raw id rev u)=zeroes (gAt id) := by native_decide
    have eq0 : zeroes (gAt idx)=count T 0 := by rw [←fixed idx f a,←funext g];exact zeros
    have axis : ∀ j,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.site P j=(if P.flip then T.side P.start-j else T.side P.start+j) := fun j=>DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.spin_eq P j
    refine ⟨DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P,idx,f,a,B,U,P.start,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.site P,rest,g,raw_original R P,eq0,⟨P.flip,T.side P.start,axis⟩,bij,shell,owner,hand,pv,pa,port_bounds D U M,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.on_original idx.val U.order hr hu,?_⟩
    intro eq
    dsimp only
    intro i z core
    let W : Placement (gAt 425) r := eq ▸ U
    have h : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425.MatchingCore W i z := core
    exact DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Exception425.from_ring W i z h
  · have p : 0≤price idx := pos
    exact (exclude U idx rfl (by simpa only [ite_eq_left p] using checks.2) hr hu).elim
end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings
