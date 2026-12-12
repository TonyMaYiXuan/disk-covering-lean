module

public import DiskCovering.N29.Lower.B15.K11.Wallet
public import DiskCovering.N29.Lower.B15.K11.RingGeometry
public import DiskCovering.N29.Lower.B15.K11.EarAdvance
public import DiskCovering.N29.Lower.B15.Bridge.SourceCharge
meta import DiskCovering.N29.Lower.B15.K11.Wallet
meta import DiskCovering.N29.Lower.B15.K11.RingGeometry
meta import DiskCovering.N29.Lower.B15.K11.EarAdvance

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Witness
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O ownerAt slot slot_next)
open Geometry.Rod (orient)
open Geometry.Basic (length sqNorm vadd vsub)
open Geometry.Circle (mirror)
open Responses.Wallet (Crown sector innerArea outerArea)
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle Edge rim cancel nodes boundary integral polygon cancel_sum triangle_bill boundary_value)
open Residual.Twelve.Receiver.BridgeLeaf
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.Basic.VectorAngle
open Fin.NatCast
open scoped BigOperators Classical

def annulus (g : S→Nat) : List (Triangle 26) := (List.finRange 11).flatMap fun j=>
  ((List.range (g j)).map fun t=>let i:O:=((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt g j.val+t:Nat):O)
    (inside j,outside i,outside (i+1)))++[(inside (j+1),inside j,outside (endOwner g j))]
def fromEdge (f : Bool) (a j : S) := if f then oldShell f a (j+1) else oldShell f a j
set_option maxHeartbeats 0 in
theorem chain : ∀idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id,let ts:=annulus (gAt idx)
    ts.length=26 ∧ (∀ t∈ts,nodes t∈centers (gAt idx)) ∧
      cancel (ts.flatMap boundary++rim inside false++rim outside true) []=[] := by native_decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem positions : ∀(idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) (f : Bool) (a : S),
    (∀ i : O,let h:=oldShell f a (sector idx i);∃ k : Fin 3,k.val<raw idx f a h ∧
      ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt (raw idx f a) h.val+k.val:Nat):O)=oldHand (offset idx f a) f i) ∧
    (∀j : S,({fromEdge f a j,fromEdge f a j+1}:Finset S)={oldShell f a j,oldShell f a (j+1)} ∧
       (gAt idx (j+1)=0→endOwner (raw idx f a) (fromEdge f a j)=endOwner (raw idx f a) (fromEdge f a (j+1)))) := by native_decide

noncomputable section
variable {n m : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=15}
theorem strip_bound {idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id} (U : Placement (gAt idx) r) :
    outerArea U-innerArea U≤(Responses.Wallet.strip:ℝ)*r^2 := by
  obtain ⟨len,faces,cl⟩:=chain idx
  let ts:=annulus (gAt idx)
  have pay:=triangle_bill U.center ts (fun f h=>U.face _ (faces f h))
  have id:=cancel_sum U.center (ts.flatMap boundary++rim inside false++rim outside true) []
  rw [show cancel (ts.flatMap boundary++rim inside false++rim outside true) []=[] from cl] at id
  have add (l k : List (Edge 26)) : integral U.center (l++k)=integral U.center l+integral U.center k := by simp [integral]
  simp only [add,boundary_value,Bool.false_eq_true,ite_true,ite_false,show integral U.center []=0 from rfl,add_zero] at id
  rw [show ts.length=26 from len] at pay
  have num : (26:ℝ)*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)≤(Responses.Wallet.strip:ℝ) := by norm_num [Responses.Wallet.strip,Responses.Wallet.full,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  have upper:=mul_le_mul_of_nonneg_right num (sq_nonneg r)
  change polygon (U.center∘outside)-polygon (U.center∘inside)≤_
  norm_num only [Nat.cast_ofNat] at pay;linarith only [pay,id,upper]

private theorem turns (f : Bool) (s : O) (z : O→Point) :
    (∑i,angle (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (if f then s-i else s+i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (if f then s-(i+1) else s+(i+1)))))=
    ∑i,angle (z i) (z (i+1)) := by
  let j:=fun i : O=>if f then s-i-1 else s+i
  let e:=Equiv.ofBijective j ((by decide : ∀(s : O) (f : Bool),Function.Bijective (fun i : O=>if f then s-i-1 else s+i)) s f)
  have edgeAngle (i : O) : angle (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (if f then s-i else s+i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (if f then s-(i+1) else s+(i+1))))=angle (z (e i)) (z (e i+1)) := by
    change _=angle (z (j i)) (z (j i+1));cases f
    · simp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,j,add_assoc]
    · have aa:s-(i+1)=s-i-1:=by abel
      have bb:s-i-1+1=s-i:=by abel
      change angle (Geometry.Basic.OrthogonalPhase.reflect (z (s-i))) (Geometry.Basic.OrthogonalPhase.reflect (z (s-(i+1))))=angle (z (s-i-1)) (z (s-i-1+1))
      rw [Geometry.Basic.OrthogonalPhase.reflect_angle,aa,bb,angle_symm]
  simp_rw [edgeAngle];exact e.sum_comp (fun i=>angle (z i) (z (i+1)))

theorem crown (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    {idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id} {g : S→Nat} (f : Bool) (a : S) (B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Drawn g r) (U : Placement (gAt idx) r)
    (s : O) (c : S→Fin m) (rawWord : ∀j,g j=raw idx f a j) (trueSites : RawSites (hb:=hb) A g s c)
    (inner : ∀j,B.inner j=d (v (c j))) (outer : ∀i,B.outer i=d (ownerAt D hb (s+i)))
    (hand : ∀i,B.hand i=switchPoint D.turns (slot hb (s+i)))
    (center : U.center=(fun j=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (coord B (oldSite idx f a j))))
    (anchor : U.anchor=(fun i=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (B.hand (oldHand (offset idx f a) f i))))
    (whole : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(Responses.Wallet.full:ℝ)*r^2)
    (funds : innerArea U≤15*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2) : Crown U := by
  let h:=offset idx f a
  let key:=fun i=>slot hb (s+oldHand h f i)
  have inCode:∀j : S,code (inside j)=.inl j:=by decide
  have outCode:∀i : O,code (outside i)=.inr i:=by decide
  have own (i : O) : U.center (outside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (ownerAt D hb (s+oldOwner h f i))) := by
    simp only [center,oldSite,outCode,Sum.elim_inr,coord,outer,h]
  have owners (i : O) : U.center (outside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (ownerAt D hb (if f then s+h-i else s+h+i))) := by
    rw [own];cases f <;> simp [oldOwner] <;> abel_nf
  refine ⟨funds,?_,strip_bound U,?_,?_⟩
  · rw [outerArea,show U.center∘outside=_ from funext owners]
    exact (Bridge.Classification.FifteenBridgeTrace.RunBook.Census.original_outer_area D hb (s+h) f).trans_le whole
  · simp_rw [owners]
    rw [turns f (s+h) (fun i=>d (ownerAt D hb i))]
    have base:=DiskCovering.N29.Lower.Classification.AnnularPrice.owner_turns D M (by omega)
    simp only [DiskCovering.N29.Lower.Classification.OriginalArea.p,Geometry.Basic.OrthogonalPhase.scale_angle
      (show 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q])] at base
    have reorder:=(slot hb).sum_comp (fun i=>angle (d (D.owner i)) (d (D.owner (cycleNext i))))
    simp only [slot,slot_next hb] at reorder
    change 2*Real.pi≤∑ i,angle (d (D.owner (finCongr hb.symm i))) (d (D.owner (finCongr hb.symm (i+1))))
    rw [reorder];exact base
  · intro i
    obtain ⟨t,lt,point⟩:=(positions idx f a).1 i
    rw [←funext rawWord] at lt point
    have sh:=trueSites.third (oldShell f a (sector idx i)) t.val lt
    rw [point] at sh
    have vx : U.center (inside (sector idx i))=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (A.third (key i))) := by
      simp only [center,oldSite,inCode,Sum.elim_inl,coord,inner,←sh];rfl
    have sw : U.anchor i=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (switchPoint D.turns (key i)) := by
      rw [anchor]
      exact congrArg (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f) (hand (oldHand h f i))
    have next : cycleNext (key i)=slot hb (s+(oldHand h f i+1)) := by
      change cycleNext (finCongr hb.symm (s+oldHand h f i))=finCongr hb.symm (s+(oldHand h f i+1))
      rw [slot_next hb,add_assoc]
    have ep : ∀(b : Bool) (s j : O), oldOwner s b j=(if b then oldHand s b j+1 else oldHand s b j) ∧
      oldOwner s b (j+1)=(if b then oldHand s b j else oldHand s b j+1) := by decide
    have left : U.center (outside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (D.owner (if f then cycleNext (key i) else key i))) := by
      rw [own,(ep f h i).1,next];cases f <;>rfl
    have right : U.center (outside (i+1))=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (D.owner (if f then key i else cycleNext (key i)))) := by
      rw [own,(ep f h i).2,next];cases f <;>rfl
    have aff (p z u w : Point) : DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f p) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f z) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f u) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f w)=DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine p z u w := by
      cases f
      · rfl
      · dsimp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,vsub,vadd,sqNorm]
        ring
    have comm (p z u w : Point) : DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine p z u w=DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine p z w u:=by dsimp [DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,vsub,vadd,sqNorm];ring
    have pay:=DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.original M coarse (by omega) A Y (key i)
    rw [sw,vx,left,right,aff,dist_orient]
    cases dir:f
    · exact pay
    · simp only [ite_true];rw [comm,←(Y.anchor (key i)).2.1];exact pay

theorem zero_ear (A : Full D Q v o) (auto : Autonomous d mark r D.labels Q)
    {idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id} {g : S→Nat} (f : Bool) (a : S) (s : O) (c : S→Fin m) (bij : Function.Bijective c)
    (rawWord : ∀j,g j=raw idx f a j) (trueSites : RawSites (hb:=hb) A g s c)
    (j : S) (zero : gAt idx (j+1)=0) :
    ({v (c (oldShell f a j)),v (c (oldShell f a (j+1))),v (c (oldShell f a (j+2)))}:Finset (Fin n))∉D.labels.1 := by
  let x:=fun k=>v (c (oldShell f a k))
  let sup:=fun k=>ownerAt D hb (s+endOwner g (fromEdge f a k))
  have chart (i : S) : ({x i,x (i+1),sup i}:Finset (Fin n))∈D.labels.1 := by
    have base:=trueSites.exterior (fromEdge f a i)
    have sides:=congrArg (Finset.image (fun z=>v (c z))) ((positions idx f a).2 i).1
    simp only [Finset.image_insert,Finset.image_singleton] at sides
    have insert3 (u v w : Fin n) : ({u,v,w}:Finset (Fin n))=insert w {u,v}:=by ext;simp;tauto
    simpa only [x,sup,insert3,sides] using base
  have same : sup j=sup (j+1) := by simp only [sup,funext rawWord,((positions idx f a).2 j).2 zero]
  have labels : Function.Injective x :=
    A.labels.1.comp (bij.1.comp ((by decide : ∀(f : Bool) (a : S),Function.Injective (oldShell f a)) f a))
  have distinct : j≠j+1 ∧ j≠j+2 ∧ j+1≠j+2 := (by decide : ∀j : S,j≠j+1 ∧ j≠j+2 ∧ j+1≠j+2) j
  have away (i : S) : x i≠sup j := by
    have m:=A.labels.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ (c (oldShell f a i)))
    have owner : sup j∈positiveOwners d:=D.listed.2.1 ▸ Finset.mem_image_of_mem D.owner (Finset.mem_univ _)
    have inQ : x i∈Q := (Finset.mem_filter.mp m).1
    intro eq
    have inOwners : x i∈positiveOwners d :=
      Eq.mpr (congrArg (fun z : Fin n=>z∈positiveOwners d) eq) owner
    exact Finset.disjoint_left.mp auto.nonowners inQ inOwners
  intro ear
  have f0:=chart j
  have f1:({x (j+1),x (j+2),sup j}:Finset (Fin n))∈D.labels.1 := by
    simpa only [←same,show j+1+1=j+2 by abel] using chart (j+1)
  change ({x j,x (j+1),x (j+2)}:Finset (Fin n))∈D.labels.1 at ear
  obtain ⟨_,_,_,e,_,ha,_,faces,_⟩:=D.incidences.recurs 1 zero_lt_one
  have edge {u v : Fin n} {t : Finset (Fin n)} (real:t∈D.labels.1) (ne:u≠v) (hu:u∈t) (hv:v∈t) : VoronoiAdjacent e u v := by
    let F : VoronoiFace e:=⟨t,faces.symm ▸ real⟩
    exact ⟨ne,F.witness,F.witness_mem ha.normalized.no_three_collinear u hu,F.witness_mem ha.normalized.no_three_collinear v hv⟩
  exact Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent ha.normalized ha.privatePoints
    (edge ear (labels.ne distinct.1) (by simp) (by simp))
    (edge ear (labels.ne distinct.2.1) (by simp) (by simp))
    (edge f0 (away j) (by simp) (by simp))
    (edge ear (labels.ne distinct.2.2) (by simp) (by simp))
    (edge f0 (away (j+1)) (by simp) (by simp))
    (edge f1 (away (j+2)) (by simp) (by simp))
end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Witness
