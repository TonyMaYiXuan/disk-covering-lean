module

public import DiskCovering.N29.Lower.Residual.Nine.EarWord
public import DiskCovering.N29.Lower.Residual.Nine.EarFirstPrice
meta import DiskCovering.N29.Lower.Residual.Nine.EarWord
meta import DiskCovering.N29.Lower.Residual.Nine.EarFirstPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.First
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (Frame)
open Bridge.Receiver.BridgeLeaf (Slot ownerAt prevOwner)
open DiskCovering.N29.Lower.Residual.Receiver (outer shell)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows
open Fin.NatCast
open scoped BigOperators Classical
noncomputable section

def shiftedWord (a : OwnerAction) (k : Slot) := word.get (inverse a k)
def starts (a : OwnerAction) := Finset.univ.filter (fun i : Slot => shiftedWord a (B17.K11.Classification.SeventeenEleven.Ear.tip i)=0)
def token (a : OwnerAction) (v : Fin 9) (f : Bool) (i : Slot) (h : ℕ) :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.edgeAt v f (cursor (shiftedWord a) i.val+h)
def supplier (a : OwnerAction) (v : Fin 9) (f : Bool) (j : Fin 9) : Slot :=
  ((List.finRange 17).find? (fun i => (List.range (shiftedWord a i-1)).any (fun h => token a v f i h==j))).getD 0
def model (a : OwnerAction) (v : Fin 9) (f : Bool) : Frame :=
  ⟨fun k => vertexAt v f (cursor (shiftedWord a) (k.val+1)),supplier a v f⟩
def shellStart (a : OwnerAction) (v : Fin 9) (f : Bool) : Fin 9 :=
  vertexAt v f (cursor (shiftedWord a) (a.2.val+(if a.1 then 1 else 0)))
def siteMap (a : OwnerAction) (v : Fin 9) (f : Bool) (k : Center) : Bridge.Receiver.BridgeLeaf.Window.Site :=
  if h : k.val<9 then Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (vertexAt (shellStart a v f) (Bool.xor a.1 f) k.val))
  else Bridge.Receiver.BridgeLeaf.Window.outer (own a ⟨k.val-9,by omega⟩)
def rawFace (j : Face) : Finset Center :=
  let t := table.get j
  {t.1,t.2.1,t.2.2}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem source_tables : ∀ a : OwnerAction,∀ v f,
    (∀ j : Fin 9,∃ h : Fin 2,h.val<shiftedWord a (supplier a v f j)-1 ∧ token a v f (supplier a v f j) h.val=j) ∧
    (∀ j,(rawFace j).image (siteMap a v f)∈Finset.univ.image (actualRows (starts a) (model a v f))) := by native_decide

private theorem frames {T B : Frame} (e : T.side=B.side) (h : T.support=B.support) : T=B := by cases T;cases B;congr
private def place (q : Slot→Point) (c : Center→Point) (w : Face→Point) (v : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Node) : Point :=
  if h : v.val<17 then q ⟨v.val,h⟩ else if h' : v.val<43 then c ⟨v.val-17,by omega⟩ else w ⟨v.val-43,by omega⟩

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9}

theorem realization (B : Placed D Q hb P hs) (a : OwnerAction) (eq : B.word=shiftedWord a) :
    (∀ j : Face,((rawFace j).image (siteMap a B.origin B.flip)).image B.physical.l∈D.labels.1) := by
  let v := B.origin
  let f := B.flip
  have tested := source_tables a v f
  have real : B.frame=model a v f := by
    apply frames
    · funext i;have x := B.end_index i;rw [eq] at x;exact x
    · funext j
      obtain ⟨h,lt,key⟩ := tested.1 j
      have x := B.run_edges (supplier a v f j) h.val (eq.symm ▸ lt)
      rw [eq] at x;change B.frame.support (token a v f (supplier a v f j) h.val)=_ at x
      rw [key] at x;exact x
  have ear : B17.K11.Classification.SeventeenEleven.Ear.origins D hb=starts a := by
    ext i;simp only [starts,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [←eq,B.tips,dropped]
    simp only [(by decide : ∀ k : Slot,prevOwner (B17.K11.Classification.SeventeenEleven.Ear.tip k)=k) i]
  intro j;apply B.physical.faces
  rw [ear,real];exact tested.2 j

theorem excludes (B : Placed D Q hb P hs) (a : OwnerAction) (id : B.word=shiftedWord a)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  let old := siteMap a B.origin B.flip
  let label := B.physical.l∘old
  let q := fun i : Slot => switchPoint D.turns (finCongr hb.symm (a.2+DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.hand a.1 i))
  let c := fun k : Center => d (label k)
  have hand := shifted hb D.arcs a.2
  obtain ⟨g,hord⟩ := hand
  obtain ⟨G,ord⟩ := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.ordering a.1 _ g hord
  have faces (j : Face) : (rawFace j).image label∈D.labels.1 := by
    simpa only [label,Finset.image_image] using realization B a id j
  choose W legs using fun j : Face => face_data (A:=D) hc (faces j)
  let z := place q c W
  have atQ (i : Slot) : z (qNode i)=q i := by
    dsimp only [z,place,qNode]
    rw [dite_eq_left i.isLt]
  have atC (i : Center) : z (center i)=c i := by
    dsimp only [z,place,center]
    rw [dite_eq_right (show ¬17+i.val<17 by omega),dite_eq_left (show 17+i.val<43 by omega)]
    exact congrArg c (Fin.ext (by change 17+i.val-17=i.val; omega))
  have atW (j : Face) : z (witness j)=W j := by
    dsimp only [z,place,witness]
    rw [dite_eq_right (show ¬43+j.val<17 by omega),dite_eq_right (show ¬43+j.val<43 by omega)]
    exact congrArg W (Fin.ext (by change 43+j.val-43=j.val; omega))
  have owner (i : Slot) : label (originalOwner i)=ownerAt D hb (own a i) := by
    change B.physical.l (siteMap a B.origin B.flip (originalOwner i))=_
    rw [(by decide : ∀ a v f i,siteMap a v f (originalOwner i)=Bridge.Receiver.BridgeLeaf.Window.outer (own a i)) a B.origin B.flip i]
    exact B.physical.rim _
  let Z := fun k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Node => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient a.1 (z k)
  have ordered : OrderedAnchors (fun i => Z (qNode i)) G := by simpa only [Z,atQ,q] using ord
  apply impossible ordered _ hc.1 hu
  intro edgeId
  change sqDist (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient _ _) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient _ _)≤_
  rw [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient];unfold edge
  split_ifs with small
  · let j : Face := ⟨edgeId.val/3,by omega⟩
    let t : Fin 3 := ((edgeId.val:ℕ):Fin 3)
    rw [atC,atW];apply (legs j).2.1
    apply Finset.mem_image_of_mem
    change faceSite table j t∈rawFace j
    have member (k : Fin 3) : faceSite table j k∈rawFace j := by
      fin_cases k <;> simp [faceSite,rawFace]
    exact member t
  · rw [atC,atQ]
    let i := handover edgeId
    let u := a.2+DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.hand a.1 i
    have pos := D.arcs.closed_arcs.switch_incidence hc (finCongr hb.symm u)
    rw [Bridge.Receiver.BridgeLeaf.Window.castNext hb.symm] at pos
    obtain ⟨_,equal,bnd⟩ := pos
    have pairs := (by decide : ∀ a : OwnerAction,∀ i : Slot,∀ j∈({i,i+1}:Finset Slot),
      own a j=a.2+DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.hand a.1 i ∨ own a j=Bridge.Receiver.BridgeLeaf.Window.next17 (a.2+DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.hand a.1 i)) a i (nearOwner edgeId)
      (by by_cases t : (edgeId.val-78)%2=0 <;> simp [nearOwner,t,i])
    change sqDist (d (label (originalOwner (nearOwner edgeId)))) (q i)≤_
    rw [owner,sqDist_swap];rcases pairs with h|h
    · rw [h];exact bnd
    · rw [h];exact equal ▸ bnd

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.First
