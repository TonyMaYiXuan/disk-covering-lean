module

public import DiskCovering.N29.Lower.Residual.Twelve.IrregularCensus

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (length_nonneg length_sq sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00
open scoped BigOperators Classical Fin.NatCast
noncomputable section

abbrev Center := Fin 26
abbrev Face := Fin 26
abbrev Node := Fin 69
abbrev Rod := Fin 112
abbrev Triple := Center×Center×Center
abbrev Triangles := Vector Triple 26

def source (i : Center) : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.Site := if h : i.val<9 then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V ⟨i.val,h⟩ else DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O ⟨i.val-9,by omega⟩
def originalOwner (i : Slot) : Center := ⟨9+i.val,by omega⟩
def row (v : Triple) : Finset DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.Site := {source v.1,source v.2.1,source v.2.2}
def sorted (w : Slot→ℕ) : List Triple :=
  let F := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.graph w
  (List.finRange 26).flatMap fun a => (List.finRange 26).flatMap fun b =>
    if a<b then (List.finRange 26).filterMap fun c => if b<c ∧ row (a,b,c)∈F then some (a,b,c) else none
    else []
def table (w : Slot→ℕ) : Triangles :=
  let a := (sorted w).toArray
  Vector.ofFn (fun i => a.getD i.val (0,0,0))
def qNode (i : Slot) : Node := ⟨i.val,by omega⟩
def center (i : Center) : Node := ⟨17+i.val,by omega⟩
def witness (j : Face) : Node := ⟨43+j.val,by omega⟩
def faceSite (t : Triangles) (j : Face) (k : Fin 3) : Center :=
  let v := t.get j
  ![v.1,v.2.1,v.2.2] k
def handover (e : Rod) : Slot := (((e.val-78)/2:ℕ):Slot)
def nearOwner (e : Rod) : Slot := if (e.val-78)%2=0 then handover e else handover e+1
def edge (t : Triangles) (e : Rod) : Node×Node :=
  if h : e.val<78 then
    let j : Face := ⟨e.val/3,by omega⟩
    (center (faceSite t j ((e.val:ℕ):Fin 3)),witness j)
  else (center (originalOwner (nearOwner e)),qNode (handover e))
def charge (p : Slot×Slot) := (qNode p.1,qNode p.2)

private def rowPlacement (q : Slot→Point) (c : Center→Point) (w : Face→Point) (v : Node) :=
  if h : v.val<17 then q ⟨v.val,h⟩ else if h' : v.val<43 then c ⟨v.val-17,by omega⟩ else w ⟨v.val-43,by omega⟩

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

def qPoint (K : CanonicalAnnulus Y) (i : Slot) :=
  arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint K.action.1 K.action.2 i))
theorem ordered (K : CanonicalAnnulus Y) :
    ∃ G,OrderedAnchors (fun i => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 (qPoint K i)) G := by
  let a := K.action
  let q := fun i : Slot => switchPoint A.turns (finCongr hb.symm (a.2+i))
  obtain ⟨g,H⟩ := shifted hb A.arcs a.2
  obtain ⟨G,ord⟩ := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.ordering a.1 q g H
  have id (i : Slot) : q (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.hand a.1 i)=qPoint K i := by
    have turn := (by decide : ∀ a : OwnerAction,∀ i : Slot,
      Bridge.Receiver.BridgeLeaf.Window.next17 (a.2+DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.hand a.1 i)=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 i) a i
    dsimp only [q,qPoint]
    rw [A.arcs.closed_arcs.switch_next,Bridge.Receiver.BridgeLeaf.Window.castNext,turn]
  exact ⟨G,by simpa only [id] using ord⟩

/-- The sorted 78 face-center rods and 34 successive owner-handover rods
of the original 69-node graph all hold simultaneously. Reflection is applied
to every physical site and witness exactly when the owner order is reversed. -/
theorem placed (K : CanonicalAnnulus Y) (t : Triangles) (actual : ∀ j,row (t.get j)∈DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.graph K.w)
    (hc : covers n d r) :
    ∃ z : Node→Point,∃ g : Slot→ℝ,OrderedAnchors (fun i => z (qNode i)) g ∧
      ∀ e : Rod,sqDist (z (edge t e).1) (z (edge t e).2)≤r^2 := by
  let c := fun a : Center => d (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.label K (source a))
  have get (j : Face) : ∃ p : Point,∀ k : Fin 3,sqDist (c (faceSite t j k)) p≤r^2 := by
    have f := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.original K (actual j)
    obtain ⟨p,_,bound⟩ := A.face_rods hc f
    refine ⟨p,fun k => (bound _ (Finset.mem_image_of_mem _ ?_)).1⟩
    fin_cases k <;> simp [faceSite,row]
  choose w hw using get
  let z := rowPlacement (qPoint K) c w
  have q (i) : z (qNode i)=qPoint K i := by simp [z,rowPlacement,qNode,i.isLt]
  have cen (i) : z (center i)=c i := by
    dsimp only [z,rowPlacement,center]
    rw [dite_eq_right (by omega : ¬17+i.val<17),dite_eq_left (by omega : 17+i.val<43)]
    apply congrArg c
    exact Fin.ext (by simp)
  have wit (j) : z (witness j)=w j := by
    dsimp only [z,rowPlacement,witness]
    rw [dite_eq_right (by omega : ¬43+j.val<17),dite_eq_right (by omega : ¬43+j.val<43)]
    apply congrArg w
    exact Fin.ext (by simp)
  obtain ⟨g,H⟩ := ordered K
  refine ⟨fun v => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 (z v),g,by simpa only [q] using H,fun e => ?_⟩
  rw [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
  unfold edge
  split_ifs with h
  · simpa only [cen,wit] using hw ⟨e.val/3,by omega⟩ ((e.val:ℕ):Fin 3)
  · rw [cen,q]
    let i := handover e
    have touched : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.touches i (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (nearOwner e)) := by
      by_cases b : (e.val-78)%2=0 <;> simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.touches,i,nearOwner,b]
    have tip := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.tip K hc touched
    have label : source (originalOwner (nearOwner e))=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (nearOwner e) :=
      (by decide : ∀ i,source (originalOwner i)=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O i) _
    change sqDist (d (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.label K (source (originalOwner (nearOwner e))))) (qPoint K i)≤r^2
    rw [label,sqDist_swap]
    change sqNorm (vsub (qPoint K i) (d (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.label K (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (nearOwner e)))))≤r^2
    rw [←length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) tip 2

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows
