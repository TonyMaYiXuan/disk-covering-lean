module

public import DiskCovering.N29.Lower.Residual.Nine.EarCanonicalFaces
public import DiskCovering.N29.Lower.Residual.Twelve.IrregularRods

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action)
open Bridge.Receiver.BridgeLeaf (Slot finish)
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq sqNorm vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17 DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17
open Fin.NatCast
open scoped BigOperators Classical
noncomputable section

private def arrayPoint (q : Slot→Point) (c : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Center→Point) (w : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Face→Point) (v : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Node) :=
  if h : v.val<17 then q ⟨v.val,h⟩ else if h' : v.val<43 then c ⟨v.val-17,by omega⟩ else w ⟨v.val-43,by omega⟩

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {B : Placed A Q hb P hs}

def outerRow (w : Slot→ℕ) (i : Slot) : Finset Site :=
  if w i=0 then {O (i-1),O i,O (i+1)}
  else {V (cursor w (i.val+1):Fin 9),O i,O (finish i (decide (w (i+1)=0)))}

def innerRow (w : Slot→ℕ) (i : Slot) (h : ℕ) : Finset Site :=
  let k : Fin 9 := (cursor w i.val+h:Fin 9)
  {V (k+1),V k,O i}

def annulus (w : Slot→ℕ) : Finset (Finset Site) :=
  Finset.univ.image (outerRow w) ∪ Finset.univ.biUnion (fun i : Slot => (Finset.range (w i-1)).image (innerRow w i))

def Canonical.label (K : Canonical B) (x : Site) : Fin n :=
  if h : x.val<17 then K.o ⟨x.val,h⟩ else K.s ⟨x.val-17,by omega⟩
theorem Canonical.atOwner (K : Canonical B) (i : Slot) : K.label (O i)=K.o i := by simp [Canonical.label,O,i.isLt]
theorem Canonical.atShell (K : Canonical B) (i : Fin 9) : K.label (V i)=K.s i := by simp [Canonical.label,V]
theorem Canonical.faces (K : Canonical B) {f : Finset Site} (hit : f∈annulus K.w) :
    f.image K.label∈A.labels.1 := by
  rcases Finset.mem_union.mp hit with one|many
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp one
    by_cases zero : K.w i=0
    · simpa only [outerRow,ite_eq_left zero,Finset.image_insert,Finset.image_singleton,Canonical.atOwner] using K.physical_rows.1 i zero
    · simpa only [outerRow,ite_eq_right zero,Finset.image_insert,Finset.image_singleton,Canonical.atOwner,Canonical.atShell] using K.physical_rows.2.1 i zero
  · obtain ⟨i,_,H⟩ := Finset.mem_biUnion.mp many
    obtain ⟨j,lt,rfl⟩ := Finset.mem_image.mp H
    simpa only [innerRow,Finset.image_insert,Finset.image_singleton,Canonical.atOwner,Canonical.atShell] using K.physical_rows.2.2 i j (Finset.mem_range.mp lt)

theorem Canonical.leg (K : Canonical B) (hc : covers n d r) {i : Slot} {x : Site} (h : touches i x) :
    let a := K.action
    length (vsub (arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 i))) (d (K.label x)))≤r := by
  obtain ⟨o,which,rfl⟩ : ∃ o : Slot,(o=i ∨ o=i+1) ∧ x=O o := by
    rcases h with eq|eq
    · exact ⟨i,Or.inl rfl,eq⟩
    · exact ⟨i+1,Or.inr rfl,eq⟩
  rw [K.atOwner]
  change length (vsub (arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint K.action.1 K.action.2 i))) (d (K.o o)))≤r
  have cases := (by decide : ∀ a : OwnerAction,∀ i o : Slot,o=i ∨ o=i+1 →
    own a o=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 i ∨ Bridge.Receiver.BridgeLeaf.Window.next17 (own a o)=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 i) K.action i o which
  let z := finCongr hb.symm (own K.action o)
  have c := A.arcs.closed_arcs
  have legBound {x y : Point} (h : sqDist x y≤r^2) : length (vsub x y)≤r :=
    length_le_of_sq_le (p:=vsub x y) hc.1 h
  rcases cases with eq|eq
  · rw [←eq];exact legBound (cell_distance_le hc (c.cell_at z ⟨le_rfl,c.2.1 z⟩))
  · rw [←eq,←Bridge.Receiver.BridgeLeaf.Window.castNext,←c.switch_next]
    exact legBound (c.switch_incidence hc z).2.2

open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows

def Canonical.anchor (K : Canonical B) (i : Slot) :=
  arcStart A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint K.action.1 K.action.2 i))
theorem Canonical.ordered (K : Canonical B) :
    ∃ G,OrderedAnchors (fun i => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 (K.anchor i)) G := by
  let a := K.action
  let q := fun i : Slot => switchPoint A.turns (finCongr hb.symm (a.2+i))
  obtain ⟨g,H⟩ := shifted hb A.arcs a.2
  obtain ⟨G,ord⟩ := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.ordering a.1 q g H
  have id (i : Slot) : q (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.hand a.1 i)=K.anchor i := by
    have turn := (by decide : ∀ a : OwnerAction,∀ i : Slot,
      Bridge.Receiver.BridgeLeaf.Window.next17 (a.2+DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.hand a.1 i)=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 i) a i
    dsimp only [q,Canonical.anchor]
    rw [A.arcs.closed_arcs.switch_next,Bridge.Receiver.BridgeLeaf.Window.castNext,turn]
  exact ⟨G,by simpa only [id] using ord⟩

/-- The sorted 78 face-center rods and 34 successive owner-handover rods
of the original 69-node graph all hold simultaneously. Reflection is applied
to every physical site and witness exactly when the owner order is reversed. -/
theorem Canonical.network (K : Canonical B) (t : Triangles) (actual : ∀ j,row (t.get j)∈annulus K.w)
    (hc : covers n d r) :
    ∃ z : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Node→Point,∃ g : Slot→ℝ,OrderedAnchors (fun i => z (qNode i)) g ∧
      ∀ e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Rod,sqDist (z (edge t e).1) (z (edge t e).2)≤r^2 := by
  let c := fun a : Center => d (K.label (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.source a))
  have get (j : Face) : ∃ p : Point,∀ k : Fin 3,sqDist (c (faceSite t j k)) p≤r^2 := by
    have f := K.faces (actual j)
    obtain ⟨p,_,bound⟩ := A.face_rods hc f
    refine ⟨p,fun k => (bound _ (Finset.mem_image_of_mem _ ?_)).1⟩
    fin_cases k <;> simp [faceSite,row]
  choose w hw using get
  let z := arrayPoint K.anchor c w
  have q (i : Slot) : z (qNode i)=K.anchor i := by
    dsimp only [z,arrayPoint,qNode]
    rw [dite_eq_left i.isLt]
  have cen (i : Center) : z (center i)=c i := by
    dsimp only [z,arrayPoint,center]
    rw [dite_eq_right (show ¬17+i.val<17 by omega),dite_eq_left (show 17+i.val<43 by omega)]
    exact congrArg c (Fin.ext (by change 17+i.val-17=i.val; omega))
  have wit (j : Face) : z (witness j)=w j := by
    dsimp only [z,arrayPoint,witness]
    rw [dite_eq_right (show ¬43+j.val<17 by omega),dite_eq_right (show ¬43+j.val<43 by omega)]
    exact congrArg w (Fin.ext (by change 43+j.val-43=j.val; omega))
  obtain ⟨g,H⟩ := K.ordered
  refine ⟨fun v => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 (z v),g,by simpa only [q] using H,fun e => ?_⟩
  rw [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
  unfold edge
  split_ifs with h
  · simpa only [cen,wit] using hw ⟨e.val/3,by omega⟩ ((e.val:ℕ):Fin 3)
  · rw [cen,q]
    let i := handover e
    have touched : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.touches i (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (nearOwner e)) := by
      by_cases b : (e.val-78)%2=0 <;> simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.touches,i,nearOwner,b]
    have tip := K.leg hc touched
    have label : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.source (originalOwner (nearOwner e))=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (nearOwner e) :=
      (by decide : ∀ i,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.source (originalOwner i)=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O i) _
    change sqDist (d (K.label (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.source (originalOwner (nearOwner e))))) (K.anchor i)≤r^2
    rw [label,sqDist_swap]
    change sqNorm (vsub (K.anchor i) (d (K.label (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (nearOwner e)))))≤r^2
    rw [←length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) tip 2


end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
