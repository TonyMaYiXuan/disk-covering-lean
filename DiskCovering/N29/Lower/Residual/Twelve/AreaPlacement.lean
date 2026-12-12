module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaBudget
public import DiskCovering.N29.Lower.Residual.Twelve.AreaForm

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
open Bridge.Receiver.BridgeLeaf (Slot ownerAt)
open DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular (face_data)
open Geometry.Basic (sqNorm)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Classification.OriginalArea
open scoped Fin.NatCast BigOperators Classical
noncomputable section

abbrev Node := Fin 69
abbrev Face := Fin 26
abbrev Site := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.Site
abbrev Triple := Site×Site×Site

def q (i : Slot) : Node := ⟨i.val,by omega⟩
def center (i : Site) : Node := ⟨17+i.val,by omega⟩
def witness (i : Face) : Node := ⟨43+i.val,by omega⟩
def oo (w : Slot→ℕ) (i : Slot) : Triple := (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O i,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (i+1),DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V (cursor w (i.val+1):S))
def ss (w : Slot→ℕ) (i : Slot) (j : ℕ) : Triple :=
  let e : S := ((cursor w i.val+j:ℕ):S)
  (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V (e+1),DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V e,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O i)
def faceList (w : Slot→ℕ) : List Triple := List.ofFn (oo w)++
  (List.finRange 17).flatMap (fun i => (List.range (w i-1)).map (ss w i))
def faceTable (w : Slot→ℕ) : Vector Triple 26 :=
  let rows := (faceList w).toArray
  Vector.ofFn (fun j => rows.getD j.val (0,0,0))
def vertices (t : Triple) : Finset Site := {t.1,t.2.1,t.2.2}
def atSite (t : Triple) (k : Fin 3) : Site := ![t.1,t.2.1,t.2.2] k
def realRows (w : Slot→ℕ) (t : Vector Triple 26) := ∀ j,vertices (t.get j)∈DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.graph w
instance (w : Slot→ℕ) (t : Vector Triple 26) : Decidable (realRows w t) := by unfold realRows;infer_instance

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

theorem handover (K : CanonicalAnnulus Y) (hc : covers n d r) (i : Slot) :
    sqNorm (anchor K i)=1 ∧ sqDist (anchor K i) (realSite K (K.o i))=sqDist (anchor K i) (realSite K (K.o (i+1))) ∧
      sqDist (anchor K i) (realSite K (K.o i))≤r^2 := by
  let a := K.action
  let p := side a i
  let O := fun k : Slot => d (ownerAt A hb k)
  have identities := (by decide : ∀ a : OwnerAction,∀ i : Slot,Bridge.Receiver.BridgeLeaf.Window.next17 (side a i)=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 i ∧
    (if a.1 then own a (i+1)=side a i ∧ own a i=Bridge.Receiver.BridgeLeaf.Window.next17 (side a i)
     else own a i=side a i ∧ own a (i+1)=Bridge.Receiver.BridgeLeaf.Window.next17 (side a i))) a i
  have h := A.arcs.closed_arcs.switch_incidence hc (finCongr hb.symm p)
  have t : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.qPoint K i=switchPoint A.turns (finCongr hb.symm p) := by
    rw [A.arcs.closed_arcs.switch_next,Bridge.Receiver.BridgeLeaf.Window.castNext,identities.1];rfl
  rw [←t,Bridge.Receiver.BridgeLeaf.Window.castNext] at h
  change sqNorm (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.qPoint K i)=1 ∧ sqDist (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.qPoint K i) (O p)=sqDist (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.qPoint K i) (O (Bridge.Receiver.BridgeLeaf.Window.next17 p)) ∧
    sqDist (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.qPoint K i) (O p)≤r^2 at h
  have un (f : Bool) (x : Point) : sqNorm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f x)=sqNorm x := by
    cases f <;> dsimp [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Geometry.Circle.mirror,DiskCovering.N29.Lower.Residual.Receiver.mirror,sqNorm]
    ring
  simp only [anchor,realSite,un,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
  change _ ∧ sqDist _ (O (own a i))=sqDist _ (O (own a (i+1))) ∧
    sqDist (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.qPoint K i) (O (own a i))≤r^2
  by_cases b : a.1=true
  · have pairs : own a (i+1)=p ∧ own a i=Bridge.Receiver.BridgeLeaf.Window.next17 p := by simpa only [b,ite_true] using identities.2
    rw [pairs.1,pairs.2]
    exact ⟨h.1,h.2.1.symm,le_of_eq_of_le h.2.1.symm h.2.2⟩
  · have pairs : own a i=p ∧ own a (i+1)=Bridge.Receiver.BridgeLeaf.Window.next17 p := by simpa only [ite_eq_right b] using identities.2
    rw [pairs.1,pairs.2];exact h

def place (K : CanonicalAnnulus Y) (w : Face→Point) (i : Node) :=
  if h : i.val<17 then anchor K ⟨i.val,h⟩ else if h : i.val<43 then
    realSite K (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.label K ⟨i.val-17,by omega⟩) else w ⟨i.val-43,by omega⟩
@[simp] theorem q_at (K : CanonicalAnnulus Y) (w : Face→Point) (i : Slot) : place K w (q i)=anchor K i := by
  simp [place,q,i.isLt]
@[simp] theorem center_at (K : CanonicalAnnulus Y) (w : Face→Point) (i : Site) :
    place K w (center i)=realSite K (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.label K i) := by
  have h : 17+i.val<43 := by omega
  simp [place,center,h]
@[simp] theorem witness_at (K : CanonicalAnnulus Y) (w : Face→Point) (j : Face) : place K w (witness j)=w j := by
  have h : ¬43+j.val<17 := by omega
  simp [place,witness,h]

theorem source_placement (K : CanonicalAnnulus Y) (t : Vector Triple 26) (valid : realRows K.w t) (hc : covers n d r) :
    ∃ w : Face→Point,∀ j k,
      sqDist (place K w (witness j)) (place K w (center (atSite (t.get j) k)))≤r^2 ∧
      sqDist (place K w (witness j)) (place K w (center (atSite (t.get j) k)))=
        sqDist (place K w (witness j)) (place K w (center (atSite (t.get j) 0))) := by
  choose u hu using fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular.face_data hc (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.original K (valid j))
  let w := fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 (u j)
  refine ⟨w,fun j k => ?_⟩
  have mem (k : Fin 3) : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.label K (atSite (t.get j) k)∈(vertices (t.get j)).image (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.label K) := by
    apply Finset.mem_image_of_mem
    fin_cases k <;> simp [atSite,vertices]
  simp only [center_at,witness_at,w,realSite,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,sqDist_swap (u j)]
  exact ⟨(hu j).2.1 _ (mem k),(hu j).2.2 _ (mem k) _ (mem 0)⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
