module

public import DiskCovering.N29.Lower.B15.Four.Placement
public import DiskCovering.N29.Lower.B15.Four.Data

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement Site centers face_rods inside outside)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim onBlock)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt hit)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O)
open Geometry.Rod (orient)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

abbrev J := Fin 6
abbrev Vertex := Fin 29
abbrev H := Fin 41
abbrev Edge := Fin 153
abbrev Node := Fin 85
abbrev BoundaryPair := O×O

def verts (t : Triple) : Finset Vertex := {t.1,t.2.1,t.2.2}
def coreAt (i : Vertex) : CoreSite := ⟨i.val%14,by omega⟩
def rimAt (i : Vertex) : K10.Classification.OwnerAnnulus.Fifteen.Ten.Site := if h : i.val<10 then inside ⟨i.val,h⟩ else outside ⟨(i.val-14)%15,by omega⟩
def ownerId (i : O) : Vertex := ⟨14+i.val,by omega⟩
def centerId (i : Vertex) : Node := ⟨15+i.val,by omega⟩
def witness (j : H) : Node := ⟨44+j.val,by omega⟩
def anchorId (j : O) : Node := ⟨j.val,by omega⟩
def boundary (p : BoundaryPair) := (anchorId p.1,anchorId p.2)
def table (j : J) (h : H) := (faces.get j).get h
def central (t : Triple) := ∀ i∈verts t,i.val<14
def outer (t : Triple) := (∀ i∈verts t,i.val<10 ∨ 14≤ i.val) ∧ (verts t).image rimAt∈centers (gAt 59)
def edgeOf (faces : H→Triple) (e : Edge) : Node×Node :=
  if h : e.val<123 then
    let f : H := ⟨e.val/3,by omega⟩
    let t := faces f
    (centerId (if e.val%3=0 then t.1 else if e.val%3=1 then t.2.1 else t.2.2),witness f)
  else
    let i : O := ⟨(e.val-123)/2,by omega⟩
    (centerId (ownerId (if (e.val-123)%2=0 then i else i+1)),anchorId i)

def edge (j : J) := edgeOf (table j)

def point {idx : Id} {U : Placement (gAt idx) r} (C : Drawing D Q U) (i : Vertex) :=
  if i.val<14 then Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (C.label (coreAt i))) else U.center (rimAt i)

def Matches {U : Placement (gAt 59) r} (C : Drawing D Q U) (j : J) :=
  ∀ h,central (table j h) → (verts (table j h)).image (fun i=>C.label (coreAt i))∈onBlock D.labels.1 Q

private theorem owner_point {idx : Id} {U : Placement (gAt idx) r} (C : Drawing D Q U) (i : O) :
    point C (ownerId i)=U.center (outside i) := by
  simp [point,rimAt,ownerId,Nat.mod_eq_of_lt i.isLt,show ¬14+i.val<10 by omega]

private theorem rim_point {idx : Id} {U : Placement (gAt idx) r} (C : Drawing D Q U)
    (i : Vertex) (yes : i.val<10 ∨ 14≤ i.val) : point C i=U.center (rimAt i) := by
  rcases yes with small|large
  · let k : S:=⟨i.val,small⟩
    have eq : coreAt i=shellId k := Fin.ext (Nat.mod_eq_of_lt (by omega))
    simpa [point,rimAt,small,show i.val<14 by omega,eq,k] using (C.shell k).symm
  · simp [point,not_lt_of_ge large]

theorem cell_input {U : Placement (gAt 59) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (t : Triple) (real : central t → (verts t).image (fun j=>C.label (coreAt j))∈onBlock D.labels.1 Q)
    (atlas : central t ∨ outer t) :
    ∃ w,∀ i∈verts t,sqDist (point C i) w≤r^2 := by
  rcases atlas with c|o
  · obtain ⟨w,_,hit⟩:=D.face_rods M.covering (Finset.mem_filter.mp (real c)).1
    refine ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection w,?_⟩
    intro i mem
    rw [point,ite_eq_left (c i mem),Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
    exact (hit _ (Finset.mem_image_of_mem _ mem)).1
  · obtain ⟨w,hit⟩:=U.face _ o.2
    refine ⟨w,fun i mem=>?_⟩
    rw [rim_point C i (o.1 i mem)];exact hit _ (Finset.mem_image_of_mem _ mem)

theorem face_input {U : Placement (gAt 59) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (j : J) (real : Matches C j) (atlas : ∀ h,central (table j h) ∨ outer (table j h)) (h : H) :
    ∃ w,∀ i∈verts (table j h),sqDist (point C i) w≤r^2 := cell_input C M _ (real h) (atlas h)

def place {U : Placement (gAt 59) r} (C : Drawing D Q U) (w : H→Point) (k : Node) :=
  if h : k.val<15 then U.anchor ⟨k.val,h⟩ else if h' : k.val<44 then point C ⟨k.val-15,by omega⟩
  else w ⟨k.val-44,by omega⟩

theorem physical_cloud {U : Placement (gAt 59) r} (C : Drawing D Q U) (fs : H→Triple)
    (source : ∀ h, ∃ w,∀ i∈verts (fs h),sqDist (point C i) w≤r^2) :
    ∃ z : Node→Point,(∀ i,z (anchorId i)=U.anchor i) ∧ (∀ i,z (centerId i)=point C i) ∧
      ∀ e,sqDist (z (edgeOf fs e).1) (z (edgeOf fs e).2)≤r^2 := by
  choose w hit using source
  let z:=place C w
  have a (i) : z (anchorId i)=U.anchor i := by simp [z,place,anchorId,i.isLt]
  have b (i : Vertex) : z (centerId i)=point C i := by
    dsimp [z,place,centerId]
    rw [dite_eq_right (by omega),dite_eq_left (by omega)]
    congr 1
    exact Fin.ext (by change 15 + i.val - 15 = i.val; omega)
  have c (i : H) : z (witness i)=w i := by
    dsimp [z,place,witness]
    rw [dite_eq_right (by omega),dite_eq_right (by omega)]
    congr 1
    exact Fin.ext (by change 44 + i.val - 44 = i.val; omega)
  refine ⟨z,a,b,?_⟩
  intro e
  unfold edgeOf
  split
  · simp only [b,c];apply hit
    split_ifs <;> simp [verts]
  · simp only [b,a,owner_point]
    split_ifs
    · exact (U.seam _).1
    · exact (U.seam _).2

theorem physical {U : Placement (gAt 59) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (j : J) (real : Matches C j) (atlas : ∀ h,central (table j h) ∨ outer (table j h)) :
    ∃ z : Node→Point,(∀ i,z (anchorId i)=U.anchor i) ∧ (∀ i,z (centerId i)=point C i) ∧
      ∀ e,sqDist (z (edge j e).1) (z (edge j e).2)≤r^2 :=
  physical_cloud C (table j) (face_input C M j real atlas)

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten
