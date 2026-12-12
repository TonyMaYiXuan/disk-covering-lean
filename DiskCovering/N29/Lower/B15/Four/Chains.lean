module

public import DiskCovering.N29.Lower.B15.Four.CrossedWallet
public import DiskCovering.N29.Lower.B15.Four.AnnulusData
public import DiskCovering.N29.Lower.B15.Bridge.SourceCharge
meta import DiskCovering.N29.Lower.B15.Four.CrossedWallet
meta import DiskCovering.N29.Lower.B15.Four.AnnulusData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim triangle_shoelace_sharp)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement centers face_rods inside outside)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt hit)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O ownerAt)
open Geometry.Basic (cross length)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical Fin.NatCast
noncomputable section
abbrev Triangle (n : ℕ) := Fin n × Fin n × Fin n
abbrev Edge (n : ℕ) := Fin n × Fin n
def nodes {n} (t : Triangle n) : Finset (Fin n) := {t.1,t.2.1,t.2.2}
def boundary {n} (t : Triangle n) : List (Edge n) := [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]
def rim {m n} [NeZero m] (s : Fin m→Fin n) (reverse : Bool) : List (Edge n) :=
  List.ofFn (fun i=>if reverse then (s (i+1),s i) else (s i,s (i+1)))
def cancel {n} : List (Edge n)→List (Edge n)→List (Edge n)
  | [],st=>st
  | a::z,st=>cancel z (if a.swap∈st then st.erase a.swap else a::st)
def edgeValue {n} (z : Fin n→Point) (e : Edge n) := cross (z e.1) (z e.2)/2
def integral {n} (z : Fin n→Point) (l : List (Edge n)) := (l.map (edgeValue z)).sum
def polygon {m} [NeZero m] (z : Fin m→Point) := (∑ i,cross (z i) (z (i+1)))/2
theorem cancel_sum {n} (z : Fin n→Point) (l st : List (Edge n)) :
    integral z (cancel l st)=integral z l+integral z st := by
  induction l generalizing st with
  | nil => simp [integral,cancel]
  | cons t l ih =>
    have rev : edgeValue z t.swap= -edgeValue z t := by dsimp [edgeValue,cross];ring
    by_cases hit : t.swap∈st
    · have eq:=((List.perm_cons_erase hit).map (edgeValue z)).sum_eq
      simp only [List.map_cons,List.sum_cons,rev] at eq
      rw [cancel,ite_eq_left hit,ih];simp only [integral,List.map_cons,List.sum_cons] at *;linarith only [eq]
    · rw [cancel,ite_eq_right hit,ih];simp only [integral,List.map_cons,List.sum_cons];ring

theorem triangle_bill {n} {r : ℝ} (z : Fin n→Point) (l : List (Triangle n))
    (source : ∀ f∈l, ∃ w,∀ k∈nodes f,sqDist (z k) w≤r^2) :
    integral z (l.flatMap boundary)≤(l.length:ℝ)*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  induction l with
  | nil=>simp [integral]
  | cons f l ih=>
    obtain ⟨w,h⟩:=source f (by simp)
    have pay (i) (hi : i∈nodes f) := (sqDist_swap w (z i)).trans_le (h i hi)
    have cap:=triangle_shoelace_sharp w _ _ _ (pay f.1 (by simp [nodes]))
      (pay f.2.1 (by simp [nodes])) (pay f.2.2 (by simp [nodes]))
    have «local» : integral z (boundary f)≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
      simp [integral,boundary,edgeValue,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]; linarith only [cap]
    have other:=ih (fun i h=>source i (List.mem_cons_of_mem _ h))
    simp only [List.flatMap_cons,List.length_cons,Nat.cast_succ,integral,List.map_append,List.sum_append] at *
    linarith only [«local»,other]

theorem boundary_value {n m} [NeZero m] (z : Fin n→Point) (s : Fin m→Fin n) (b : Bool) :
    integral z (rim s b)=(if b then -polygon (z∘s) else polygon (z∘s)) := by
  cases b
  · simp only [integral,rim,Bool.false_eq_true,ite_false,List.map_ofFn,List.sum_ofFn,edgeValue,polygon,
      Function.comp_apply,Finset.sum_div]
  · have each (i : Fin m) : cross (z (s (i+1))) (z (s i))/2= -(cross (z (s i)) (z (s (i+1)))/2) := by dsimp [cross];ring
    simp only [integral,rim,ite_true,List.map_ofFn,List.sum_ofFn,edgeValue,each,Finset.sum_neg_distrib,
      polygon,Function.comp_apply,Finset.sum_div]

def annulusRows (g : S→ℕ) : List (Triangle 25) := (List.finRange 10).flatMap fun j=>
  ((List.range (g j)).map fun k=>
    let i:O:=((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt g j.val+k:ℕ):O)
    (inside j,outside i,outside (i+1)))++[(inside (j+1),inside j,outside ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt g j.val+g j:ℕ):O))]

def centralRows : List (Triangle 14) := List.ofFn (fun i : Fin 16=>
  let f:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.centralFaces.get i
  if orientation.get i then (f.1,f.2.2,f.2.1) else f)

set_option maxHeartbeats 0 in
theorem ring_table : ∀ idx : Id,let fs:=annulusRows (gAt idx)
    fs.length=25 ∧ (∀ t∈fs,nodes t∈centers (gAt idx)) ∧ cancel (fs.flatMap boundary++rim inside false++rim outside true) []=[] := by native_decide

theorem core_table : centralRows.length=16 ∧ (∀ t∈centralRows,∃ j, nodes t=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.faceAt j) ∧
    cancel (centralRows.flatMap boundary++rim shellId true) []=[] := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
def shellArea {idx : Id} (U : Placement (gAt idx) r) := polygon (U.center∘inside)
def ownerArea {idx : Id} (U : Placement (gAt idx) r) := polygon (U.center∘outside)

theorem strip {idx : Id} (U : Placement (gAt idx) r) :
    ownerArea U-shellArea U≤25*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  obtain ⟨len,faces,zero⟩:=ring_table idx
  let fs:=annulusRows (gAt idx)
  have pay:=triangle_bill U.center fs (fun f h=>U.face _ (faces f h))
  have id:=cancel_sum U.center (fs.flatMap boundary++rim inside false++rim outside true) []
  rw [show cancel (fs.flatMap boundary++rim inside false++rim outside true) []=[] from zero] at id
  have add (l k : List (Edge 25)) : integral U.center (l++k)=integral U.center l+integral U.center k := by simp [integral]
  simp only [add,boundary_value,Bool.false_eq_true,ite_true,ite_false,show integral U.center []=0 from rfl,add_zero] at id
  rw [show fs.length=25 from len] at pay
  change polygon (U.center∘outside)-polygon (U.center∘inside)≤_
  norm_num only [Nat.cast_ofNat] at pay;linarith only [pay,id]

theorem central {idx : Id} {U : Placement (gAt idx) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (src : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Fits C) : shellArea U≤16*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  let z:=fun i=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (C.label i))
  have source (f) (h : f∈centralRows) : ∃ w,∀ k∈nodes f,sqDist (z k) w≤r^2 := by
    obtain ⟨j,same⟩:=core_table.2.1 f h
    obtain ⟨w,_,legs⟩:=D.face_rods M.covering (Finset.mem_filter.mp (src j)).1
    refine ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection w,?_⟩
    intro k hk
    rw [show sqDist (z k) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection w)=sqDist (d (C.label k)) w from Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient _ _ _]
    exact (legs _ (Finset.mem_image_of_mem _ (same ▸ hk))).1
  have pay:=triangle_bill z centralRows source
  have id:=cancel_sum z (centralRows.flatMap boundary++rim shellId true) []
  rw [core_table.2.2] at id
  have add (l k : List (Edge 14)) : integral z (l++k)=integral z l+integral z k := by simp [integral]
  simp only [add,boundary_value,ite_true,show integral z []=0 from rfl,add_zero] at id
  rw [core_table.1] at pay
  have equal : U.center∘inside=z∘shellId := funext (C.shell)
  rw [shellArea,equal];norm_num only [Nat.cast_ofNat] at pay;linarith only [pay,id]

theorem whole {idx : Id} {U : Placement (gAt idx) r} (C : Drawing D Q U) :
    ownerArea U=DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D := by
  obtain ⟨hb,s,eq⟩:=C.owners
  have same : U.center∘outside=(fun i=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (ownerAt D hb (if C.reflection then s-i else s+i)))) := funext eq
  rw [ownerArea,same]
  exact Bridge.Classification.FifteenBridgeTrace.RunBook.Census.original_outer_area D hb s C.reflection

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus
