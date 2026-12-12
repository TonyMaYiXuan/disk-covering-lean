module

public import DiskCovering.N29.Lower.B16.K11.WordFaces
public import DiskCovering.N29.Lower.B16.K11.OuterRows
public import DiskCovering.N29.Lower.B16.K11.ShiftFaces
public import DiskCovering.N29.Lower.B15.Four.Chains
public import DiskCovering.N29.Lower.B16.ShiftShellArea
meta import DiskCovering.N29.Lower.B16.K11.OuterRows
meta import DiskCovering.N29.Lower.B16.K11.ShiftFaces
meta import DiskCovering.N29.Lower.B15.Four.Chains
meta import DiskCovering.N29.Lower.B16.ShiftShellArea

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle Edge nodes boundary rim cancel integral polygon cancel_sum triangle_bill boundary_value)
open scoped BigOperators Classical

def Tiles (w : S→Nat) : Prop :=
  (∀ j,∃ t : Fin 27,nodes (shellTriangle w j)=Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table w).get t)) ∧
  cancel (((List.ofFn (shellTriangle w)).flatMap boundary++(List.ofFn (ownerTriangle w)).flatMap boundary)++
    rim DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite false++rim (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=11)) true) []=[]
instance (w : S→Nat) : Decidable (Tiles w) := by unfold Tiles;infer_instance

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem tiled : ∀ i : Id,retained i → Tiles (g i) := by native_decide

noncomputable section
def shellArea (z : Node→Point) := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (z∘inn)
def ownerArea (z : Node→Point) := ∑ j,cross (z (own j)) (z (own (j+1)))/2
def rimArea (w : S→Nat) (z : Node→Point) :=
  ∑ j,Geometry.Rod.orient (z (own j)) (z (own (j+1))) (z (apex w j))/2
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {w : S→Nat} {b : Bool} {a : S}

theorem strip (Z : Placed W w b a) (tiledHere : Tiles w) :
    ownerArea Z.z-rimArea w Z.z-shellArea Z.z≤11*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  let x:=Z.z∘center
  let s:=List.ofFn (shellTriangle w)
  let o':=List.ofFn (ownerTriangle w)
  have pay:=triangle_bill x s (by
    intro f hf
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hf
    obtain ⟨t,same⟩:=tiledHere.1 j
    exact ⟨Z.z (face t),fun i hi=>Z.faceCost t i (same ▸ hi)⟩)
  have eq:=cancel_sum x ((s.flatMap boundary++o'.flatMap boundary)++rim DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite false++rim (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=11)) true) []
  rw [tiledHere.2] at eq
  have add (l h : List (Edge 27)) : integral x (l++h)=integral x l+integral x h := by simp [integral]
  have faces (ts : List (Triangle 27)) : integral x (ts.flatMap boundary)=(ts.map fun t=>
      Geometry.Rod.orient (x t.1) (x t.2.1) (x t.2.2)/2).sum := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.flatMap_cons,add,List.map_cons,List.sum_cons,ih]
      congr 1
      simp [integral,boundary,B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.edgeValue,Geometry.Rod.orient,cross,vsub]
      ring
  have so : integral x (o'.flatMap boundary)=rimArea w Z.z := by
    rw [faces];simp only [o',List.map_ofFn,List.sum_ofFn];rfl
  have inside : polygon (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite)=shellArea Z.z := by
    simp only [polygon,shellArea,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly,Finset.sum_div];rfl
  have outside : polygon (x∘DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=11))=ownerArea Z.z := by
    simp only [polygon,ownerArea,Finset.sum_div];rfl
  simp only [add,boundary_value,Bool.false_eq_true,ite_false,ite_true,show integral x []=0 from rfl,add_zero,inside,outside,so] at eq
  have len : s.length=11 := List.length_ofFn
  rw [len] at pay
  norm_num only [Nat.cast_ofNat] at pay
  linarith only [eq,pay]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
