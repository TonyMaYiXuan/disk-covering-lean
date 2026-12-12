module

public import DiskCovering.N29.Lower.B18.EarPlacement
public import DiskCovering.Geometry.Circle.CircleIntersection
meta import DiskCovering.N29.Lower.B18.EarPlacement

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect
open Geometry.Circle (mirror sqDist_mirror sqNorm_mirror)
open Geometry.Basic (cross dot length vsmul)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators Classical
noncomputable section

def faces (s : Bool) := DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.physicalLabels {(if s then 1 else 0)} 0 2
def flip (i : Fin 9) : Fin 9 := ⟨(11-i.val)%9,Nat.mod_lt _ (by decide)⟩
def predecessor (i : Fin 9) := flip (finRotate 9 i)
def faceFlip : Fin 11→Fin 11 := ![0,2,1,8,7,6,5,4,3,10,9]
def node (i : Node) : Node :=
  if h : i.val<9 then ⟨(12-i.val)%9,by omega⟩ else if h : i.val<11 then i
  else if h : i.val<22 then inner (faceFlip ⟨i.val-11,by omega⟩)
  else if h : i.val<31 then outer (flip ⟨i.val-22,by omega⟩)
  else tip (flip ⟨i.val-31,by omega⟩)

theorem topology :
    Function.Bijective flip ∧ Function.Bijective predecessor ∧
      (∀ i,finRotate 9 (predecessor i)=flip i) ∧ (∀ i,node (tip i)=tip (flip i)) ∧
      ∀ e : Fin 60,∃ e' : Fin 60,
      (if h : e.val<51 then e'.val<51 else e'.val=51+(flip ⟨e.val-51,by omega⟩).val) ∧
      ((node (edgesFor (faces false) e).1,node (edgesFor (faces false) e).2)=edgesFor (faces true) e' ∨
       (node (edgesFor (faces false) e).2,node (edgesFor (faces false) e).1)=edgesFor (faces true) e') := by
  native_decide

def permute := Equiv.ofBijective flip topology.1
def turnPerm := Equiv.ofBijective predecessor topology.2.1

def point (w : Fin 9→Point) (i : Fin 9) := Geometry.Circle.mirror (w (flip i))
def nodes (z : Node→Point) (i : Node) := Geometry.Circle.mirror (z (node i))

theorem length_mirror (p : Point) : length (Geometry.Circle.mirror p)=length p := by simp only [length,sqNorm_mirror]

theorem signed_swap (p q : Point) :
    Geometry.Basic.SignedAngle.value (Geometry.Circle.mirror q) (Geometry.Circle.mirror p)=Geometry.Basic.SignedAngle.value p q := by
  have dotId : dot (Geometry.Circle.mirror q) (Geometry.Circle.mirror p)=dot p q := by dsimp [dot,Geometry.Circle.mirror]; ring
  have crossId : cross (Geometry.Circle.mirror q) (Geometry.Circle.mirror p)=cross p q := by dsimp [cross,Geometry.Circle.mirror]; ring
  simp only [Geometry.Basic.SignedAngle.value,crossId,Geometry.Basic.VectorAngle.angle,dotId,length_mirror,mul_comm (length q) (length p)]

theorem turn_eq (w : Fin 9→Point) (i : Fin 9) : turn (point w) i=turn w (predecessor i) := by
  rw [turn,turn,topology.2.2.1]
  exact signed_swap _ _

theorem mirrored_anchor (p : Point) : Geometry.Circle.mirror (anchor p)=anchor (Geometry.Circle.mirror p) := by
  unfold anchor
  rw [length_mirror]
  apply Prod.ext <;> dsimp [Geometry.Circle.mirror,vsmul]; ring

theorem winding (w : Fin 9→Point) (h : (∑ i,turn w i)=2*Real.pi) : (∑ i,turn (point w) i)=2*Real.pi := by
  simp_rw [turn_eq]
  change (∑ i,turn w (turnPerm i))=_
  rw [Equiv.sum_comp,h]

theorem limit {n : ℕ} (o : Fin 9→Fin n) (w : Fin 9→Point) (h : ∀ i,|turn w i|≤(capAt o i:ℝ)) :
    ∀ i,|turn (point w) i|≤(capAt (o ∘ flip) i:ℝ) := by
  intro i
  rw [turn_eq]
  have k := h (predecessor i)
  unfold capAt at k ⊢
  rw [topology.2.2.1 i] at k
  have same : (o (predecessor i) = o (flip i)) ↔
      ((o ∘ flip) i = (o ∘ flip) (finRotate 9 i)) := eq_comm
  rw [decide_eq_decide.mpr same] at k
  exact k

theorem terminal (w : Fin 9→Point) (z : Node→Point) (h : ∀ i,z (tip i)=anchor (w i)) :
    ∀ i,nodes z (tip i)=anchor (point w i) := by
  intro i
  simp only [nodes,point,topology.2.2.2.1,h,mirrored_anchor]

theorem legs {n : ℕ} (d : Fin n→Point) (o : Fin 9→Fin n) (z : Node→Point)
    (raw : ∀ e : Fin 60,sqDist (z (edgesFor (faces true) e).1) (z (edgesFor (faces true) e).2)≤rodCap d o e) :
    ∀ e : Fin 60,sqDist (nodes z (edgesFor (faces false) e).1) (nodes z (edgesFor (faces false) e).2)≤rodCap d (o ∘ flip) e := by
  intro e
  obtain ⟨k,slot,order⟩ := topology.2.2.2.2 e
  have cap : rodCap d (o ∘ flip) e=rodCap d o k := by
    by_cases h : e.val<51
    · simp only [h,dite_eq_left] at slot
      simp [rodCap,h,slot]
    · rw [dite_eq_right h] at slot
      have large : ¬ k.val<51 := by omega
      have ix : (⟨k.val-51,by omega⟩:Fin 9)=flip ⟨e.val-51,by omega⟩ := by
        apply Fin.ext
        dsimp only
        rw [slot, Nat.add_sub_cancel_left]
      simp [rodCap,h,large,ix,Function.comp_apply]
  rw [cap]
  dsimp only [nodes]
  rw [sqDist_mirror]
  rcases order with ord|ord
  · simpa only [←ord] using raw k
  · have symm (p q : Point) : sqDist p q=sqDist q p := by dsimp [sqDist]; ring
    rw [symm]
    simpa only [←ord] using raw k

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.EarReflect
