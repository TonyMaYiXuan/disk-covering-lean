module

public import DiskCovering.N29.Lower.Candidate.FlowRootWeights
public import DiskCovering.N29.Upper.SeamBounds
meta import DiskCovering.N29.Lower.Candidate.FlowRootWeights
meta import DiskCovering.N29.Upper.SeamBounds

@[expose] public section

/-! Generated full labelled root contacts and reflection.
117368e0a7cf3f501cdbbfa808cd1a7ed980d0ee367789f963cda24b3eb2a070  the offline certificate generator
1d4004a048ecd8b0d9ced7cb78752941cc7509160b0878347a147764fd31ddc2  the offline certificate generator
3b420092424f415f24938e41243b25d9b53e688f5e33fb6df11e20708e8c321b  the exact certificate input
acc8b503829f3a93ab9d84de14e79371145fd7b4e32661e15513012c52d04768  the exact certificate input
-/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open Geometry.Basic (cross vsub)
open Geometry.Circle (mirror)
open Root Upper.Root DiskCovering.N29.Lower.Candidate.FlowVariance DiskCovering.N29.Lower.Candidate.FlowRootData

def reflectedData : Vector (Fin 41) 41 := #v[1,0,14,22,13,11,12,9,10,7,8,5,6,4,2,16,15,18,17,19,21,20,3,23,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,40]
def reflected (f : Fin 41) : Fin 41 := reflectedData.get f
def siteData : Vector (Fin 29) 106 := #v[0,23,27,1,21,27,2,3,18,2,18,21,4,18,22,5,6,22,6,22,24,7,8,24,8,19,24,9,10,25,9,19,25,11,12,26,11,25,26,13,20,26,14,20,28,15,16,18,15,17,20,15,18,21,15,20,23,16,17,19,16,22,24,17,25,26,20,23,28,21,23,27,9,10,10,11,11,12,12,13,13,14,14,28,28,0,0,27,27,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9]
def site (e : Edge) : Fin 29 := siteData.get e
def cornerData : Vector (Fin 3) 106 := #v[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
def corner (e : Edge) : Fin 3 := cornerData.get e
def surface (f : Fin 41) : Node := ⟨29+f.val,by omega⟩
def centreNode (i : Fin 29) : Node := ⟨i.val,by omega⟩

theorem critical_labels : (∀ e, edge e=(centreNode (site e),surface (contactId e))) ∧
    (∀ f, reflected (reflected f)=f ∧ orbit (reflected f)=orbit f) ∧
    (∀ e, site e = match contact (contactId e) with
      | .triangle a b c => ![a,b,c] (corner e)
      | .seam a b => if corner e=0 then a else b) ∧
    (∀ f : Fin 24, ∃ a b c, contact ⟨f.val,by omega⟩ = .triangle a b c) ∧
    (∀ i : Fin 17,contact ⟨24+i.val,by omega⟩ = .seam (owner i) (owner (Upper.next i))) := by native_decide

abbrev Sites := Fin 29 → Point
noncomputable section
def mirrorSites (p : Sites) (i : Fin 29) : Point := mirror (p (mirrorLabel i))
def contactAt (p : Sites) : Contact → ℝ
  | .triangle a b c => triangle (p a) (p b) (p c)
  | .seam a b => seam (p a) (p b)

private theorem tri_order (a b c : Point) :
    (triangle a b c = triangle a c b) ∧ (triangle a b c = triangle b c a) := by
  constructor <;> unfold triangle <;> apply congrArg₂ (fun x y : ℝ => x/y) <;>
    dsimp [sqDist,cross,vsub] <;> ring

private theorem tri_reflect (a b c : Point) : triangle (mirror a) (mirror b) (mirror c) = triangle a b c := by
  unfold triangle; apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub,mirror] <;> ring

theorem reflected_contact (p : Sites) (f : Fin 41) :
    contactAt (mirrorSites p) (contact f) = contactAt p (contact (reflected f)) := by
  fin_cases f
  · change triangle (mirror (p 1)) (mirror (p 21)) (mirror (p 27)) = triangle (p 1) (p 21) (p 27)
    rw [tri_reflect]
  · change triangle (mirror (p 0)) (mirror (p 23)) (mirror (p 27)) = triangle (p 0) (p 23) (p 27)
    rw [tri_reflect]
  · change triangle (mirror (p 28)) (mirror (p 14)) (mirror (p 20)) = triangle (p 14) (p 20) (p 28)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 28)) (mirror (p 20)) (mirror (p 23)) = triangle (p 20) (p 23) (p 28)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 13)) (mirror (p 20)) (mirror (p 26)) = triangle (p 13) (p 20) (p 26)
    rw [tri_reflect]
  · change triangle (mirror (p 12)) (mirror (p 11)) (mirror (p 26)) = triangle (p 11) (p 12) (p 26)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 11)) (mirror (p 26)) (mirror (p 25)) = triangle (p 11) (p 25) (p 26)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 10)) (mirror (p 9)) (mirror (p 25)) = triangle (p 9) (p 10) (p 25)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 9)) (mirror (p 19)) (mirror (p 25)) = triangle (p 9) (p 19) (p 25)
    rw [tri_reflect]
  · change triangle (mirror (p 8)) (mirror (p 7)) (mirror (p 24)) = triangle (p 7) (p 8) (p 24)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 8)) (mirror (p 19)) (mirror (p 24)) = triangle (p 8) (p 19) (p 24)
    rw [tri_reflect]
  · change triangle (mirror (p 6)) (mirror (p 5)) (mirror (p 22)) = triangle (p 5) (p 6) (p 22)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 6)) (mirror (p 24)) (mirror (p 22)) = triangle (p 6) (p 22) (p 24)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 4)) (mirror (p 18)) (mirror (p 22)) = triangle (p 4) (p 18) (p 22)
    rw [tri_reflect]
  · change triangle (mirror (p 3)) (mirror (p 18)) (mirror (p 2)) = triangle (p 2) (p 3) (p 18)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 15)) (mirror (p 17)) (mirror (p 20)) = triangle (p 15) (p 17) (p 20)
    rw [tri_reflect]
  · change triangle (mirror (p 15)) (mirror (p 16)) (mirror (p 18)) = triangle (p 15) (p 16) (p 18)
    rw [tri_reflect]
  · change triangle (mirror (p 15)) (mirror (p 20)) (mirror (p 23)) = triangle (p 15) (p 20) (p 23)
    rw [tri_reflect]
  · change triangle (mirror (p 15)) (mirror (p 18)) (mirror (p 21)) = triangle (p 15) (p 18) (p 21)
    rw [tri_reflect]
  · change triangle (mirror (p 17)) (mirror (p 16)) (mirror (p 19)) = triangle (p 16) (p 17) (p 19)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 17)) (mirror (p 26)) (mirror (p 25)) = triangle (p 17) (p 25) (p 26)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 16)) (mirror (p 24)) (mirror (p 22)) = triangle (p 16) (p 22) (p 24)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 18)) (mirror (p 21)) (mirror (p 2)) = triangle (p 2) (p 18) (p 21)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · change triangle (mirror (p 23)) (mirror (p 21)) (mirror (p 27)) = triangle (p 21) (p 23) (p 27)
    rw [tri_reflect]
    unfold triangle
    apply congrArg₂ (fun x y : ℝ => x/y) <;> dsimp [sqDist,cross,vsub] <;> ring
  · exact Upper.seam_mirror (p 7) (p 8)
  · exact Upper.seam_mirror (p 6) (p 7)
  · exact Upper.seam_mirror (p 5) (p 6)
  · exact Upper.seam_mirror (p 4) (p 5)
  · exact Upper.seam_mirror (p 3) (p 4)
  · exact Upper.seam_mirror (p 2) (p 3)
  · exact Upper.seam_mirror (p 1) (p 2)
  · exact Upper.seam_mirror (p 27) (p 1)
  · exact Upper.seam_mirror (p 0) (p 27)
  · exact Upper.seam_mirror (p 28) (p 0)
  · exact Upper.seam_mirror (p 14) (p 28)
  · exact Upper.seam_mirror (p 13) (p 14)
  · exact Upper.seam_mirror (p 12) (p 13)
  · exact Upper.seam_mirror (p 11) (p 12)
  · exact Upper.seam_mirror (p 10) (p 11)
  · exact Upper.seam_mirror (p 9) (p 10)
  · exact Upper.seam_mirror (p 8) (p 9)

theorem same_sites (z : State) : mirrorSites (Root.center z) = Root.center z := by
  funext i; fin_cases i <;> apply Prod.ext <;> simp [mirrorSites,Root.center,mirror,slots,slotsData,Slot.eval,mirrorLabel,mirrorLabelData,Vector.get]

theorem contactAt_center (z : State) (c : Contact) : contactAt (Root.center z) c=c.value z := by cases c <;> rfl

theorem full_value (z : State) (f : Fin 41) :
    contactAt (Root.center z) (contact f) = Root.value (orbit f) z := by
  have h (i : Fin 41) : contactAt (Root.center z) (contact (reflected i)) =
      contactAt (Root.center z) (contact i) := by simpa only [same_sites] using (reflected_contact (Root.center z) i).symm
  have cert : ∀ f, f=representative (orbit f) ∨ f=reflected (representative (orbit f)) := by native_decide
  obtain eq|eq := cert f
  · conv_lhs => rw [eq]
    exact contactAt_center z _
  · conv_lhs => rw [eq]
    exact (h _).trans (contactAt_center z _)

def readParameterData : Vector (Fin 29 × Bool) 29 := #v[(15,false),(19,false),(27,false),(0,false),(0,true),(2,false),(2,true),(3,false),(3,true),(4,false),(4,true),(5,false),(5,true),(6,false),(6,true),(7,false),(7,true),(8,false),(8,true),(16,false),(16,true),(18,false),(18,true),(21,false),(21,true),(22,false),(22,true),(24,false),(24,true)]
def readParameter (i : Fin 29) : Fin 29 × Bool := readParameterData.get i
def physicalVelocity (d : Sites) (i : Fin 29) : Point := d i + mirrorSites d i
def pack (d : Sites) (k : Fin 52) : ℝ :=
  if h : k.val<29 then
    let a := readParameter ⟨k.val,h⟩
    if a.2 then (physicalVelocity d a.1).2 else (physicalVelocity d a.1).1
  else 0

theorem symmetric_path (z : State) (d : Sites) (t : ℝ) :
    Root.center (z+t • pack d) = fun i => Root.center z i + t • physicalVelocity d i := by
  funext i; fin_cases i <;> apply Prod.ext <;>
    norm_num [Root.center,slots,slotsData,Slot.eval,paramIndex,pack,readParameter,readParameterData,physicalVelocity,mirrorSites,mirrorLabel,mirrorLabelData,Vector.get,mirror,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
