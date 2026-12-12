module

public import DiskCovering.N29.Lower.Residual.Bridge.PortData
public import DiskCovering.N29.Lower.Residual.Twelve.AreaForm
public import DiskCovering.N29.Lower.Residual.Bridge.PriceGeometry
meta import DiskCovering.N29.Lower.Residual.Bridge.PortData
meta import DiskCovering.N29.Lower.Residual.Twelve.AreaForm
meta import DiskCovering.N29.Lower.Residual.Bridge.PriceGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
open Geometry.Basic (cross dot sqNorm vsub)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical
noncomputable section

abbrev Shape := Fin 3
abbrev H := Fin 4
abbrev S := Fin 9
abbrev C := Fin 11
abbrev W := Fin 11
abbrev N := Fin 22
def shellNode (i : S) : C := ⟨i.val,by omega⟩
def center (i : C) : N := ⟨i.val,by omega⟩
def faceNode (i : W) : N := ⟨11+i.val,by omega⟩
def siteId (p : Shape) (j : W) (k : Fin 3) : C :=
  Fin.ofNat 11 (faceIds.getD (33*p.val+3*j.val+k.val) 0)
def weightAt (h : H) (p : Shape) (j : W) (k : Fin 3) : ℚ :=
  (legWeights.getD (99*h.val+33*p.val+3*j.val+k.val) 0:ℤ)
def faceMass (h : H) (p : Shape) (j : W) := ∑ k,weightAt h p j k
def total (h : H) (p : Shape) := ∑ j,faceMass h p j
def coeff (h : H) (b : Bool) (i j : S) : ℚ :=
  let array := if b then imagCoeffs else realCoeffs
  (array.getD (9*h.val+(j-i).val) 0:ℚ)/(denoms.getD h.val 0:ℚ)
def shellTerms (h : H) (i j : S) : Terms 22 :=
  let a := center (shellNode i)
  let b := center (shellNode j)
  weight (coeff h false i j) (atom (.scalar a b)) ++ weight (-coeff h true i j) (atom (.determinant a b))
def cost (h : H) (s : S→Point) : ℝ := ∑ i,∑ j,
  ((coeff h false i j:ℝ)*Geometry.Basic.dot (s i) (s j)-(coeff h true i j:ℝ)*cross (s i) (s j))
def rods (h : H) (p : Shape) : Terms 22 := all fun j : W => all fun k : Fin 3 =>
  weight (weightAt h p j k) (atom (.sq (faceNode j) (center (siteId p j k))))
def ground : Terms 22 := atom (.scalar (center (shellNode 8)) (center (shellNode 8)))
def form (h : H) (p : Shape) := rods h p ++
  (weight (-(total h p)) (all (fun i : S => all (fun j : S => shellTerms h i j))) ++ ground)
def verified (h : H) (p : Shape) := pd (form h p)
def laws (h : H) := decide (∀ (i : S) (b : Bool),
  (∑ j,coeff h b i j)=0 ∧ (∑ j,coeff h b j i)=0)
theorem small_laws (h : H) : laws h=true ∧ ∀ p j,0<faceMass h p j := by
  exact (by native_decide : ∀ h,laws h=true ∧ ∀ p j,0<faceMass h p j) h

private theorem shifted (h : H) (s : S→Point) (b : Point) :
    cost h (fun i => vsub (s i) b)=cost h s := by
  let k (c : Bool) (i j : S) : ℝ := coeff h c i j
  have laws' (c) (i) := (of_decide_eq_true (small_laws h).1) i c
  have row (c i) : (∑ j,k c i j)=0 := by
    change (∑ j,(coeff h c i j:ℝ))=0
    rw [←Rat.cast_sum,(laws' c i).1,Rat.cast_zero]
  have col (c i) : (∑ j,k c j i)=0 := by
    change (∑ j,(coeff h c j i:ℝ))=0
    rw [←Rat.cast_sum,(laws' c i).2,Rat.cast_zero]
  have eq (i j : S) : k false i j*Geometry.Basic.dot (vsub (s i) b) (vsub (s j) b)-
      k true i j*cross (vsub (s i) b) (vsub (s j) b)=
      (k false i j*Geometry.Basic.dot (s i) (s j)-k true i j*cross (s i) (s j))+
      k false i j*(-Geometry.Basic.dot (s i) b-Geometry.Basic.dot b (s j)+sqNorm b)-
      k true i j*(-cross (s i) b-cross b (s j)+0) := by dsimp [vsub,cross,Geometry.Basic.dot,sqNorm];ring
  unfold cost
  change (∑ i,∑ j,(k false i j*_-k true i j*_)) = _
  simp_rw [eq,sub_eq_add_neg]
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [cancel (row false) (col false) (fun i => -Geometry.Basic.dot (s i) b)
    (fun j => -Geometry.Basic.dot b (s j)) (sqNorm b),
    cancel (row true) (col true) (fun i => -cross (s i) b) (fun j => -cross b (s j)) 0]
  simp only [neg_zero,add_zero,←Finset.sum_neg_distrib,←Finset.sum_add_distrib];rfl

def site (s : C→Point) (w : W→Point) (i : N) : Point :=
  if h : i.val<11 then s ⟨i.val,h⟩ else w ⟨i.val-11,by omega⟩
private theorem site_c (s : C→Point) (w : W→Point) (i : C) : site s w (center i)=s i := by simp [site,center,i.isLt]
private theorem site_w (s : C→Point) (w : W→Point) (i : W) : site s w (faceNode i)=w i := by simp [site,faceNode]
def Assembled (p : Shape) (s : C→Point) (w : W→Point) (r : ℝ) := ∀ j (k : Fin 3),
  sqDist (w j) (s (siteId p j k))=sqDist (w j) (s (siteId p j 0)) ∧ sqDist (w j) (s (siteId p j 0))≤r^2

theorem charge (h : H) (p : Shape) (r : ℝ) (s : C→Point) (w : W→Point)
    (ok : verified h p=true) (legs : Assembled p s w r) : cost h (s∘shellNode)≤r^2 := by
  let b := s (shellNode 8)
  let z := fun i => vsub (site s w i) b
  have null : z (center (shellNode 8))=(0,0) := by simp [z,site_c,b,vsub]
  have dist (i j : N) : sqDist (z i) (z j)=sqDist (site s w i) (site s w j) := by dsimp [z,vsub,sqDist];ring
  have sem := nonnegative ok z
  have side : value z (all (fun i : S => all (fun j : S => shellTerms h i j)))=cost h (s∘shellNode) := by
    simp only [value_all,shellTerms,value_append,value_weight,value_one,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_neg,neg_mul,←sub_eq_add_neg]
    change cost h (z ∘ center ∘ shellNode)=_
    dsimp only [z,Function.comp_apply]
    have reindex : z ∘ center ∘ shellNode = fun i => vsub (s (shellNode i)) b := by
      funext i
      simp only [Function.comp_apply,z,site_c]
    rw [reindex]
    exact shifted h (s∘shellNode) b
  have graph : value z (rods h p)≤(total h p:ℝ)*r^2 := by
    simp only [rods,value_all,value_weight,value_one,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,dist,site_w,site_c]
    simp_rw [fun j k => (legs j k).1]
    simp only [←Finset.sum_mul]
    rw [total,Rat.cast_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    change _≤(faceMass h p j:ℝ)*r^2
    rw [←Rat.cast_sum]
    exact mul_le_mul_of_nonneg_left (legs j 0).2 (by exact_mod_cast ((small_laws h).2 p j).le)
  have pos : 0<(total h p:ℝ) := by exact_mod_cast Finset.sum_pos (fun j _ => (small_laws h).2 p j) Finset.univ_nonempty
  simp only [form,value_append,value_weight,side,ground,value_one,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,null,Geometry.Basic.dot,
    zero_mul,add_zero,Rat.cast_neg,neg_mul] at sem
  exact (le_of_mul_le_mul_left (a:=(total h p:ℝ)) (by linarith only [sem,graph]) pos)

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
