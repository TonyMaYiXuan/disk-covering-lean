module

public import DiskCovering.N29.Lower.B15.Bridge.PortData
public import DiskCovering.N29.Lower.Residual.Twelve.AreaForm
meta import DiskCovering.N29.Lower.B15.Bridge.PortData
meta import DiskCovering.N29.Lower.Residual.Twelve.AreaForm

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort
open Geometry.Basic (cross dot sqNorm vsub)
open DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore FifteenBridgeCore.Source
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical
abbrev H := Fin 4
abbrev Shape := Fin 4
abbrev S := Shell
abbrev W := Fin 14
abbrev N := Fin 27
def center (i : Vertex) : N := ⟨i.val,by omega⟩
def faceNode (j : W) : N := ⟨13+j.val,by omega⟩
def siteId (p : Shape) (j : W) (k : Fin 3) : Vertex :=
  let f := (templates.get p).get j
  ![f.1,f.2.1,f.2.2] k
def weightAt (h : H) (p : Shape) (j : W) (k : Fin 3) : ℚ :=
  (prices.getD (168*h.val+42*p.val+3*j.val+k.val) 0:ℤ)
def total (h : H) (p : Shape) : ℚ := ∑ j,∑ k,weightAt h p j k
def coeff (h : H) (im : Bool) (i j : S) : ℚ :=
  let a := if im then imagPart else realPart
  (a.getD (10*h.val+(j-i).val) 0:ℚ)/(denominator.getD h.val 0:ℚ)
def shellTerms (h : H) (i j : S) : Terms 27 :=
  let a := center (sx i)
  let b := center (sx j)
  weight (coeff h false i j) (atom (.scalar a b)) ++ weight (-coeff h true i j) (atom (.determinant a b))
def rods (h : H) (p : Shape) : Terms 27 := all fun j : W => all fun k : Fin 3 =>
  weight (weightAt h p j k) (atom (.sq (faceNode j) (center (siteId p j k))))
def ground : Terms 27 := atom (.scalar (center (sx 9)) (center (sx 9)))
def form (h : H) (p : Shape) := rods h p ++
  (weight (-(total h p)) (all (fun i : S => all (fun j : S => shellTerms h i j))) ++ ground)
def verified (h : H) (p : Shape) := pd (form h p)
def laws (h : H) := decide (∀ (i : S) (b : Bool),(∑ j,coeff h b i j)=0 ∧ (∑ j,coeff h b j i)=0)
theorem small_laws : ∀ h,laws h=true ∧ ∀ p j k,0<weightAt h p j k := by native_decide

noncomputable section
def cost (h : H) (s : S→Point) : ℝ := ∑ i,∑ j,
  ((coeff h false i j:ℝ)*Geometry.Basic.dot (s i) (s j)-(coeff h true i j:ℝ)*cross (s i) (s j))

private theorem shifted (h : H) (s : S→Point) (b : Point) :
    cost h (fun i => vsub (s i) b)=cost h s := by
  let k (c : Bool) (i j : S) : ℝ := coeff h c i j
  have laws' (c) (i) := (of_decide_eq_true (small_laws h).1) i c
  have row (c i) : (∑ j,k c i j)=0 := by unfold k; exact_mod_cast (laws' c i).1
  have col (c i) : (∑ j,k c j i)=0 := by unfold k; exact_mod_cast (laws' c i).2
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

def site (s : Vertex→Point) (w : W→Point) (i : N) : Point :=
  if h : i.val<13 then s ⟨i.val,h⟩ else w ⟨i.val-13,by omega⟩
private theorem atCenter (s : Vertex→Point) (w : W→Point) (i : Vertex) : site s w (center i)=s i := by
  simp [site,center,i.isLt]
private theorem atFace (s : Vertex→Point) (w : W→Point) (j : W) : site s w (faceNode j)=w j := by
  simp [site,faceNode]
theorem charge (h : H) (p : Shape) (r : ℝ) (s : Vertex→Point) (w : W→Point) (ok : verified h p=true)
    (legs : ∀ j k,sqDist (w j) (s (siteId p j k))≤r^2) : cost h (s∘sx)≤r^2 := by
  let b := s (sx 9)
  let z := fun i => vsub (site s w i) b
  have null : z (center (sx 9))=(0,0) := by simp [z,atCenter,b,vsub]
  have dist (i j : N) : sqDist (z i) (z j)=sqDist (site s w i) (site s w j) := by dsimp [z,vsub,sqDist];ring
  have sem := nonnegative ok z
  have side : value z (all (fun i : S => all (fun j : S => shellTerms h i j)))=cost h (s∘sx) := by
    simp only [value_all,shellTerms,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_neg,neg_mul,←sub_eq_add_neg]
    change cost h (fun i => vsub (site s w (center (sx i))) b)=_
    simpa only [atCenter,Function.comp_apply] using shifted h (s∘sx) b
  have graph : value z (rods h p)≤(total h p:ℝ)*r^2 := by
    simp only [rods,value_all,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,dist,atFace,atCenter,total,Rat.cast_sum,Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ =>
      mul_le_mul_of_nonneg_left (legs j k) (by exact_mod_cast ((small_laws h).2 p j k).le)))
  have positive : 0<total h p := Finset.sum_pos (fun j _ => Finset.sum_pos (fun k _ =>
    (small_laws h).2 p j k) Finset.univ_nonempty) Finset.univ_nonempty
  have pos : 0<(total h p:ℝ) := by exact_mod_cast positive
  simp only [form,value_append,value_weight,side,ground,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,null,Geometry.Basic.dot,
    zero_mul,add_zero,Rat.cast_neg,neg_mul] at sem
  exact le_of_mul_le_mul_left (a:=(total h p:ℝ)) (by linarith only [sem,graph]) pos
end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort
