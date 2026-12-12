module

public import DiskCovering.N29.Lower.B15.Four.Exception
public import DiskCovering.N29.Lower.B15.Four.PortData
public import DiskCovering.N29.Lower.Residual.Twelve.AreaForm
meta import DiskCovering.N29.Lower.B15.Four.Exception
meta import DiskCovering.N29.Lower.B15.Four.PortData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement face_rods inside)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim onBlock)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt)
open Geometry.Basic (cross dot vsub)
open Geometry.Rod (orient)
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical
noncomputable section

abbrev PortIndex := Fin 4
abbrev V := Fin 30
abbrev Rod := Fin 48
def co (i : CoreSite) : V := i.castAdd 16
def witnessId (i : Fin 16) : V := ⟨14+i.val,by omega⟩
def shellSite (i : S) : V := co (shellId i)
def rr (k : PortIndex) (i j : S) := (re.get k).get (j-i)
def ii (k : PortIndex) (i j : S) := (im.get k).get (j-i)
def labelAt (e : Rod) : CoreSite :=
  let f:=centralFaces.get ⟨e.val/3,by omega⟩
  if e.val%3=0 then f.1 else if e.val%3=1 then f.2.1 else f.2.2
def faceAt (h : Fin 16) : Finset CoreSite :=
  let a:=centralFaces.get h
  {a.1,a.2.1,a.2.2}
def rodCost (k : PortIndex) := (prices.get k).get
def mass (k : PortIndex) := ∑ e,rodCost k e
def bonds (k : PortIndex) : Terms 30 := all fun e : Rod=>
  weight (rodCost k e) (atom (.sq (co (labelAt e)) (witnessId ⟨e.val/3,by omega⟩)))
def shellTerms (k : PortIndex) : Terms 30 := all fun i : S=>all fun j : S=>
  weight (rr k i j) (atom (.scalar (shellSite i) (shellSite j)))++
  weight (-(ii k i j:ℚ)) (atom (.determinant (shellSite i) (shellSite j)))
def form (k : PortIndex) : Terms 30 :=
  weight (den.get k) (bonds k)++weight (-(mass k:ℚ)) (shellTerms k)++atom (.scalar (shellSite 0) (shellSite 0))
def checked (k : PortIndex) := pd (form k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem first : checked 0=true := by native_decide

theorem sums : ∀ k : PortIndex,0<mass k ∧ 0<den.get k ∧
    (∀ i,∑ j,rr k i j=0) ∧ (∀ j,∑ i,rr k i j=0) ∧
    (∀ i,∑ j,ii k i j=0) ∧ (∀ j,∑ i,ii k i j=0) := by native_decide

def raw (k : PortIndex) (z : S→Point) : ℝ := ∑ i,∑ j,((rr k i j:ℝ)*dot (z i) (z j)-(ii k i j:ℝ)*cross (z i) (z j))

theorem shift (k : PortIndex) (z : S→Point) (p : Point) : raw k (fun i=>vsub (z i) p)=raw k z := by
  obtain ⟨_,_,lr,rc,li,ic⟩:=sums k
  have R:=cancel (k:=fun i j=>(rr k i j:ℝ)) (fun i=>by exact_mod_cast lr i) (fun j=>by exact_mod_cast rc j)
    (fun i=> -dot (z i) p) (fun j=> -dot p (z j)) (dot p p)
  have I:=cancel (k:=fun i j=>(ii k i j:ℝ)) (fun i=>by exact_mod_cast li i) (fun j=>by exact_mod_cast ic j)
    (fun i=> -cross (z i) p) (fun j=> -cross p (z j)) (0:ℝ)
  have «local» (i j : S) :
      (rr k i j:ℝ)*dot (vsub (z i) p) (vsub (z j) p)-(ii k i j:ℝ)*cross (vsub (z i) p) (vsub (z j) p)=
      ((rr k i j:ℝ)*dot (z i) (z j)-(ii k i j:ℝ)*cross (z i) (z j))+
      (rr k i j:ℝ)*(-dot (z i) p + (-dot p (z j))+dot p p)-
      (ii k i j:ℝ)*(-cross (z i) p + (-cross p (z j))+0) := by dsimp [dot,cross,vsub];ring
  calc
    _=(raw k z+(∑ i,∑ j,(rr k i j:ℝ)*(-dot (z i) p + (-dot p (z j))+dot p p)))-
       (∑ i,∑ j,(ii k i j:ℝ)*(-cross (z i) p + (-cross p (z j))+0)) := by
          simp only [raw,«local»,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    _=_ := by rw [R,I];ring

theorem grounded (k : PortIndex) (z : V→Point) {r : ℝ}
    (legs : ∀ e : Rod,sqDist (z (co (labelAt e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    let z' := fun i=>vsub (z i) (z (shellSite 0))
    z' (shellSite 0)=(0,0) ∧ value z' (bonds k)≤(mass k:ℝ)*r^2 ∧
    value z' (shellTerms k)=raw k (fun i=>z (shellSite i)) := by
  let p:=z (shellSite 0)
  let z' := fun i=>vsub (z i) p
  have pin : z' (shellSite 0)=(0,0) := by ext <;> simp [z',p,vsub]
  have lengths (i j : V) : sqDist (z' i) (z' j)=sqDist (z i) (z j) := by dsimp [z',vsub,sqDist];ring
  have star : value z' (bonds k)≤(mass k:ℝ)*r^2 := by
    simp only [bonds,value_all,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_natCast,lengths]
    simp only [mass,Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_le_sum (fun e _=>mul_le_mul_of_nonneg_left (legs e) (Nat.cast_nonneg _))
  have term : value z' (shellTerms k)=raw k (fun i=>z (shellSite i)) := by
    simp only [shellTerms,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_intCast,Rat.cast_neg,
      neg_mul,←sub_eq_add_neg]
    change raw k (fun i=>z' (shellSite i))=raw k (fun i=>z (shellSite i))
    exact shift k (fun i=>z (shellSite i)) p
  exact ⟨pin,star,term⟩

theorem upper (k : PortIndex) (ok : checked k=true) (z : V→Point) {r : ℝ}
    (legs : ∀ e : Rod,sqDist (z (co (labelAt e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    raw k (fun i=>z (shellSite i))≤(den.get k:ℝ)*r^2 := by
  let z':=fun i=>vsub (z i) (z (shellSite 0))
  obtain ⟨pin,star,term⟩:=grounded k z legs
  change z' (shellSite 0)=(0,0) at pin
  change value z' (bonds k)≤(mass k:ℝ)*r^2 at star
  change value z' (shellTerms k)=raw k (fun i=>z (shellSite i)) at term
  have non:=nonnegative (L:=form k) ok z'
  simp only [form,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,pin,term,Rat.cast_neg,Rat.cast_natCast] at non
  have zero : dot (0,0) (0,0)=0 := by norm_num [dot]
  rw [zero,add_zero] at non
  have cash:=mul_le_mul_of_nonneg_left star (Nat.cast_nonneg (den.get k) : 0≤(den.get k:ℝ))
  have positive : 0<(mass k:ℝ) := by exact_mod_cast (sums k).1
  refine le_of_mul_le_mul_left ?_ positive
  nlinarith only [non,cash]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
def Fits {idx : Id} {U : Placement (gAt idx) r} (C : Drawing D Q U) := ∀ h,(faceAt h).image C.label∈onBlock D.labels.1 Q

theorem placed {idx : Id} {U : Placement (gAt idx) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (source : Fits C) : ∃ z : V→Point,(∀ i,z (shellSite i)=U.center (inside i)) ∧
      ∀ e : Rod,sqDist (z (co (labelAt e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2 := by
  have each (h : Fin 16) := D.face_rods M.covering (Finset.mem_filter.mp (source h)).1
  choose w hw cost using each
  let z : V→Point:=fun i=>if h : i.val<14 then Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (C.label ⟨i.val,h⟩))
    else Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (w ⟨i.val-14,by omega⟩)
  have co' (i) : z (co i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (C.label i)) := by simp [z,co,i.isLt]
  have wt (i) : z (witnessId i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (w i) := by simp [z,witnessId]
  have shell (i) : z (shellSite i)=U.center (inside i) := (co' (shellId i)).trans (C.shell i).symm
  have legs (e : Rod) : sqDist (z (co (labelAt e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2 := by
    let h : Fin 16:=⟨e.val/3,by omega⟩
    have sel : labelAt e∈faceAt h := by dsimp [labelAt,faceAt,h];split_ifs <;> simp
    rw [co',wt,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
    exact (cost h _ (Finset.mem_image_of_mem C.label sel)).1
  exact ⟨z,shell,legs⟩

theorem physical {idx : Id} {U : Placement (gAt idx) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d)
    (source : Fits C) (k : PortIndex) (ok : checked k=true) : raw k (fun i=>U.center (inside i))≤(den.get k:ℝ)*r^2 := by
  obtain ⟨z,shell,legs⟩:=placed C M source
  simpa only [shell] using upper k ok z legs

def Original (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop :=
  ∀ (idx : Id) (U : Placement (gAt idx) r) (C : Drawing D Q U), Fits C →
    raw 0 (fun i=>U.center (inside i))≤(den.get 0:ℝ)*r^2 ∧
    ∀ k,checked k=true → raw k (fun i=>U.center (inside i))≤(den.get k:ℝ)*r^2

theorem original (M : CappedMinimum 29 n r d) : Original D Q :=
  fun _ _ C fit=>⟨physical C M fit 0 first,fun k ok=>physical C M fit k ok⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port
