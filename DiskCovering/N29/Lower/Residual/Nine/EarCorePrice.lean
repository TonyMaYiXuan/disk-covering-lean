module

public import DiskCovering.N29.Lower.Residual.Nine.EarPatchCore
public import DiskCovering.N29.Lower.Residual.Nine.EarTightWindow

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice
open DiskCovering.N29.Lower.Residual.Receiver (deep)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action)
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (length)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form Fin.NatCast
open scoped BigOperators Classical

abbrev N := Fin 85
abbrev Tags := Fin 310
def embed (x : Node) : N := ⟨x.val,by omega⟩
def node (x : V) : N := if h : x.val<9 then embed (Snode ⟨x.val,h⟩) else ⟨69+(x.val-9),by omega⟩
def witness (j : Fin 13) : N := ⟨72+j.val,by omega⟩
def rod (p : Fin 3) (j : Fin 13) (k : Fin 3) : Terms 85 :=
  atom (.sq (witness j) (node (tip ((coreRows.get p).get j) k)))
def liftCell (c : Cell) : CellN 85 := ⟨lift embed c.form,c.radius,c.constant,c.signed⟩
def family (w : Slot→ℕ) (p : Fin 3) (i : Tags) : CellN 85 :=
  if h : i.val<271 then liftCell (accounts (1013/500) w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w) ⟨i.val,h⟩)
  else if h' : i.val<284 then
    let j : Fin 13:=⟨i.val-271,by omega⟩
    ⟨all (rod p j),3,0,false⟩
  else
    let j : Fin 13:=⟨(i.val-284)/2,by omega⟩;let k : Fin 2:=((i.val-284:ℕ):Fin 2)
    ⟨rod p j k.succ++weight (-1) (rod p j 0),0,0,true⟩
def price (v : Array ℤ) (i : Tags) : ℤ :=
  if i.val<271 then v.getD (13+i.val+(if i.val<185 then 0 else 26)) 0
  else if i.val<284 then v.getD (i.val-271) 0 else v.getD (198+(i.val-284)) 0

def check (w : Slot→ℕ) (p : Fin 3) (v : Array ℤ) :=
  let b:=family w p;let c:=price v
  decide (v.size=310 ∧ (faces w).length=26 ∧ realFaces w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) ∧ within w (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight.phases w)) &&
    (numeric c b && pd (combined (lift embed objective) c b))

noncomputable section

def extension (z : Node→Point) (u : Fin 3→Point) (w : Fin 13→Point) (x : N) : Point :=
  if h : x.val<69 then z ⟨x.val,h⟩
  else if _h' : x.val<72 then u ((x.val-69:ℕ):Fin 3)
  else w ⟨x.val-72,by omega⟩
@[simp] theorem ext_base (z : Node→Point) (u : Fin 3→Point) (w : Fin 13→Point) :
    extension z u w∘embed=z := by
  funext i
  have hi : (embed i).val<69 := i.isLt
  rw [Function.comp_apply,extension,dite_eq_left hi]
  exact congrArg z (Fin.ext (show (embed i).val=i.val from rfl))
@[simp] theorem ext_witness (z : Node→Point) (u : Fin 3→Point) (w : Fin 13→Point)
    (j : Fin 13) : extension z u w (witness j)=w j := by
  have h₁ : ¬(witness j).val<69 := by change ¬72+j.val<69;omega
  have h₂ : ¬(witness j).val<72 := by change ¬72+j.val<72;omega
  rw [extension,dite_eq_right h₁,dite_eq_right h₂]
  have eq : (⟨(witness j).val-72,by have h:=(witness j).isLt;omega⟩:Fin 13)=j := by
    apply Fin.ext
    change 72+j.val-72=j.val
    omega
  rw [eq]
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

theorem ext_vertex (K : Canonical B) (u : Fin 3→Fin n) (y w) (x : V) :
    extension (placement K y) (point K∘u) w (node x)=point K (label K u x) := by
  by_cases h : x.val<9
  · have b:=congrFun (ext_base (placement K y) (point K∘u) w) (Snode ⟨x.val,h⟩)
    simpa only [node,label,dite_eq_left h,Function.comp_apply,Snode,center_at,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atShell] using b
  · have lo : ¬69+(x.val-9)<69 := by omega
    have hi : 69+(x.val-9)<72 := by omega
    simp only [node,label,dite_eq_right h,extension,dite_eq_right lo,dite_eq_left hi,Function.comp_apply]
    exact congrArg (point K∘u) (congrArg (fun k : ℕ => (k:Fin 3)) (by omega))

private theorem valid_three {v : ℕ} (z : Fin v→Point) (r : ℝ) (a : Fin 3→Terms v)
    (h : ∀ k,value z (a k)≤r^2) : Valid z r ⟨all a,3,0,false⟩ := by
  have summed := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun k _=>h k)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at summed
  simpa only [Valid,value_all,Bool.false_eq_true,ite_false,Rat.cast_ofNat,Rat.cast_zero,add_zero] using summed

private theorem valid_difference {v : ℕ} (z : Fin v→Point) (r : ℝ) (a b : Terms v)
    (h : value z a=value z b) : Valid z r ⟨a++weight (-1) b,0,0,true⟩ := by
  simp only [Valid,value_append,value_weight,ite_true,Rat.cast_neg,Rat.cast_one,Rat.cast_zero,zero_mul,add_zero]
  linarith only [h]

theorem excludes (K : Canonical B) (data : CoreSites K) (meas : Measured K (1013/500))
    (v : Array ℤ) (test : check K.w data.phase v=true) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  obtain ⟨src,both⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨num,pd⟩:=Bool.and_eq_true_iff.mp both
  obtain ⟨_,_,real,cached⟩:=of_decide_eq_true src
  obtain ⟨y,base⟩:=feasible K _ meas _ _ real cached hc hu
  choose w bound using fun j=>DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular.face_data hc (data.faces j)
  let vtx:=fun i=>point K (data.deep i)
  let ws:=fun i=>DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 (w i)
  let z:=extension (placement K y) vtx ws
  have physical (j : Fin 13) (k : Fin 3) :
      value z (rod data.phase j k)≤r^2 ∧ value z (rod data.phase j k)=value z (rod data.phase j 0) := by
    have mem (a : Fin 3) : label K data.deep (tip ((coreRows.get data.phase).get j) a)∈
        (coreSites data.phase j).image (label K data.deep) := by
      apply Finset.mem_image_of_mem;fin_cases a <;> simp [tip,coreSites]
    simp only [z,rod,value_one,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,ext_witness,show vtx=point K∘data.deep by rfl,ext_vertex,point,ws,
      DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,sqDist_swap (w j)]
    exact ⟨(bound j).2.1 _ (mem k),(bound j).2.2 _ (mem k) _ (mem 0)⟩
  have vals (i : Tags) : Valid z r (family K.w data.phase i) := by
    unfold family
    split
    · simpa only [Valid,liftCell,eval_lift,z,ext_base] using base _
    split
    · let j : Fin 13 := ⟨i.val-271,by omega⟩
      exact valid_three z r (rod data.phase j) (fun k=>(physical j k).1)
    · let j : Fin 13 := ⟨(i.val-284)/2,by omega⟩
      let k : Fin 2 := ((i.val-284:ℕ):Fin 2)
      exact valid_difference z r _ _ (physical j k.succ).2
  apply expense z hc.1 hu vals num pd
  rw [eval_lift,show z∘embed=placement K y from ext_base _ _ _]
  exact physical_charge K y

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice
