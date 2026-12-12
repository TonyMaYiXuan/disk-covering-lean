module

public import DiskCovering.N29.Lower.Residual.Nine.EarLocalArea
public import DiskCovering.N29.Lower.Residual.Nine.EarLocalMoney
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalArea
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalMoney

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action)
open DiskCovering.N29.Lower.Residual.Receiver (edges shell)
open Geometry.Basic (cross length vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

private theorem leg_types : ∀ p : Key,∀ e∈extraEdges p,
    (e.1.isSome=true ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true) ∧ (e.2.isSome=true ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true) := by native_decide

theorem coordinate (K : Canonical B) (p : Data K) (y : Face→Point) (w : Fin (extraFaces p.key).length→Point)
    (a : Vertex) (ok : a.isSome=true ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p.key=true) :
    ext p.key (placement K y) (point K p.center) w (node a)=point K (baseLabel K p.center a) := by
  cases a with
  | none =>
    have flag : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p.key=true := by simpa using ok
    simp [ext,node,baseLabel,flag]
  | some s =>
    have eq:=congrFun (ext_embed p.key (placement K y) (point K p.center) w) (Snode s)
    simpa only [node,baseLabel,Option.elim_some,Function.comp_apply,Snode,center_at,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atShell] using eq

private theorem edge_cell (z : N→Point) (r : ℝ) (a : E) (h : value z a≤(2*r)^2) :
    Valid z r ⟨a,4,0,false⟩ := by
  simp only [Valid,Bool.false_eq_true,ite_false,Rat.cast_ofNat,Rat.cast_zero,add_zero]
  nlinarith only [h]

private theorem triangle_cell (z : N→Point) (r : ℝ) (a : Fin 3→E) (h : ∀ k,value z (a k)≤r^2) :
    Valid z r ⟨all a,3,0,false⟩ := by
  have summed := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun k _=>h k)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at summed
  simpa only [Valid,value_all,Bool.false_eq_true,ite_false,Rat.cast_ofNat,Rat.cast_zero,add_zero] using summed

private theorem difference_cell (z : N→Point) (r : ℝ) (a b : E) (h : value z a=value z b) :
    Valid z r ⟨a++weight (-1) b,0,0,true⟩ := by
  simp only [Valid,value_append,value_weight,ite_true,Rat.cast_neg,Rat.cast_one,Rat.cast_zero,zero_mul,add_zero]
  linarith only [h]

set_option maxHeartbeats 500000 in
theorem excludes (K : Canonical B) (T : Orientation D.labels) (full : Q=Finset.univ \ positiveOwners d)
    (hn : n=29) (hc : covers n d r) (cap : r≤(Root.cap:ℝ)) (ok : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex.accounting K.w) (rimmed : border K.w)
    (caps : Measured K (1013/500)) (p : Data K) (v : Array ℤ) (checked : paid p.key K.w v=true) : False := by
  obtain ⟨src,both⟩:=Bool.and_eq_true_iff.mp checked
  obtain ⟨cash,psd⟩:=Bool.and_eq_true_iff.mp both
  obtain ⟨_,_,real,cached⟩:=of_decide_eq_true src
  obtain ⟨y,base⟩:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.feasible K _ caps _ _ real cached hc cap
  choose w spec using fun j=>DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular.face_data hc (Finset.mem_filter.mp (p.faces j)).1
  let u:=fun j=>DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 (w j)
  let z:=ext p.key (placement K y) (point K p.center) u
  have rods (j : Fin (extraFaces p.key).length) (k : Fin 3) :
      value z (ax p.key j k)≤r^2 ∧ value z (ax p.key j k)=value z (ax p.key j 0) := by
    let t:=(extraFaces p.key).get j
    have mem (k : Fin 3) : baseLabel K p.center (corner t k)∈triangle K p.center t := by fin_cases k <;> simp [triangle,corner]
    simp only [ax,value_one,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,z,ext_wn p.key p.shapeOK]
    rw [coordinate K p y u _ (face_typed p.key j k),coordinate K p y u _ (face_typed p.key j 0)]
    simp only [point,u,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,sqDist_swap (w j)]
    exact ⟨(spec j).2.1 _ (mem k),(spec j).2.2 _ (mem k) _ (mem 0)⟩
  have rail (e : Vertex×Vertex) (he : e∈extraEdges p.key) : value z (edgeN e)≤(2*r)^2 := by
    simp only [edgeN,value_one,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,z]
    rw [coordinate K p y u _ (leg_types p.key e he).1,coordinate K p y u _ (leg_types p.key e he).2]
    simpa only [point,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient] using p.edges e he
  have individual (j : Fin (extraFaces p.key).length) :
      let t := (extraFaces p.key).get j;let L:=baseLabel K p.center
      value z (triN t)=orient (point K (L t.1)) (point K (L t.2.1)) (point K (L t.2.2))/2 := by
    let t := (extraFaces p.key).get j
    have a:=coordinate K p y u _ (face_typed p.key j 0)
    have b:=coordinate K p y u _ (face_typed p.key j 1)
    have c:=coordinate K p y u _ (face_typed p.key j 2)
    change z (node t.1)=point K (baseLabel K p.center t.1) at a
    change z (node t.2.1)=point K (baseLabel K p.center t.2.1) at b
    change z (node t.2.2)=point K (baseLabel K p.center t.2.2) at c
    let L := baseLabel K p.center
    change value z (triN t)=orient (point K (L t.1)) (point K (L t.2.1)) (point K (L t.2.2))/2
    simp only [triN,detN,value_weight,value_append,value_one,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,a,b,c]
    dsimp [orient,cross,vsub];push_cast;ring
  have residual : shell K-value z (addedArea p.key)≤((13:ℝ)-(extraFaces p.key).length)*(faceCap:ℝ)*r^2 := by
    simpa only [addedArea,value_all,individual] using allowance K T full hn hc ok rimmed p
  have extra (i : ℕ) : Valid z r (extraCell p.key i) := by
    dsimp only [extraCell]
    split
    · exact edge_cell z r _ (rail _ ((extraEdges p.key).get_mem _))
    split
    · exact triangle_cell z r _ (fun k=>(rods _ k).1)
    split
    · have sh:=(measurable K y).2.1
      simpa only [Valid,cut,ite_false,Bool.false_eq_true,value_append,eval_lift,z,ext_embed,value_weight,sh,
        Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,
        Rat.cast_one,Rat.cast_zero,neg_one_mul,add_zero,sub_eq_add_neg] using residual
    split
    · exact difference_cell z r _ _ (rods _ _).2
    · simpa only [Valid,z,ite_true,Rat.cast_zero,zero_mul,add_zero] using
        zero_pad p.key p.shapeOK (placement K y) (point K p.center) u
  have complete (i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.Tags p.key) : Valid z r (family p.key (baseCells K.w) i) := by
    unfold family;split
    · simpa only [z,liftCell,Valid,baseCells,eval_lift,ext_embed] using base _
    · exact extra _
  apply expense z hc.1 cap complete cash psd
  rw [eval_lift,show z∘embed=placement K y from ext_embed _ _ _ _]
  exact physical_charge K y

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
