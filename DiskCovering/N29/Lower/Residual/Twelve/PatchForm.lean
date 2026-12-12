module

public import DiskCovering.N29.Lower.Residual.Twelve.PatchKernel
public import DiskCovering.N29.Lower.Residual.Twelve.PatchSites
public import DiskCovering.Energy.Schur.HermitianSchur

public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open Bridge.Receiver.BridgeLeaf (Slot)
open DiskCovering.N29.Lower.Residual.Receiver (edges prices shell weights)
open Geometry.Basic (dot length)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def weightAt (p : Key) (i : Tags p) : ℤ :=
  let nx := lengthExtra p
  let h := (extraFaces p).length
  let weights := prices (patchIndex p)
  if i.val<271 then weights.getD (nx+i.val+(if i.val<185 then 0 else 2*h)) 0
  else if i.val-271<nx then weights.getD (i.val-271) 0
  else if i.val-271<nx+2*h then weights.getD (185+(i.val-271)) 0
  else 1

def ext (p : Key) (z : Node→Point) (x : Point) (w : Fin (extraFaces p).length→Point) (i : N) :=
  if h : i.val<69 then z ⟨i.val,h⟩
  else if i.val=69 ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true then x
  else if h : i.val-off p<(extraFaces p).length then w ⟨i.val-off p,h⟩ else (0,0)
@[simp] theorem ext_embed (p : Key) (z : Node→Point) (x : Point) (w : Fin (extraFaces p).length→Point) :
    ext p z x w∘embed=z := by funext i;simp [ext,embed,i.isLt]
theorem ext_wn (p : Key) (shapeOK : shape p=true) (z : Node→Point) (x : Point) (w : Fin (extraFaces p).length→Point)
    (j : Fin (extraFaces p).length) : ext p z x w (wn p j)=w j := by
  have hj := j.isLt
  have hi := (of_decide_eq_true shapeOK).2.1
  have hp : off p=69 ∨ off p=70 := by unfold off;split <;> simp
  have id : (wn p j).val=off p+j.val := by
    rw [wn,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have no : ¬(off p+j.val=69 ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true) := by rintro ⟨a,b⟩;simp only [off,b,ite_true] at a;omega
  simp [ext,id,show ¬off p+j.val<69 by omega,no,j.isLt]

theorem zero_pad (p : Key) (shapeOK : shape p=true) (z : Node→Point) (x : Point) (w : Fin (extraFaces p).length→Point) :
    value (ext p z x w) (pad p)=0 := by
  simp only [pad,value_all]
  apply Finset.sum_eq_zero
  intro i _
  split
  next h =>
    have pos := (of_decide_eq_true shapeOK).1
    change off p+(extraFaces p).length≤ i.val at h
    have lo : 69≤off p := by unfold off;split <;> decide
    have no : ¬(i.val=69 ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true) := by omega
    have zero : ext p z x w i=(0,0) := by simp [ext,show ¬i.val<69 by omega,no,
      show ¬i.val-off p<(extraFaces p).length by omega]
    simp [value_one,Form.Atom.value,zero,Geometry.Basic.dot]
  next => rfl

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

theorem ext_node (K : CanonicalAnnulus Y) (p : Key) (z : Face→Point) (x : Point)
    (w : Fin (extraFaces p).length→Point) (v : Vertex)
    (ok : v.isSome=true ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true) :
    ext p (place K z) x w (node v)=sites K x v := by
  cases v with
  | none =>
    have flag : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true := by simpa using ok
    simp [ext,node,sites,flag]
  | some s =>
    have liftSite : ext p (place K z) x w (embed (Snode s))=place K z (Snode s) :=
      congrFun (ext_embed p (place K z) x w) (Snode s)
    change ext p (place K z) x w (embed (Snode s))=realSite K (K.s s)
    rw [liftSite]
    simpa only [Snode,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.shell] using center_at K z (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V s)

private theorem edge_typed (p : Key) {e : Vertex×Vertex} (he : e∈extraEdges p) :
    (e.1.isSome=true ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true) ∧ (e.2.isSome=true ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true) := by
  by_cases f : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true
  · exact ⟨Or.inr f,Or.inr f⟩
  · simp only [extraEdges,ite_eq_right f,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [sh]

theorem face_typed (p : Key) (j : Fin (extraFaces p).length) (k : Fin 3) :
    (corner ((extraFaces p).get j) k).isSome=true ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true := by
  by_cases f : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true
  · exact Or.inr f
  · have h := (extraFaces p).get_mem j
    simp only [extraFaces,ite_eq_right f,List.mem_singleton] at h
    change (extraFaces p).get j=(sh (start p),sh (start p+1),sh (start p+2)) at h
    rw [h]
    fin_cases k <;> exact Or.inl rfl

theorem patch_valid (K : CanonicalAnnulus Y) (T : Orientation A.labels) (_caps : ThreeCaps K T)
    (p : Key) (shapeOK : shape p=true) (z : Face→Point) (x : Point) (w : Fin (extraFaces p).length→Point)
    (real : Input K p x w)
    (residual : shellPoly K-value (ext p (place K z) x w) (addedArea p)≤
        ((13:ℝ)-(extraFaces p).length)*(faceCap:ℝ)*r^2) (u : ℕ) : Valid (ext p (place K z) x w) r (extraCell p u) := by
  let v := ext p (place K z) x w
  have rods (j : Fin (extraFaces p).length) (k : Fin 3) : value v (ax p j k)≤r^2 ∧ value v (ax p j k)=value v (ax p j 0) := by
    simpa only [ax,value_one,Form.Atom.value,v,ext_wn p shapeOK,ext_node K p z x w _ (face_typed p j k),
        ext_node K p z x w _ (face_typed p j 0)] using real.2 j k
  have eR (e : Vertex×Vertex) (he : e∈extraEdges p) : value v (edgeN e)≤(2*r)^2 := by
    simpa only [edgeN,value_one,Form.Atom.value,v,ext_node K p z x w _ (edge_typed p he).1,
      ext_node K p z x w _ (edge_typed p he).2] using real.1 e he
  unfold extraCell
  dsimp only
  split
  · rename_i h
    let e := (extraEdges p).get ⟨u,h⟩
    have bound := eR e ((extraEdges p).get_mem ⟨u,h⟩)
    simp only [Valid,Bool.false_eq_true,ite_false,Rat.cast_zero,Rat.cast_ofNat,add_zero]
    change value v (edgeN e)≤4*r^2
    nlinarith only [bound]
  split
  · have H (j : Fin (extraFaces p).length) := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (rods j k).1)
    simpa [Valid,value_all] using H _
  split
  · have shp := (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.area_values K T z).2.1
    simpa only [Valid,cut,ite_false,Bool.false_eq_true,value_append,eval_lift,ext_embed,value_weight,
      shp,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one,
      neg_one_mul,Rat.cast_add,Rat.cast_zero,add_zero,sub_eq_add_neg] using residual
  split
  · let t := u-((extraEdges p).length+(extraFaces p).length+1)
    let j : Fin (extraFaces p).length := ⟨t/2,by dsimp only [t]; omega⟩
    let k : Fin 2 := (t:Fin 2)
    have same := (rods j k.succ).2
    simp only [Valid,ite_true,Rat.cast_zero,zero_mul,add_zero,value_append,value_weight,
      Rat.cast_neg,Rat.cast_one,neg_one_mul]
    change value v (ax p j k.succ)+ -value v (ax p j 0)=0
    rw [same,add_neg_cancel]
  · simp [Valid,zero_pad p shapeOK]

end

section

@[no_expose] def localOffArr : Vector ℕ 282 := Vector.ofFn off

theorem localOffArr_get (p : Key) : localOffArr.get p = off p := by
  change (Vector.ofFn off)[p.val] = off p
  rw [Vector.getElem_ofFn]

@[no_expose] def localEdges (p : Key) : Array (ℕ × ℕ) :=
  ((extraEdges p).map fun e => ((node e.1).val, (node e.2).val)).toArray

@[no_expose] def localEdgesArr : Vector (Array (ℕ × ℕ)) 282 := Vector.ofFn localEdges

theorem localEdgesArr_size (p : Key) : (localEdgesArr.get p).size = (extraEdges p).length := by
  change (Vector.ofFn localEdges)[p.val].size = _
  rw [Vector.getElem_ofFn, localEdges, List.size_toArray, List.length_map]

theorem localEdgesArr_getD (p : Key) (u : ℕ) (hu : u < (extraEdges p).length) :
    (localEdgesArr.get p).getD u (0, 0) =
      ((node ((extraEdges p).get ⟨u, hu⟩).1).val, (node ((extraEdges p).get ⟨u, hu⟩).2).val) := by
  change (Vector.ofFn localEdges)[p.val].getD u (0, 0) = _
  rw [Vector.getElem_ofFn, localEdges, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_map, List.getElem?_eq_getElem hu, Option.map_some, Option.getD_some]
  rfl

theorem localEdgesArr_lt (p : Key) : ∀ u (_hu : u < (localEdgesArr.get p).size),
    ((localEdgesArr.get p).getD u (0, 0)).1 < 74 ∧ ((localEdgesArr.get p).getD u (0, 0)).2 < 74 := by
  intro u hu
  have hu' : u < (extraEdges p).length := by simpa only [localEdgesArr_size] using hu
  rw [localEdgesArr_getD p u hu']
  exact ⟨(node _).isLt, (node _).isLt⟩

@[no_expose] def localFaces (p : Key) : Array (ℕ × ℕ × ℕ) :=
  ((extraFaces p).map fun f => ((node f.1).val, (node f.2.1).val, (node f.2.2).val)).toArray

@[no_expose] def localFacesArr : Vector (Array (ℕ × ℕ × ℕ)) 282 := Vector.ofFn localFaces

theorem localFacesArr_size (p : Key) : (localFacesArr.get p).size = (extraFaces p).length := by
  change (Vector.ofFn localFaces)[p.val].size = _
  rw [Vector.getElem_ofFn, localFaces, List.size_toArray, List.length_map]

theorem localFacesArr_getD (p : Key) (j : ℕ) (hj : j < (extraFaces p).length) :
    (localFacesArr.get p).getD j (0, 0, 0) =
      ((node ((extraFaces p).get ⟨j, hj⟩).1).val,
       (node ((extraFaces p).get ⟨j, hj⟩).2.1).val,
       (node ((extraFaces p).get ⟨j, hj⟩).2.2).val) := by
  change (Vector.ofFn localFaces)[p.val].getD j (0, 0, 0) = _
  rw [Vector.getElem_ofFn, localFaces, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  rfl

theorem localFacesArr_lt (p : Key) : ∀ j (_hj : j < (localFacesArr.get p).size),
    ((localFacesArr.get p).getD j (0, 0, 0)).1 < 74 ∧
    ((localFacesArr.get p).getD j (0, 0, 0)).2.1 < 74 ∧
    ((localFacesArr.get p).getD j (0, 0, 0)).2.2 < 74 := by
  intro j hj
  have hj' : j < (extraFaces p).length := by simpa only [localFacesArr_size] using hj
  rw [localFacesArr_getD p j hj']
  exact ⟨(node _).isLt, (node _).isLt, (node _).isLt⟩

theorem localOff_add_le (p : Key) (hp : shape p = true) : off p + (extraFaces p).length ≤ 74 := by
  have h1 : off p ≤ 70 := by unfold off; split_ifs <;> decide
  have h2 : (extraFaces p).length ≤ 4 := (of_decide_eq_true hp).2.1
  omega

theorem checkNumericLocal_eq_of_base (p : Key) (cArr : Array ℤ) (c : Tags p → ℤ)
    (hc : ∀ e : Tags p, cArr.getD e.val 0 = c e)
    (base : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags → DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Cell) (ph : Vector Phase 136) (phInt : Array Lower.NativeKernel.Q)
    (loss r43 r44 r45 lFace : Lower.NativeKernel.Q)
    (hloss : 0 < loss.den) (hr43 : 0 < r43.den) (hr44 : 0 < r44.den) (hr45 : 0 < r45.den)
    (hlFace : 0 < lFace.den)
    (hphDen : ∀ k : Fin 136, 0 < (phInt.getD k.val Lower.NativeKernel.Q.zero).den)
    (hphRat : ∀ k : Fin 136,
      Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) = (ph.get k).intercept)
    (hSign : ∀ i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags, (base i).signed = decide (185 ≤ i.val))
    (hRad : ∀ i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags, (base i).radius =
      if i.val < 17 then 2
      else if i.val < 43 then 3
      else if i.val = 43 then Lower.Classification.NativeBridge.toRat r43
      else if i.val = 44 then Lower.Classification.NativeBridge.toRat r44
      else if i.val = 45 then Lower.Classification.NativeBridge.toRat r45
      else if i.val = 46 then Lower.Classification.NativeBridge.toRat loss - 22 * Lower.Classification.NativeBridge.toRat lFace
      else if i.val = 47 then Lower.Classification.NativeBridge.toRat loss - 13 * Lower.Classification.NativeBridge.toRat lFace
      else if i.val = 48 then Lower.Classification.NativeBridge.toRat loss - 9 * Lower.Classification.NativeBridge.toRat lFace
      else 0)
    (hConst : ∀ i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags, (base i).constant =
      if _ : i.val < 49 then 0
      else if _ : i.val < 185 then (ph.get ⟨i.val - 49, by omega⟩).intercept
      else if i.val < 254 then 0
      else 1) :
    Lower.NativeKernel.EarArea.checkNumericLocal cArr DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ loss r43 r44 r45 lFace
        DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fCapQ phInt (extraEdges p).length (extraFaces p).length =
      DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.numeric c (family p base) := by
  apply Bool.eq_iff_iff.mpr
  unfold Lower.NativeKernel.EarArea.checkNumericLocal DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.numeric
  dsimp only
  set eLen := (extraEdges p).length
  set hLen := (extraFaces p).length
  set cCut := cArr.getD (271 + eLen + hLen) 0
  set extraRadQ := Lower.NativeKernel.Q.mul ⟨cCut * (13 - (hLen : ℤ)), 1⟩ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fCapQ
  have hexDen : 0 < extraRadQ.den := Lower.Classification.NativeBridge.mul_den_pos _ _
  have hexRat : Lower.Classification.NativeBridge.toRat extraRadQ =
      (c ⟨271 + eLen + hLen, by unfold lengthExtra; omega⟩ : ℚ) *
        (((13 : ℚ) - (hLen : ℚ)) * faceCap) := by
    have h1 : (⟨cCut * (13 - (hLen : ℤ)), 1⟩ : Lower.NativeKernel.Q).den = 1 := rfl
    have hm := Lower.Classification.NativeBridge.toRat_mul (by rw [h1]; decide) DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fCapQ_den_pos
    change Lower.Classification.NativeBridge.toRat extraRadQ = _ at hm
    rw [hm, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fCapQ_toRat]
    unfold Lower.Classification.NativeBridge.toRat
    dsimp only [cCut]
    rw [hc ⟨271 + eLen + hLen, by unfold lengthExtra; omega⟩]
    push_cast
    ring
  have hExtraInt :
      (Lower.NativeKernel.EarArea.sumWeightedC cArr 271 (271 + eLen) 4
          (Lower.NativeKernel.EarArea.sumWeightedC cArr (271 + eLen) (271 + eLen + hLen) 3 0) : ℚ) =
        (∑ u : Fin eLen, 4 * (c ⟨271 + u.val, by unfold lengthExtra; omega⟩ : ℚ)) +
        (∑ j : Fin hLen, 3 * (c ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩ : ℚ)) := by
    rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sumWeightedC_shift_eq cArr 271 eLen 4 _]
    have hF := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sumWeightedC_shift_eq cArr (271 + eLen) hLen 3 0
    rw [show (271 + eLen) + hLen = 271 + eLen + hLen by omega] at hF
    rw [hF, Int.cast_zero, zero_add]
    have hE' : (∑ u : Fin eLen, ((4 : ℤ) : ℚ) * (cArr.getD (271 + u.val) 0 : ℚ)) =
        ∑ u : Fin eLen, 4 * (c ⟨271 + u.val, by unfold lengthExtra; omega⟩ : ℚ) :=
      Finset.sum_congr rfl fun u _ => by rw [hc ⟨271 + u.val, by unfold lengthExtra; omega⟩]; push_cast; rfl
    have hF' : (∑ j : Fin hLen, ((3 : ℤ) : ℚ) * (cArr.getD (271 + eLen + j.val) 0 : ℚ)) =
        ∑ j : Fin hLen, 3 * (c ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩ : ℚ) :=
      Finset.sum_congr rfl fun j _ => by
        rw [hc ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩]; push_cast; rfl
    rw [hE', hF', add_comm]
  have hfamSigned : ∀ e : Tags p, (family p base e).signed = false ↔ e.val < 185 ∨ (271 ≤ e.val ∧ e.val < 271 + eLen + hLen + 1) := by
    intro e
    unfold family
    by_cases h271 : e.val < 271
    · rw [dite_eq_left h271]
      dsimp only [liftCell]
      rw [hSign ⟨e.val, h271⟩]
      by_cases h185 : e.val < 185 <;> simp [h185, show ¬ (271 ≤ e.val) by omega]
    · rw [dite_eq_right h271]
      unfold extraCell
      dsimp only
      by_cases ha : e.val - 271 < eLen
      · rw [dite_eq_left ha]
        simp [show ¬ e.val < 185 by omega, show 271 ≤ e.val by omega, show e.val < 271 + eLen + hLen + 1 by omega]
      · rw [dite_eq_right ha]
        by_cases hb : e.val - 271 < eLen + hLen
        · rw [dite_eq_left hb]
          simp [show ¬ e.val < 185 by omega, show 271 ≤ e.val by omega, show e.val < 271 + eLen + hLen + 1 by omega]
        · rw [dite_eq_right hb]
          by_cases hc' : e.val - 271 = eLen + hLen
          · rw [dite_eq_left hc']
            simp [cut, show ¬ e.val < 185 by omega, show 271 ≤ e.val by omega, show e.val < 271 + eLen + hLen + 1 by omega]
          · rw [dite_eq_right hc']
            by_cases hd : e.val - 271 < eLen + hLen + 1 + 2 * hLen
            · rw [dite_eq_left hd]
              simp [show ¬ e.val < 185 by omega, show ¬ e.val < 271 + eLen + hLen + 1 by omega]
            · rw [dite_eq_right hd]
              simp [show ¬ e.val < 185 by omega, show ¬ e.val < 271 + eLen + hLen + 1 by omega]
  have hSignIff :
      (Lower.NativeKernel.Simplex.allRangeFrom 0 185 (fun e => decide (0 ≤ cArr.getD e 0)) &&
       Lower.NativeKernel.Simplex.allRangeFrom 271 (eLen + hLen + 1) (fun e => decide (0 ≤ cArr.getD e 0))) = true ↔
      (∀ e : Tags p, (family p base e).signed = false → 0 ≤ c e) := by
    rw [Bool.and_eq_true_iff, Lower.Classification.NativeBridge.allRangeFrom_eq_true 0 185 _,
        Lower.Classification.NativeBridge.allRangeFrom_eq_true 271 (eLen + hLen + 1) _]
    constructor
    · intro ⟨hA, hB⟩ e he
      rcases (hfamSigned e).mp he with h185 | ⟨hlo, hhi⟩
      · rw [← hc e]
        exact of_decide_eq_true (hA e.val (Nat.zero_le _) h185)
      · rw [← hc e]
        exact of_decide_eq_true (hB e.val hlo (by omega))
    · intro h
      refine ⟨fun e _ he => ?_, fun e hlo hhi => ?_⟩
      · have het : e < 271 + lengthExtra p + 2 * hLen + 1 := by omega
        have he' := h ⟨e, het⟩ ((hfamSigned ⟨e, het⟩).mpr (Or.inl he))
        rw [← hc ⟨e, het⟩] at he'
        exact decide_eq_true he'
      · have het : e < 271 + lengthExtra p + 2 * hLen + 1 := by unfold lengthExtra; omega
        have hhi' : (⟨e, het⟩ : Tags p).val < 271 + eLen + hLen + 1 := by dsimp only; omega
        have he' := h ⟨e, het⟩ ((hfamSigned ⟨e, het⟩).mpr (Or.inr ⟨hlo, hhi'⟩))
        rw [← hc ⟨e, het⟩] at he'
        exact decide_eq_true he'
  have hRate :
      DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rate c (family p base) =
        (Lower.NativeKernel.EarArea.sumWeightedC cArr 271 (271 + eLen) 4
            (Lower.NativeKernel.EarArea.sumWeightedC cArr (271 + eLen) (271 + eLen + hLen) 3 0) : ℚ) +
          Lower.Classification.NativeBridge.toRat extraRadQ +
        (∑ i : Fin 17, 2 * (cArr.getD i.val 0 : ℚ)) +
        (∑ j : Fin 26, 3 * (cArr.getD (17 + j.val) 0 : ℚ)) +
        (cArr.getD 43 0 : ℚ) * Lower.Classification.NativeBridge.toRat r43 +
        (cArr.getD 44 0 : ℚ) * Lower.Classification.NativeBridge.toRat r44 +
        (cArr.getD 45 0 : ℚ) * Lower.Classification.NativeBridge.toRat r45 +
        ((cArr.getD 46 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss - 22 * Lower.Classification.NativeBridge.toRat lFace) +
         (cArr.getD 47 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss - 13 * Lower.Classification.NativeBridge.toRat lFace) +
         (cArr.getD 48 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss - 9 * Lower.Classification.NativeBridge.toRat lFace)) := by
    rw [hExtraInt, hexRat]
    unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rate
    let fR : Fin (271 + (eLen + hLen + 1) + 2 * hLen + 1) → ℚ := fun e =>
      (c (Fin.cast (by unfold lengthExtra; omega) e) : ℚ) * (family p base (Fin.cast (by unfold lengthExtra; omega) e)).radius
    have hcast : (∑ e : Tags p, (c e : ℚ) * (family p base e).radius) = ∑ e, fR e :=
      Fintype.sum_equiv (finCongr (by unfold lengthExtra; omega)) _ _ fun _ => rfl
    rw [hcast, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sum_fin_blocks_local eLen hLen fR]
    have hb271 : (∑ i : Fin 271, fR ⟨i.val, by omega⟩) =
        ∑ i : Fin 271, (cArr.getD i.val 0 : ℚ) * (base i).radius := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [fR, Fin.cast]
      rw [hc ⟨i.val, by unfold lengthExtra; omega⟩]
      have hfam : (family p base ⟨i.val, by unfold lengthExtra; omega⟩).radius = (base i).radius := by
        unfold family; dsimp only; rw [dite_eq_left i.isLt]; rfl
      rw [hfam]
    rw [hb271, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sum_fin_blocks_271 (fun i : Fin 271 => (cArr.getD i.val 0 : ℚ) * (base i).radius)]
    have ha : (∑ i : Fin 17, (cArr.getD i.val 0 : ℚ) * (base ⟨i.val, by omega⟩).radius) =
        ∑ i : Fin 17, 2 * (cArr.getD i.val 0 : ℚ) :=
      Finset.sum_congr rfl fun i _ => by rw [hRad]; dsimp only; rw [ite_eq_left i.isLt]; ring
    have hb' : (∑ j : Fin 26, (cArr.getD (17 + j.val) 0 : ℚ) * (base ⟨17 + j.val, by omega⟩).radius) =
        ∑ j : Fin 26, 3 * (cArr.getD (17 + j.val) 0 : ℚ) :=
      Finset.sum_congr rfl fun j _ => by
        rw [hRad]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    have h43 : (base ⟨43, by omega⟩).radius = Lower.Classification.NativeBridge.toRat r43 := by
      rw [hRad]; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have h44 : (base ⟨44, by omega⟩).radius = Lower.Classification.NativeBridge.toRat r44 := by
      rw [hRad]; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have h45 : (base ⟨45, by omega⟩).radius = Lower.Classification.NativeBridge.toRat r45 := by
      rw [hRad]; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have h46 : (base ⟨46, by omega⟩).radius = Lower.Classification.NativeBridge.toRat loss - 22 * Lower.Classification.NativeBridge.toRat lFace := by
      rw [hRad]; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have h47 : (base ⟨47, by omega⟩).radius = Lower.Classification.NativeBridge.toRat loss - 13 * Lower.Classification.NativeBridge.toRat lFace := by
      rw [hRad]; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have h48 : (base ⟨48, by omega⟩).radius = Lower.Classification.NativeBridge.toRat loss - 9 * Lower.Classification.NativeBridge.toRat lFace := by
      rw [hRad]; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have hc' : (∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) * (base ⟨49 + k.val, by omega⟩).radius) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have h0 : (base ⟨49 + k.val, by omega⟩).radius = 0 := by
          rw [hRad]; dsimp only; repeat rw [ite_eq_right (by omega)]
        rw [h0, mul_zero]
    have hd' : (∑ m : Fin 52, (cArr.getD (185 + m.val) 0 : ℚ) * (base ⟨185 + m.val, by omega⟩).radius) = 0 :=
      Finset.sum_eq_zero fun m _ => by
        have h0 : (base ⟨185 + m.val, by omega⟩).radius = 0 := by
          rw [hRad]; dsimp only; repeat rw [ite_eq_right (by omega)]
        rw [h0, mul_zero]
    have he' : (∑ i : Fin 17, (cArr.getD (237 + i.val) 0 : ℚ) * (base ⟨237 + i.val, by omega⟩).radius) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have h0 : (base ⟨237 + i.val, by omega⟩).radius = 0 := by
          rw [hRad]; dsimp only; repeat rw [ite_eq_right (by omega)]
        rw [h0, mul_zero]
    have hf' : (∑ i : Fin 17, (cArr.getD (254 + i.val) 0 : ℚ) * (base ⟨254 + i.val, by omega⟩).radius) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have h0 : (base ⟨254 + i.val, by omega⟩).radius = 0 := by
          rw [hRad]; dsimp only; repeat rw [ite_eq_right (by omega)]
        rw [h0, mul_zero]
    have hE' : (∑ u : Fin eLen, fR ⟨271 + u.val, by omega⟩) =
        ∑ u : Fin eLen, 4 * (c ⟨271 + u.val, by unfold lengthExtra; omega⟩ : ℚ) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [fR, Fin.cast]
      have hr : (family p base ⟨271 + u.val, by unfold lengthExtra; omega⟩).radius = 4 := by
        unfold family; dsimp only; rw [dite_eq_right (by omega)]
        unfold extraCell; dsimp only; rw [Nat.add_sub_cancel_left, dite_eq_left u.isLt]
      rw [hr]; ring
    have hF' : (∑ j : Fin hLen, fR ⟨271 + eLen + j.val, by omega⟩) =
        ∑ j : Fin hLen, 3 * (c ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩ : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [fR, Fin.cast]
      have hr : (family p base ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩).radius = 3 := by
        unfold family; dsimp only; rw [dite_eq_right (by omega)]
        unfold extraCell; dsimp only
        rw [show 271 + eLen + j.val - 271 = eLen + j.val by omega,
            dite_eq_right (by omega), dite_eq_left (by omega)]
      rw [hr]; ring
    have hCut' : fR ⟨271 + eLen + hLen, by omega⟩ =
        (c ⟨271 + eLen + hLen, by unfold lengthExtra; omega⟩ : ℚ) * (((13 : ℚ) - (hLen : ℚ)) * faceCap) := by
      dsimp only [fR, Fin.cast]
      have hr : (family p base ⟨271 + eLen + hLen, by unfold lengthExtra; omega⟩).radius =
          ((13 : ℚ) - (hLen : ℚ)) * faceCap := by
        unfold family; dsimp only; rw [dite_eq_right (by omega)]
        unfold extraCell; dsimp only
        rw [show 271 + eLen + hLen - 271 = eLen + hLen by omega,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]; rfl
      rw [hr]
    have hEq' : (∑ t : Fin (2 * hLen), fR ⟨271 + eLen + hLen + 1 + t.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        dsimp only [fR, Fin.cast]
        have hr : (family p base ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩).radius = 0 := by
          unfold family; dsimp only; rw [dite_eq_right (by omega)]
          unfold extraCell; dsimp only
          rw [show 271 + eLen + hLen + 1 + t.val - 271 = eLen + hLen + 1 + t.val by omega,
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        rw [hr, mul_zero]
    have hPad' : fR ⟨271 + eLen + hLen + 1 + 2 * hLen, by omega⟩ = 0 := by
      dsimp only [fR, Fin.cast]
      have hr : (family p base ⟨271 + eLen + hLen + 1 + 2 * hLen, by unfold lengthExtra; omega⟩).radius = 0 := by
        unfold family; dsimp only; rw [dite_eq_right (by omega)]
        unfold extraCell; dsimp only
        rw [show 271 + eLen + hLen + 1 + 2 * hLen - 271 = eLen + hLen + 1 + 2 * hLen by omega,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      rw [hr, mul_zero]
    rw [ha, hb', h43, h44, h45, h46, h47, h48, hc', hd', he', hf', hE', hF', hCut', hEq', hPad']
    ring
  have hFee :
      DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fee c (family p base) =
        (∑ i : Fin 17, (cArr.getD (254 + i.val) 0 : ℚ)) +
        (∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) *
          Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero)) := by
    unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fee
    let fF : Fin (271 + (eLen + hLen + 1) + 2 * hLen + 1) → ℚ := fun e =>
      (c (Fin.cast (by unfold lengthExtra; omega) e) : ℚ) * (family p base (Fin.cast (by unfold lengthExtra; omega) e)).constant
    have hcast : (∑ e : Tags p, (c e : ℚ) * (family p base e).constant) = ∑ e, fF e :=
      Fintype.sum_equiv (finCongr (by unfold lengthExtra; omega)) _ _ fun _ => rfl
    rw [hcast, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sum_fin_blocks_local eLen hLen fF]
    have hb271 : (∑ i : Fin 271, fF ⟨i.val, by omega⟩) =
        ∑ i : Fin 271, (cArr.getD i.val 0 : ℚ) * (base i).constant := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [fF, Fin.cast]
      rw [hc ⟨i.val, by unfold lengthExtra; omega⟩]
      have hfam : (family p base ⟨i.val, by unfold lengthExtra; omega⟩).constant = (base i).constant := by
        unfold family; dsimp only; rw [dite_eq_left i.isLt]; rfl
      rw [hfam]
    rw [hb271, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sum_fin_blocks_271 (fun i : Fin 271 => (cArr.getD i.val 0 : ℚ) * (base i).constant)]
    have ha : (∑ i : Fin 17, (cArr.getD i.val 0 : ℚ) * (base ⟨i.val, by omega⟩).constant) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hConst]; dsimp only; rw [dite_eq_left (by omega), mul_zero]
    have hb' : (∑ j : Fin 26, (cArr.getD (17 + j.val) 0 : ℚ) * (base ⟨17 + j.val, by omega⟩).constant) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hConst]; dsimp only; rw [dite_eq_left (by omega), mul_zero]
    have h43 : (base ⟨43, by omega⟩).constant = 0 := by rw [hConst]; dsimp only; rw [dite_eq_left (by omega)]
    have h44 : (base ⟨44, by omega⟩).constant = 0 := by rw [hConst]; dsimp only; rw [dite_eq_left (by omega)]
    have h45 : (base ⟨45, by omega⟩).constant = 0 := by rw [hConst]; dsimp only; rw [dite_eq_left (by omega)]
    have h46 : (base ⟨46, by omega⟩).constant = 0 := by rw [hConst]; dsimp only; rw [dite_eq_left (by omega)]
    have h47 : (base ⟨47, by omega⟩).constant = 0 := by rw [hConst]; dsimp only; rw [dite_eq_left (by omega)]
    have h48 : (base ⟨48, by omega⟩).constant = 0 := by rw [hConst]; dsimp only; rw [dite_eq_left (by omega)]
    have hc' : (∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) * (base ⟨49 + k.val, by omega⟩).constant) =
        ∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) *
          Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h0 : (base ⟨49 + k.val, by omega⟩).constant = (ph.get k).intercept := by
        rw [hConst]; dsimp only
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg (fun idx => (ph.get idx).intercept) (Fin.ext (by simp))
      rw [h0, hphRat k]
    have hd' : (∑ m : Fin 52, (cArr.getD (185 + m.val) 0 : ℚ) * (base ⟨185 + m.val, by omega⟩).constant) = 0 :=
      Finset.sum_eq_zero fun m _ => by
        have h0 : (base ⟨185 + m.val, by omega⟩).constant = 0 := by
          rw [hConst]; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
        rw [h0, mul_zero]
    have he' : (∑ i : Fin 17, (cArr.getD (237 + i.val) 0 : ℚ) * (base ⟨237 + i.val, by omega⟩).constant) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have h0 : (base ⟨237 + i.val, by omega⟩).constant = 0 := by
          rw [hConst]; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
        rw [h0, mul_zero]
    have hf' : (∑ i : Fin 17, (cArr.getD (254 + i.val) 0 : ℚ) * (base ⟨254 + i.val, by omega⟩).constant) =
        ∑ i : Fin 17, (cArr.getD (254 + i.val) 0 : ℚ) :=
      Finset.sum_congr rfl fun i _ => by
        have h0 : (base ⟨254 + i.val, by omega⟩).constant = 1 := by
          rw [hConst]; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega)]
        rw [h0, mul_one]
    have hE' : (∑ u : Fin eLen, fF ⟨271 + u.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun u _ => by
        dsimp only [fF, Fin.cast]
        have hr : (family p base ⟨271 + u.val, by unfold lengthExtra; omega⟩).constant = 0 := by
          unfold family; dsimp only; rw [dite_eq_right (by omega)]
          unfold extraCell; dsimp only; rw [Nat.add_sub_cancel_left, dite_eq_left u.isLt]
        rw [hr, mul_zero]
    have hF' : (∑ j : Fin hLen, fF ⟨271 + eLen + j.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        dsimp only [fF, Fin.cast]
        have hr : (family p base ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩).constant = 0 := by
          unfold family; dsimp only; rw [dite_eq_right (by omega)]
          unfold extraCell; dsimp only
          rw [show 271 + eLen + j.val - 271 = eLen + j.val by omega,
              dite_eq_right (by omega), dite_eq_left (by omega)]
        rw [hr, mul_zero]
    have hCut' : fF ⟨271 + eLen + hLen, by omega⟩ = 0 := by
      dsimp only [fF, Fin.cast]
      have hr : (family p base ⟨271 + eLen + hLen, by unfold lengthExtra; omega⟩).constant = 0 := by
        unfold family; dsimp only; rw [dite_eq_right (by omega)]
        unfold extraCell; dsimp only
        rw [show 271 + eLen + hLen - 271 = eLen + hLen by omega,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]; rfl
      rw [hr, mul_zero]
    have hEq' : (∑ t : Fin (2 * hLen), fF ⟨271 + eLen + hLen + 1 + t.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        dsimp only [fF, Fin.cast]
        have hr : (family p base ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩).constant = 0 := by
          unfold family; dsimp only; rw [dite_eq_right (by omega)]
          unfold extraCell; dsimp only
          rw [show 271 + eLen + hLen + 1 + t.val - 271 = eLen + hLen + 1 + t.val by omega,
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        rw [hr, mul_zero]
    have hPad' : fF ⟨271 + eLen + hLen + 1 + 2 * hLen, by omega⟩ = 0 := by
      dsimp only [fF, Fin.cast]
      have hr : (family p base ⟨271 + eLen + hLen + 1 + 2 * hLen, by unfold lengthExtra; omega⟩).constant = 0 := by
        unfold family; dsimp only; rw [dite_eq_right (by omega)]
        unfold extraCell; dsimp only
        rw [show 271 + eLen + hLen + 1 + 2 * hLen - 271 = eLen + hLen + 1 + 2 * hLen by omega,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      rw [hr, mul_zero]
    rw [ha, hb', h43, h44, h45, h46, h47, h48, hc', hd', he', hf', hE', hF', hCut', hEq', hPad']
    simp only [mul_zero, add_zero, zero_add]
    rw [add_comm]
  have hCom := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.checkNumericCommon_iff cArr false DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ loss r43 r44 r45 lFace
    phInt
    (Lower.NativeKernel.EarArea.sumWeightedC cArr 271 (271 + eLen) 4
      (Lower.NativeKernel.EarArea.sumWeightedC cArr (271 + eLen) (271 + eLen + hLen) 3 0))
    extraRadQ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q_den_pos DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ_den_pos hloss hr43 hr44 hr45 hlFace hexDen hphDen
  dsimp only at hCom
  simp only [Bool.false_eq_true, ite_false, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q_toRat, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ_toRat] at hCom
  rw [← hRate, ← hFee] at hCom
  change ((Lower.NativeKernel.Simplex.allRangeFrom 0 185 (fun e => decide (0 ≤ cArr.getD e 0)) &&
           Lower.NativeKernel.Simplex.allRangeFrom 271 (eLen + hLen + 1) (fun e => decide (0 ≤ cArr.getD e 0))) &&
          Lower.NativeKernel.EarArea.checkNumericCommon cArr false DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.cap2Q DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.limitQ loss r43 r44 r45 lFace
            phInt
            (Lower.NativeKernel.EarArea.sumWeightedC cArr 271 (271 + eLen) 4
              (Lower.NativeKernel.EarArea.sumWeightedC cArr (271 + eLen) (271 + eLen + hLen) 3 0))
            extraRadQ) = true ↔
         decide ((∀ e : Tags p, (family p base e).signed = false → 0 ≤ c e) ∧
                 0 ≤ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rate c (family p base) ∧
                 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rate c (family p base) * Root.cap ^ 2 + DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.fee c (family p base) < DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D * floorCharge) = true
  rw [Bool.and_eq_true_iff, decide_eq_true_eq]
  exact ⟨fun ⟨hSign, hC⟩ => ⟨hSignIff.mp hSign, hCom.mp hC⟩,
         fun ⟨hS, hN⟩ => ⟨hSignIff.mpr hS, hCom.mpr hN⟩⟩

private theorem localMat_eq_arr (p : Key) (hp : shape p = true) (w : Slot → ℕ)
    (tbl : Vector Triple 26) (ph : Vector Phase 136)
    (wArr : Array ℕ) (tblArr : Array (ℕ × ℕ × ℕ)) (phCos phSin : Array ℤ)
    (hwArr : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (htblArr : ∀ j : Face, tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (ph.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (ph.get k).sine)
    (base : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags → DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Cell) (hbase : ∀ e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags, (base e).form = (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows w tbl ph e).form)
    (cArr : Array ℤ) (c : Tags p → ℤ) (hc : ∀ e : Tags p, cArr.getD e.val 0 = c e)
    (offVal : ℕ) (edges : Array (ℕ × ℕ)) (faces : Array (ℕ × ℕ × ℕ))
    (hoffVal : offVal = off p)
    (heLen : edges.size = (extraEdges p).length) (hhLen : faces.size = (extraFaces p).length)
    (hedgesGet : ∀ u (hu : u < (extraEdges p).length),
      edges.getD u (0, 0) = ((node ((extraEdges p).get ⟨u, hu⟩).1).val, (node ((extraEdges p).get ⟨u, hu⟩).2).val))
    (hfacesGet : ∀ j (hj : j < (extraFaces p).length),
      faces.getD j (0, 0, 0) =
        ((node ((extraFaces p).get ⟨j, hj⟩).1).val,
         (node ((extraFaces p).get ⟨j, hj⟩).2.1).val,
         (node ((extraFaces p).get ⟨j, hj⟩).2.2).val))
    (hedgesLt : ∀ u (_hu : u < edges.size), (edges.getD u (0, 0)).1 < 74 ∧ (edges.getD u (0, 0)).2 < 74)
    (hfacesLt : ∀ j (_hj : j < faces.size),
      (faces.getD j (0, 0, 0)).1 < 74 ∧ (faces.getD j (0, 0, 0)).2.1 < 74 ∧ (faces.getD j (0, 0, 0)).2.2 < 74) :
    ∀ r col : Fin (74 + 74),
      ((Lower.NativeKernel.EarArea.addLocalExtraFlat 74 offVal edges faces
        (Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 74 true wArr tblArr phCos phSin cArr) cArr).getD
        (r.val * 148 + col.val) 0 : ℚ) =
      (2000000 : ℚ) * matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined (lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective) c (family p base)) r col := by
  have hB := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.buildBaseMatrix2Flat_eq (by decide : 69 ≤ 74) true w wArr hwArr
    tbl tblArr htblArr ph phCos phSin hcos hsin cArr base hbase embed (fun _ => rfl)
  set M0 := Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 74 true wArr tblArr phCos phSin cArr
  have hoff : offVal + faces.size ≤ 74 := by
    rw [hoffVal, hhLen]; exact localOff_add_le p hp
  have hEx := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.addLocalExtraFlat_spec edges faces M0 cArr hoff
    hedgesLt hfacesLt hB.1 embed (fun _ => rfl)
  set eLen := (extraEdges p).length
  set hLen := (extraFaces p).length
  have hmatEq : ∀ r col : Fin (74 + 74),
      ((Lower.NativeKernel.EarArea.addLocalExtraFlat 74 offVal edges faces M0 cArr).getD
        (r.val * (74 + 74) + col.val) 0 : ℚ) =
      (2000000 : ℚ) * matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined (lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective) c (family p base)) r col := by
    intro r col
    have hL : matrix ((if true = true then weight (-DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D) (lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective) else []) ++
          all fun e => weight (cArr.getD e.val 0 : ℚ) (lift embed (base e).form)) r col =
        matrix (weight (-DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D) (lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective)) r col +
          ∑ e : Fin 271, matrix (weight (cArr.getD e.val 0 : ℚ) (lift embed (base e).form)) r col := by
      rw [ite_eq_left (rfl : true = true), DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_append, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_all]
    have hR : matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined (lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective) c (family p base)) r col =
        matrix (weight (-DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D) (lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective)) r col +
          ((∑ i : Fin 271, matrix (weight (c ⟨i.val, by unfold lengthExtra; omega⟩ : ℚ)
              (family p base ⟨i.val, by unfold lengthExtra; omega⟩).form) r col) +
           (∑ u : Fin eLen, matrix (weight (c ⟨271 + u.val, by unfold lengthExtra; omega⟩ : ℚ)
              (family p base ⟨271 + u.val, by unfold lengthExtra; omega⟩).form) r col) +
           (∑ j : Fin hLen, matrix (weight (c ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩ : ℚ)
              (family p base ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩).form) r col) +
           matrix (weight (c ⟨271 + eLen + hLen, by unfold lengthExtra; omega⟩ : ℚ)
              (family p base ⟨271 + eLen + hLen, by unfold lengthExtra; omega⟩).form) r col +
           (∑ t : Fin (2 * hLen), matrix (weight (c ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩ : ℚ)
              (family p base ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩).form) r col) +
           matrix (weight (c ⟨271 + eLen + hLen + 1 + 2 * hLen, by unfold lengthExtra; omega⟩ : ℚ)
              (family p base ⟨271 + eLen + hLen + 1 + 2 * hLen, by unfold lengthExtra; omega⟩).form) r col) := by
      rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_append, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_all]
      refine congrArg (matrix (weight (-DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.D) (lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective)) r col + ·) ?_
      let fM : Fin (271 + (eLen + hLen + 1) + 2 * hLen + 1) → ℚ := fun e =>
        matrix (weight (c (Fin.cast (by unfold lengthExtra; omega) e) : ℚ)
          (family p base (Fin.cast (by unfold lengthExtra; omega) e)).form) r col
      have hcast : (∑ e : Tags p, matrix (weight (c e : ℚ) (family p base e).form) r col) = ∑ e, fM e :=
        Fintype.sum_equiv (finCongr (by unfold lengthExtra; omega)) _ _ fun _ => rfl
      rw [hcast]
      exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sum_fin_blocks_local eLen hLen fM
    rw [hEx.2 r col, hB.2 r col, hL, hR]
    have hBaseEq : (∑ e : Fin 271, matrix (weight (cArr.getD e.val 0 : ℚ) (lift embed (base e).form)) r col) =
        ∑ i : Fin 271, matrix (weight (c ⟨i.val, by unfold lengthExtra; omega⟩ : ℚ)
          (family p base ⟨i.val, by unfold lengthExtra; omega⟩).form) r col := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hf : (family p base ⟨i.val, by unfold lengthExtra; omega⟩).form = lift embed (base i).form := by
        unfold family; dsimp only; rw [dite_eq_left i.isLt]; rfl
      rw [hc ⟨i.val, by unfold lengthExtra; omega⟩, hf]
    have hEdgeEq : (∑ u : Fin edges.size, (cArr.getD (271 + u.val) 0 : ℚ) *
          (Atom.sq ⟨(edges.getD u.val (0, 0)).1, (hedgesLt u.val u.isLt).1⟩
                   ⟨(edges.getD u.val (0, 0)).2, (hedgesLt u.val u.isLt).2⟩).mat r col) =
        ∑ u : Fin eLen, matrix (weight (c ⟨271 + u.val, by unfold lengthExtra; omega⟩ : ℚ)
          (family p base ⟨271 + u.val, by unfold lengthExtra; omega⟩).form) r col := by
      have hcast : (∑ u : Fin edges.size, matrix (weight (c ⟨271 + u.val, by unfold lengthExtra; omega⟩ : ℚ)
            (family p base ⟨271 + u.val, by unfold lengthExtra; omega⟩).form) r col) =
          ∑ u : Fin eLen, matrix (weight (c ⟨271 + u.val, by unfold lengthExtra; omega⟩ : ℚ)
            (family p base ⟨271 + u.val, by unfold lengthExtra; omega⟩).form) r col :=
        Fintype.sum_equiv (finCongr heLen) _ _ fun _ => rfl
      rw [← hcast]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu : u.val < eLen := by omega
      have hf : (family p base ⟨271 + u.val, by unfold lengthExtra; omega⟩).form =
          edgeN ((extraEdges p).get ⟨u.val, hu⟩) := by
        unfold family; dsimp only; rw [dite_eq_right (by omega)]
        unfold extraCell; dsimp only; rw [Nat.add_sub_cancel_left, dite_eq_left hu]
      have ha : matrix (edgeN ((extraEdges p).get ⟨u.val, hu⟩)) r col =
          (Atom.sq (node ((extraEdges p).get ⟨u.val, hu⟩).1)
                   (node ((extraEdges p).get ⟨u.val, hu⟩).2)).mat r col := by
        unfold edgeN; exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom _ r col
      have h1 : (⟨(edges.getD u.val (0, 0)).1, (hedgesLt u.val u.isLt).1⟩ : Fin 74) =
          node ((extraEdges p).get ⟨u.val, hu⟩).1 :=
        Fin.ext (congrArg Prod.fst (hedgesGet u.val hu))
      have h2 : (⟨(edges.getD u.val (0, 0)).2, (hedgesLt u.val u.isLt).2⟩ : Fin 74) =
          node ((extraEdges p).get ⟨u.val, hu⟩).2 :=
        Fin.ext (congrArg Prod.snd (hedgesGet u.val hu))
      rw [hc ⟨271 + u.val, by unfold lengthExtra; omega⟩, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_weight, hf, ha, h1, h2]
    have hFaceEq : (∑ j : Fin faces.size, (cArr.getD (271 + edges.size + j.val) 0 : ℚ) *
          ((Atom.sq ⟨offVal + j.val, by omega⟩
              ⟨(faces.getD j.val (0, 0, 0)).1, (hfacesLt j.val j.isLt).1⟩).mat r col +
           (Atom.sq ⟨offVal + j.val, by omega⟩
              ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfacesLt j.val j.isLt).2.1⟩).mat r col +
           (Atom.sq ⟨offVal + j.val, by omega⟩
              ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfacesLt j.val j.isLt).2.2⟩).mat r col)) =
        ∑ j : Fin hLen, matrix (weight (c ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩ : ℚ)
          (family p base ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩).form) r col := by
      have hcast : (∑ j : Fin faces.size, matrix (weight (c ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩ : ℚ)
            (family p base ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩).form) r col) =
          ∑ j : Fin hLen, matrix (weight (c ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩ : ℚ)
            (family p base ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩).form) r col :=
        Fintype.sum_equiv (finCongr hhLen) _ _ fun _ => rfl
      rw [← hcast]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val < hLen := by omega
      have hf : (family p base ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩).form =
          all (ax p ⟨j.val, hj⟩) := by
        unfold family; dsimp only; rw [dite_eq_right (by omega)]
        unfold extraCell; dsimp only
        rw [show 271 + eLen + j.val - 271 = eLen + j.val by omega,
            dite_eq_right (by omega), dite_eq_left (by omega)]
        have hsub : (⟨eLen + j.val - (extraEdges p).length, by omega⟩ : Fin (extraFaces p).length) =
            ⟨j.val, hj⟩ := Fin.ext (by dsimp only [eLen]; omega)
        rw [hsub]
      have hA0 : matrix (ax p ⟨j.val, hj⟩ 0) r col =
          (Atom.sq (wn p ⟨j.val, hj⟩) (node ((extraFaces p).get ⟨j.val, hj⟩).1)).mat r col := by
        unfold ax corner; exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom _ r col
      have hA1 : matrix (ax p ⟨j.val, hj⟩ 1) r col =
          (Atom.sq (wn p ⟨j.val, hj⟩) (node ((extraFaces p).get ⟨j.val, hj⟩).2.1)).mat r col := by
        unfold ax corner; exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom _ r col
      have hA2 : matrix (ax p ⟨j.val, hj⟩ 2) r col =
          (Atom.sq (wn p ⟨j.val, hj⟩) (node ((extraFaces p).get ⟨j.val, hj⟩).2.2)).mat r col := by
        unfold ax corner; exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom _ r col
      have hw : (⟨offVal + j.val, by omega⟩ : Fin 74) = wn p ⟨j.val, hj⟩ := by
        refine Fin.ext ?_
        dsimp only
        rw [hoffVal, wn, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have ht1 : (⟨(faces.getD j.val (0, 0, 0)).1, (hfacesLt j.val j.isLt).1⟩ : Fin 74) =
          node ((extraFaces p).get ⟨j.val, hj⟩).1 :=
        Fin.ext (congrArg Prod.fst (hfacesGet j.val hj))
      have ht2 : (⟨(faces.getD j.val (0, 0, 0)).2.1, (hfacesLt j.val j.isLt).2.1⟩ : Fin 74) =
          node ((extraFaces p).get ⟨j.val, hj⟩).2.1 :=
        Fin.ext (congrArg (fun x => x.2.1) (hfacesGet j.val hj))
      have ht3 : (⟨(faces.getD j.val (0, 0, 0)).2.2, (hfacesLt j.val j.isLt).2.2⟩ : Fin 74) =
          node ((extraFaces p).get ⟨j.val, hj⟩).2.2 :=
        Fin.ext (congrArg (fun x => x.2.2) (hfacesGet j.val hj))
      rw [heLen, hc ⟨271 + eLen + j.val, by unfold lengthExtra; omega⟩, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_weight,
          hf, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_all, Fin.sum_univ_three, hA0, hA1, hA2, hw, ht1, ht2, ht3]
    have hCutEq : (cArr.getD (271 + edges.size + faces.size) 0 : ℚ) * (
          (1 / 2 : ℚ) * (∑ s : S, (Atom.determinant (embed (Snode s)) (embed (Snode (s + 1)))).mat r col) -
          (∑ j : Fin faces.size, (1 / 2 : ℚ) * (
            (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).1, (hfacesLt j.val j.isLt).1⟩
                              ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfacesLt j.val j.isLt).2.1⟩).mat r col +
            (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfacesLt j.val j.isLt).2.1⟩
                              ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfacesLt j.val j.isLt).2.2⟩).mat r col +
            (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfacesLt j.val j.isLt).2.2⟩
                              ⟨(faces.getD j.val (0, 0, 0)).1, (hfacesLt j.val j.isLt).1⟩).mat r col))) =
        matrix (weight (c ⟨271 + eLen + hLen, by unfold lengthExtra; omega⟩ : ℚ)
          (family p base ⟨271 + eLen + hLen, by unfold lengthExtra; omega⟩).form) r col := by
      have hf : (family p base ⟨271 + eLen + hLen, by unfold lengthExtra; omega⟩).form =
          lift embed (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.area Snode) ++ weight (-1) (addedArea p) := by
        unfold family; dsimp only; rw [dite_eq_right (by omega)]
        unfold extraCell; dsimp only
        rw [show 271 + eLen + hLen - 271 = eLen + hLen by omega,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]; rfl
      have haS : matrix (lift embed (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.area Snode)) r col =
          (1 / 2 : ℚ) * ∑ s : S, (Atom.determinant (embed (Snode s)) (embed (Snode (s + 1)))).mat r col := by
        rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.area, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_lift_weight, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_weight, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_lift_all, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_all]
        simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.det, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_lift_atom, Form.Atom.lift]
      have haA : matrix (addedArea p) r col =
          ∑ j : Fin faces.size, (1 / 2 : ℚ) * (
            (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).1, (hfacesLt j.val j.isLt).1⟩
                              ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfacesLt j.val j.isLt).2.1⟩).mat r col +
            (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfacesLt j.val j.isLt).2.1⟩
                              ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfacesLt j.val j.isLt).2.2⟩).mat r col +
            (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfacesLt j.val j.isLt).2.2⟩
                              ⟨(faces.getD j.val (0, 0, 0)).1, (hfacesLt j.val j.isLt).1⟩).mat r col) := by
        have hcast : (∑ j : Fin faces.size, matrix (triN ((extraFaces p).get ⟨j.val, by omega⟩)) r col) =
            ∑ j : Fin hLen, matrix (triN ((extraFaces p).get j)) r col :=
          Fintype.sum_equiv (finCongr hhLen) _ _ fun _ => rfl
        rw [addedArea, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_all, ← hcast]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.val < hLen := by omega
        have htri : matrix (triN ((extraFaces p).get ⟨j.val, hj⟩)) r col =
            (1 / 2 : ℚ) * (
              (Atom.determinant (node ((extraFaces p).get ⟨j.val, hj⟩).1) (node ((extraFaces p).get ⟨j.val, hj⟩).2.1)).mat r col +
              (Atom.determinant (node ((extraFaces p).get ⟨j.val, hj⟩).2.1) (node ((extraFaces p).get ⟨j.val, hj⟩).2.2)).mat r col +
              (Atom.determinant (node ((extraFaces p).get ⟨j.val, hj⟩).2.2) (node ((extraFaces p).get ⟨j.val, hj⟩).1)).mat r col) := by
          unfold triN detN
          rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_weight, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_append, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_append,
              DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom]
        have ht1 : (⟨(faces.getD j.val (0, 0, 0)).1, (hfacesLt j.val j.isLt).1⟩ : Fin 74) =
            node ((extraFaces p).get ⟨j.val, hj⟩).1 :=
          Fin.ext (congrArg Prod.fst (hfacesGet j.val hj))
        have ht2 : (⟨(faces.getD j.val (0, 0, 0)).2.1, (hfacesLt j.val j.isLt).2.1⟩ : Fin 74) =
            node ((extraFaces p).get ⟨j.val, hj⟩).2.1 :=
          Fin.ext (congrArg (fun x => x.2.1) (hfacesGet j.val hj))
        have ht3 : (⟨(faces.getD j.val (0, 0, 0)).2.2, (hfacesLt j.val j.isLt).2.2⟩ : Fin 74) =
            node ((extraFaces p).get ⟨j.val, hj⟩).2.2 :=
          Fin.ext (congrArg (fun x => x.2.2) (hfacesGet j.val hj))
        rw [htri, ht1, ht2, ht3]
      have hcIdx : cArr.getD (271 + edges.size + faces.size) 0 =
          c ⟨271 + eLen + hLen, by unfold lengthExtra; omega⟩ := by
        rw [heLen, hhLen, hc ⟨271 + eLen + hLen, by unfold lengthExtra; omega⟩]
      rw [hcIdx, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_weight, hf, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_append, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_weight, haS, haA]
      ring
    have hEqEq : (∑ t : Fin (2 * faces.size),
          let j := t.val / 2
          let f := faces.getD j (0, 0, 0)
          let wj : Fin 74 := ⟨offVal + j, by omega⟩
          let target : Fin 74 := if t.val % 2 = 0 then ⟨f.2.1, (hfacesLt j (by omega)).2.1⟩
                                 else ⟨f.2.2, (hfacesLt j (by omega)).2.2⟩
          (cArr.getD (271 + edges.size + faces.size + 1 + t.val) 0 : ℚ) *
            ((Atom.sq wj target).mat r col - (Atom.sq wj ⟨f.1, (hfacesLt j (by omega)).1⟩).mat r col)) =
        ∑ t : Fin (2 * hLen), matrix (weight (c ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩ : ℚ)
          (family p base ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩).form) r col := by
      have hcast : (∑ t : Fin (2 * faces.size), matrix (weight (c ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩ : ℚ)
            (family p base ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩).form) r col) =
          ∑ t : Fin (2 * hLen), matrix (weight (c ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩ : ℚ)
            (family p base ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩).form) r col :=
        Fintype.sum_equiv (finCongr (congrArg (2 * ·) hhLen)) _ _ fun _ => rfl
      rw [← hcast]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hj : t.val / 2 < hLen := by omega
      let j : Fin hLen := ⟨t.val / 2, hj⟩
      let kf : Fin 2 := (t.val : Fin 2)
      have hf : (family p base ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩).form =
          ax p j kf.succ ++ weight (-1) (ax p j 0) := by
        unfold family; dsimp only; rw [dite_eq_right (by omega)]
        unfold extraCell; dsimp only
        rw [show 271 + eLen + hLen + 1 + t.val - 271 = eLen + hLen + 1 + t.val by omega,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        have hsub : eLen + hLen + 1 + t.val - ((extraEdges p).length + (extraFaces p).length + 1) = t.val := by
          dsimp only [eLen, hLen]; omega
        simp only [hsub]; rfl
      have h1 : matrix (ax p j kf.succ) r col =
          (Atom.sq (wn p j) (node (corner ((extraFaces p).get j) kf.succ))).mat r col := by
        unfold ax; exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom _ r col
      have h0 : matrix (ax p j 0) r col =
          (Atom.sq (wn p j) (node ((extraFaces p).get j).1)).mat r col := by
        unfold ax corner; exact DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom _ r col
      have hw : (⟨offVal + t.val / 2, by omega⟩ : Fin 74) = wn p j := by
        refine Fin.ext ?_
        dsimp only
        rw [hoffVal, wn, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have ht1 : (⟨(faces.getD (t.val / 2) (0, 0, 0)).1, (hfacesLt (t.val / 2) (by omega)).1⟩ : Fin 74) =
          node ((extraFaces p).get j).1 :=
        Fin.ext (congrArg Prod.fst (hfacesGet j.val hj))
      have ht2 : (if t.val % 2 = 0 then
            (⟨(faces.getD (t.val / 2) (0, 0, 0)).2.1, (hfacesLt (t.val / 2) (by omega)).2.1⟩ : Fin 74)
          else
            (⟨(faces.getD (t.val / 2) (0, 0, 0)).2.2, (hfacesLt (t.val / 2) (by omega)).2.2⟩ : Fin 74)) =
          node (corner ((extraFaces p).get j) kf.succ) := by
        rcases Nat.mod_two_eq_zero_or_one t.val with hm | hm
        · have hkf : kf = 0 := Fin.ext (by simp [kf, Fin.val_natCast, hm])
          simp only [hm, ite_true, hkf, corner]
          exact Fin.ext (congrArg (fun x => x.2.1) (hfacesGet j.val hj))
        · have hkf : kf = 1 := Fin.ext (by simp [kf, Fin.val_natCast, hm])
          simp only [hm, show ¬ (1 = 0) by decide, ite_false, hkf, corner]
          exact Fin.ext (congrArg (fun x => x.2.2) (hfacesGet j.val hj))
      have hcIdx : cArr.getD (271 + edges.size + faces.size + 1 + t.val) 0 =
          c ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩ := by
        have hidx : 271 + edges.size + faces.size + 1 + t.val = 271 + eLen + hLen + 1 + t.val := by omega
        rw [hidx, hc ⟨271 + eLen + hLen + 1 + t.val, by unfold lengthExtra; omega⟩]
      dsimp only
      rw [hcIdx, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_weight, hf, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_append, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_weight, h1, h0, hw, ht1, ht2]
      ring
    have hPadEq : (cArr.getD (271 + edges.size + faces.size + 1 + 2 * faces.size) 0 : ℚ) *
          (∑ i : Fin 74, if offVal + faces.size ≤ i.val then (Atom.scalar i i).mat r col else 0) =
        matrix (weight (c ⟨271 + eLen + hLen + 1 + 2 * hLen, by unfold lengthExtra; omega⟩ : ℚ)
          (family p base ⟨271 + eLen + hLen + 1 + 2 * hLen, by unfold lengthExtra; omega⟩).form) r col := by
      have hf : (family p base ⟨271 + eLen + hLen + 1 + 2 * hLen, by unfold lengthExtra; omega⟩).form = pad p := by
        unfold family; dsimp only; rw [dite_eq_right (by omega)]
        unfold extraCell; dsimp only
        rw [show 271 + eLen + hLen + 1 + 2 * hLen - 271 = eLen + hLen + 1 + 2 * hLen by omega,
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      have hpad : matrix (pad p) r col =
          ∑ i : Fin 74, if offVal + hLen ≤ i.val then (Atom.scalar i i).mat r col else 0 := by
        rw [pad, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_all]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hoffVal]
        by_cases hsp : spare p i
        · have hsp' : off p + hLen ≤ i.val := hsp
          rw [ite_eq_left hsp, ite_eq_left hsp', DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_atom]
        · have hsp' : ¬ (off p + hLen ≤ i.val) := hsp
          rw [ite_eq_right hsp, ite_eq_right hsp', DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_nil]
      rw [heLen, hhLen, hc ⟨271 + eLen + hLen + 1 + 2 * hLen, by unfold lengthExtra; omega⟩, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.matrix_weight, hf, hpad]
    rw [hBaseEq, hEdgeEq, hFaceEq, hCutEq, hEqEq, hPadEq]
    ring
  exact hmatEq

private theorem localMat_eq (p : Key) (hp : shape p = true) (w : Slot → ℕ)
    (tbl : Vector Triple 26) (ph : Vector Phase 136)
    (wArr : Array ℕ) (tblArr : Array (ℕ × ℕ × ℕ)) (phCos phSin : Array ℤ)
    (hwArr : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (htblArr : ∀ j : Face, tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (ph.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (ph.get k).sine)
    (base : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags → DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Cell) (hbase : ∀ e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags, (base e).form = (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows w tbl ph e).form)
    (cArr : Array ℤ) (c : Tags p → ℤ) (hc : ∀ e : Tags p, cArr.getD e.val 0 = c e) :
    ∀ r col : Fin (74 + 74),
      ((Lower.NativeKernel.EarArea.addLocalExtraFlat 74 (localOffArr.get p)
        (localEdgesArr.get p) (localFacesArr.get p)
        (Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 74 true wArr tblArr phCos phSin cArr) cArr).getD
        (r.val * 148 + col.val) 0 : ℚ) =
      (2000000 : ℚ) * matrix (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined (lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective) c (family p base)) r col :=
  localMat_eq_arr p hp w tbl ph wArr tblArr phCos phSin hwArr htblArr hcos hsin base hbase cArr c hc
    (localOffArr.get p) (localEdgesArr.get p) (localFacesArr.get p)
    (localOffArr_get p) (localEdgesArr_size p) (localFacesArr_size p)
    (localEdgesArr_getD p) (localFacesArr_getD p) (localEdgesArr_lt p) (localFacesArr_lt p)

private def SchurShape (n : ℕ) (A : Array (Array ℤ)) : Prop :=
  A.size = n ∧ ∀ i, (hi : i < A.size) → A[i].size = n

private theorem schurShape_getD_row {n : ℕ} {A : Array (Array ℤ)} (hs : SchurShape n A)
    {i : ℕ} (hi : i < n) : (A.getD i #[]).size = n := by
  have hi' : i < A.size := hs.1.symm ▸ hi
  simpa [Array.getD, hi'] using hs.2 i hi'

private theorem schur_getD_set_eq {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) (v d : α)
    (hi : i < a.size) : (a.set! i v).getD i d = v := by
  simp [Array.set!, Array.setIfInBounds, hi, Array.getD]

private theorem schur_getD_set_ne {α : Type*} [Inhabited α] (a : Array α) (i j : ℕ) (v d : α)
    (hne : j ≠ i) : (a.set! i v).getD j d = a.getD j d := by
  by_cases hi : i < a.size
  · simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte]
    by_cases hj : j < a.size
    · simp [Array.getD, hj, Array.getElem_set_ne _ _ hne.symm]
    · simp [Array.getD, hj]
  · simp [Array.set!, Array.setIfInBounds, hi]

private theorem schur_size_set! {α : Type*} (a : Array α) (i : ℕ) (v : α) :
    (a.set! i v).size = a.size := by
  by_cases hi : i < a.size <;> simp [Array.set!, Array.setIfInBounds, hi]

private theorem collectActiveReal_spec (rowA : Array ℤ) (n pos : ℕ) (acc : Array ℕ) :
    (Lower.NativeKernel.EarArea.collectActiveReal rowA n pos acc).toList =
      acc.toList ++ ((List.range' pos (n - pos)).filter fun j => rowA.getD j 0 != 0) := by
  unfold Lower.NativeKernel.EarArea.collectActiveReal
  split
  · next hlt =>
    have hsub : n - pos = (n - (pos + 1)) + 1 := by omega
    rw [hsub, List.range'_succ]
    dsimp only
    rw [collectActiveReal_spec rowA n (pos + 1)]
    by_cases hcond : (rowA.getD pos 0 != 0) = true
    · simp only [hcond, ↓reduceIte, List.filter_cons_of_pos, Array.toList_push, List.append_assoc,
        List.singleton_append]
    · have hfalse : (rowA.getD pos 0 != 0) = false := Bool.eq_false_iff.mpr hcond
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_cons_of_neg (by rw [hfalse]; decide)]
  · next hge =>
    have hsub : n - pos = 0 := by omega
    simp [hsub]
termination_by n - pos

private theorem filter_range'_eq_finRange_real {n k : ℕ} (hk : k < n)
    (A : DiskCovering.Energy.Schur.Exact.HermitianSchur.HMat n) (B : DiskCovering.Energy.Schur.Exact.HermitianSchur.HMat n)
    (hB0 : ∀ i j : Fin n, B i j = 0)
    (rowA : Array ℤ) (hA : ∀ j : Fin n, k < j.val → rowA.getD j.val 0 = A ⟨k, hk⟩ j) :
    ((List.range' (k + 1) (n - (k + 1))).filter fun j => rowA.getD j 0 != 0) =
      ((List.finRange n).filter (DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive A B ⟨k, hk⟩)).map Fin.val := by
  let p : ℕ → Bool := fun x => decide (k < x) && (rowA.getD x 0 != 0)
  have h1 : (List.finRange n).map Fin.val = List.range' 0 n := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  have h2 : List.range' 0 n = List.range' 0 (k + 1) ++ List.range' (k + 1) (n - (k + 1)) := by
    have hadd : (k + 1) + (n - (k + 1)) = n := by omega
    have h := List.range'_append (s := 0) (m := k + 1) (n := n - (k + 1)) (step := 1)
    simpa [hadd] using h.symm
  have hmap : ((List.finRange n).filter (DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive A B ⟨k, hk⟩)).map Fin.val =
      ((List.finRange n).filter (fun j : Fin n => p j.val)).map Fin.val := by
    congr 1
    apply List.filter_congr
    intro j _
    unfold DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive
    dsimp only [p]
    by_cases hkj : k < j.val
    · simp [hkj, hA j hkj, hB0 ⟨k, hk⟩ j]
    · simp [hkj]
  have hfm : ∀ (l : List (Fin n)), (l.filter (fun j => p j.val)).map Fin.val = (l.map Fin.val).filter p := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : p x.val = true
      · simp [hx, ih]
      · have hxf : p x.val = false := Bool.eq_false_iff.mpr hx
        simp [hxf, ih]
  rw [hmap, hfm, h1, h2, List.filter_append]
  have hleft : (List.range' 0 (k + 1)).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_range'] at hx
    have : ¬ (k < x) := by omega
    simp [p, this]
  rw [hleft, List.nil_append]
  apply List.filter_congr
  intro x hx
  simp only [List.mem_range'] at hx
  have : k < x := by omega
  simp [p, this]

private theorem collectActiveReal_toList_eq {n k : ℕ} (hk : k < n)
    (A B : DiskCovering.Energy.Schur.Exact.HermitianSchur.HMat n) (hB0 : ∀ i j : Fin n, B i j = 0)
    (rowA : Array ℤ) (hA : ∀ j : Fin n, k < j.val → rowA.getD j.val 0 = A ⟨k, hk⟩ j) :
    (Lower.NativeKernel.EarArea.collectActiveReal rowA n (k + 1) #[]).toList =
      ((List.finRange n).filter (DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive A B ⟨k, hk⟩)).map Fin.val := by
  rw [collectActiveReal_spec]
  simp only [List.nil_append]
  exact filter_range'_eq_finRange_real hk A B hB0 rowA hA

private theorem range'_pairwise_lt_real (s len : ℕ) : (List.range' s len).Pairwise (· < ·) := by
  induction len generalizing s with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ]
    refine List.pairwise_cons.mpr ⟨?_, ih (s + 1)⟩
    intro y hy
    simp only [List.mem_range'] at hy
    omega

private theorem collectActiveReal_strictly_increasing (rowA : Array ℤ) (n k : ℕ) :
    let act := Lower.NativeKernel.EarArea.collectActiveReal rowA n (k + 1) #[]
    ∀ u v, (hu : u < act.size) → (hv : v < act.size) → u < v → act[u] < act[v] := by
  intro act
  have hpw : act.toList.Pairwise (· < ·) := by
    rw [collectActiveReal_spec]
    simp only [List.nil_append]
    exact (range'_pairwise_lt_real (k + 1) (n - (k + 1))).filter _
  intro u v hu hv huv
  exact List.pairwise_iff_getElem.mp hpw u v hu hv huv

private theorem collectActiveReal_bounds (rowA : Array ℤ) (n k : ℕ) :
    let act := Lower.NativeKernel.EarArea.collectActiveReal rowA n (k + 1) #[]
    ∀ u, (hu : u < act.size) → k < act[u] ∧ act[u] < n := by
  intro act u hu
  have hmem : act[u] ∈ act.toList := Array.getElem_mem_toList hu
  rw [collectActiveReal_spec] at hmem
  simp only [List.nil_append, List.mem_filter, List.mem_range'] at hmem
  omega

private theorem collectActiveReal_mem_iff {n k : ℕ} (hk : k < n)
    (A B : DiskCovering.Energy.Schur.Exact.HermitianSchur.HMat n) (hB0 : ∀ i j : Fin n, B i j = 0)
    (rowA : Array ℤ) (hA : ∀ j : Fin n, k < j.val → rowA.getD j.val 0 = A ⟨k, hk⟩ j)
    (j : Fin n) :
    j.val ∈ (Lower.NativeKernel.EarArea.collectActiveReal rowA n (k + 1) #[]).toList ↔
      DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive A B ⟨k, hk⟩ j = true := by
  rw [collectActiveReal_toList_eq hk A B hB0 rowA hA]
  constructor
  · intro hm
    rcases List.mem_map.mp hm with ⟨j', hj', heq⟩
    have : j' = j := Fin.ext heq
    subst this
    exact (List.mem_filter.mp hj').2
  · intro ha
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, ha⟩, rfl⟩

private theorem updateRowOffDiagReal_size (rowAk : Array ℤ) (active : Array ℕ)
    (aki p : ℤ) (v : ℕ) (rowAi : Array ℤ) :
    (Lower.NativeKernel.EarArea.updateRowOffDiagReal rowAk active aki p v rowAi).size = rowAi.size := by
  unfold Lower.NativeKernel.EarArea.updateRowOffDiagReal
  split
  · dsimp only
    have ih := updateRowOffDiagReal_size rowAk active aki p (v + 1)
      (rowAi.set! active[v] (rowAi.getD active[v] 0 - (aki * rowAk.getD active[v] 0) / p))
    simpa [schur_size_set!] using ih
  · rfl
termination_by active.size - v

private theorem updateRowOffDiagReal_preserves (rowAk : Array ℤ) (active : Array ℕ)
    (aki p : ℤ) (v : ℕ) (rowAi : Array ℤ) (j : ℕ)
    (hno : ∀ w, (hw : w < active.size) → v ≤ w → active[w] ≠ j) :
    (Lower.NativeKernel.EarArea.updateRowOffDiagReal rowAk active aki p v rowAi).getD j 0 =
      rowAi.getD j 0 := by
  unfold Lower.NativeKernel.EarArea.updateRowOffDiagReal
  split
  · next hv =>
    dsimp only
    have hne : j ≠ active[v] := (hno v hv (Nat.le_refl _)).symm
    have ih := updateRowOffDiagReal_preserves rowAk active aki p (v + 1)
      (rowAi.set! active[v] (rowAi.getD active[v] 0 - (aki * rowAk.getD active[v] 0) / p))
      j (fun w hw hle => hno w hw (by omega))
    rw [ih, schur_getD_set_ne _ _ _ _ _ hne]
  · rfl
termination_by active.size - v

private theorem updateRowOffDiagReal_spec (rowAk : Array ℤ) (active : Array ℕ)
    (hinc : ∀ u v, (hu : u < active.size) → (hv : v < active.size) → u < v → active[u] < active[v])
    (aki p : ℤ) (v : ℕ) (rowAi : Array ℤ)
    (hbound : ∀ u, (hu : u < active.size) → active[u] < rowAi.size)
    (j : ℕ) (hex : ∃ w, ∃ hw : w < active.size, v ≤ w ∧ active[w] = j) :
    (Lower.NativeKernel.EarArea.updateRowOffDiagReal rowAk active aki p v rowAi).getD j 0 =
      rowAi.getD j 0 - (aki * rowAk.getD j 0) / p := by
  unfold Lower.NativeKernel.EarArea.updateRowOffDiagReal
  split
  · next hv =>
    dsimp only
    let rA' := rowAi.set! active[v] (rowAi.getD active[v] 0 - (aki * rowAk.getD active[v] 0) / p)
    have hbn' : ∀ u, (hu : u < active.size) → active[u] < rA'.size := by
      intro u hu; simpa [rA', schur_size_set!] using hbound u hu
    rcases hex with ⟨w, hw, hvw, hactw⟩
    by_cases hveq : v = w
    · subst hveq
      subst hactw
      have hno : ∀ w', (hw' : w' < active.size) → v + 1 ≤ w' → active[w'] ≠ active[v] := by
        intro w' hw' hle
        have hlt := hinc v w' hv hw' (by omega)
        omega
      have hp := updateRowOffDiagReal_preserves rowAk active aki p (v + 1) rA' active[v] hno
      rw [hp, schur_getD_set_eq _ _ _ _ (hbound v hv)]
    · have hne : j ≠ active[v] := by
        have hlt := hinc v w hv hw (by omega)
        omega
      have ih := updateRowOffDiagReal_spec rowAk active hinc aki p (v + 1) rA' hbn' j
        ⟨w, hw, by omega, hactw⟩
      rw [ih, schur_getD_set_ne _ _ _ _ _ hne]
  · next hge =>
    rcases hex with ⟨w, hw, hvw, _⟩
    omega
termination_by active.size - v

private theorem schurShape_clear_then_set {n : ℕ} (t : Array (Array ℤ)) (idx : ℕ) (r : Array ℤ)
    (ht : SchurShape n t) (hr : r.size = n) : SchurShape n ((t.set! idx #[]).set! idx r) := by
  refine ⟨by rw [schur_size_set!, schur_size_set!, ht.1], fun j hj => ?_⟩
  by_cases hidx : idx < t.size
  · simp only [Array.set!, Array.setIfInBounds, hidx, Array.size_set, ↓reduceDIte] at hj ⊢
    by_cases hji : j = idx
    · subst hji; simpa using hr
    · rw [Array.getElem_set_ne _ _ (Ne.symm hji), Array.getElem_set_ne _ _ (Ne.symm hji)]
      · exact ht.2 j (by simpa using hj)
      · simpa using hj
  · simp only [Array.set!, Array.setIfInBounds, hidx, ↓reduceDIte] at hj ⊢
    exact ht.2 j hj

private theorem updateActiveRowsReal_shape {n : ℕ} (rowAk : Array ℤ) (active : Array ℕ)
    (hbound : ∀ u, (hu : u < active.size) → active[u] < n)
    (p diagPen : ℤ) (u : ℕ) (A : Array (Array ℤ)) (hA : SchurShape n A) :
    SchurShape n (Lower.NativeKernel.EarArea.updateActiveRowsReal rowAk active p diagPen u A) := by
  unfold Lower.NativeKernel.EarArea.updateActiveRowsReal
  split
  · next hu =>
    dsimp only
    have hi : active[u] < n := hbound u hu
    have hrowA : (A.getD active[u] #[]).size = n := schurShape_getD_row hA hi
    let i := active[u]
    let aki := rowAk.getD i 0
    let rA0 := (A.getD i #[]).set! i ((A.getD i #[]).getD i 0 - (aki * aki + p - 1) / p - diagPen)
    have hsz := updateRowOffDiagReal_size rowAk active aki p (u + 1) rA0
    have hA' : SchurShape n ((A.set! i #[]).set! i
        (Lower.NativeKernel.EarArea.updateRowOffDiagReal rowAk active aki p (u + 1) rA0)) :=
      schurShape_clear_then_set A i _ hA (by rw [hsz, schur_size_set!, hrowA])
    exact updateActiveRowsReal_shape rowAk active hbound p diagPen (u + 1) _ hA'
  · exact hA
termination_by active.size - u

private theorem updateActiveRowsReal_preserves_row (rowAk : Array ℤ) (active : Array ℕ)
    (p diagPen : ℤ) (u : ℕ) (A : Array (Array ℤ)) (i : ℕ)
    (hno : ∀ w, (hw : w < active.size) → u ≤ w → active[w] ≠ i) :
    (Lower.NativeKernel.EarArea.updateActiveRowsReal rowAk active p diagPen u A).getD i #[] =
      A.getD i #[] := by
  unfold Lower.NativeKernel.EarArea.updateActiveRowsReal
  split
  · next hu =>
    dsimp only
    have hne : i ≠ active[u] := (hno u hu (Nat.le_refl _)).symm
    let iu := active[u]
    let akiu := rowAk.getD iu 0
    let rA0 := (A.getD iu #[]).set! iu ((A.getD iu #[]).getD iu 0 - (akiu * akiu + p - 1) / p - diagPen)
    let upd := Lower.NativeKernel.EarArea.updateRowOffDiagReal rowAk active akiu p (u + 1) rA0
    have ih := updateActiveRowsReal_preserves_row rowAk active p diagPen (u + 1)
      ((A.set! iu #[]).set! iu upd) i (fun w hw hle => hno w hw (by omega))
    rw [ih, schur_getD_set_ne _ _ _ _ _ hne, schur_getD_set_ne _ _ _ _ _ hne]
  · rfl
termination_by active.size - u

private theorem updateActiveRowsReal_row_spec {n : ℕ} (rowAk : Array ℤ) (active : Array ℕ)
    (hinc : ∀ u v, (hu : u < active.size) → (hv : v < active.size) → u < v → active[u] < active[v])
    (hbound : ∀ u, (hu : u < active.size) → active[u] < n)
    (p diagPen : ℤ) (u : ℕ) (A : Array (Array ℤ)) (hA : SchurShape n A)
    (w : ℕ) (hw : w < active.size) (huw : u ≤ w) :
    let i := active[w]
    let aki := rowAk.getD i 0
    let rowAi := (A.getD i #[]).set! i ((A.getD i #[]).getD i 0 - (aki * aki + p - 1) / p - diagPen)
    (Lower.NativeKernel.EarArea.updateActiveRowsReal rowAk active p diagPen u A).getD i #[] =
      Lower.NativeKernel.EarArea.updateRowOffDiagReal rowAk active aki p (w + 1) rowAi := by
  unfold Lower.NativeKernel.EarArea.updateActiveRowsReal
  split
  · next hu =>
    dsimp only
    by_cases hweq : u = w
    · subst hweq
      have hno : ∀ w', (hw' : w' < active.size) → u + 1 ≤ w' → active[w'] ≠ active[u] := by
        intro w' hw' hle
        have hlt := hinc u w' hu hw' (by omega)
        omega
      let iu := active[u]
      let akiu := rowAk.getD iu 0
      let rA0 := (A.getD iu #[]).set! iu ((A.getD iu #[]).getD iu 0 - (akiu * akiu + p - 1) / p - diagPen)
      let upd := Lower.NativeKernel.EarArea.updateRowOffDiagReal rowAk active akiu p (u + 1) rA0
      have hp := updateActiveRowsReal_preserves_row rowAk active p diagPen (u + 1)
        ((A.set! iu #[]).set! iu upd) active[u] hno
      have hiA : active[u] < (A.set! active[u] #[]).size := by
        rw [schur_size_set!, hA.1]; exact hbound u hu
      rw [hp, schur_getD_set_eq _ _ _ _ hiA]
    · have hne : active[w] ≠ active[u] := by
        have hlt := hinc u w hu hw (by omega)
        omega
      have hi : active[u] < n := hbound u hu
      have hrowA : (A.getD active[u] #[]).size = n := schurShape_getD_row hA hi
      let iu := active[u]
      let akiu := rowAk.getD iu 0
      let rA0 := (A.getD iu #[]).set! iu ((A.getD iu #[]).getD iu 0 - (akiu * akiu + p - 1) / p - diagPen)
      have hsz := updateRowOffDiagReal_size rowAk active akiu p (u + 1) rA0
      have hA' : SchurShape n ((A.set! iu #[]).set! iu
          (Lower.NativeKernel.EarArea.updateRowOffDiagReal rowAk active akiu p (u + 1) rA0)) :=
        schurShape_clear_then_set A iu _ hA (by rw [hsz, schur_size_set!, hrowA])
      have ih := updateActiveRowsReal_row_spec rowAk active hinc hbound p diagPen (u + 1) _ hA' w hw (by omega)
      have hgetA : ((A.set! iu #[]).set! iu
          (Lower.NativeKernel.EarArea.updateRowOffDiagReal rowAk active akiu p (u + 1) rA0)).getD active[w] #[] =
          A.getD active[w] #[] := by
        rw [schur_getD_set_ne _ _ _ _ _ hne, schur_getD_set_ne _ _ _ _ _ hne]
      simpa only [hgetA] using ih
  · omega
termination_by active.size - u

private def UpperAgreesReal (n k : ℕ) (A : Array (Array ℤ))
    (st : DiskCovering.Energy.Schur.Exact.HermitianSchur.HTable × DiskCovering.Energy.Schur.Exact.HermitianSchur.HTable) : Prop :=
  ∀ i j : Fin n, k ≤ i.val → i.val ≤ j.val →
    (A.getD i.val #[]).getD j.val 0 = DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 i j

private def ZeroB (n : ℕ)
    (st : DiskCovering.Energy.Schur.Exact.HermitianSchur.HTable × DiskCovering.Energy.Schur.Exact.HermitianSchur.HTable) : Prop :=
  ∀ i j : Fin n, DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2 i j = 0

private theorem runSchurReal_eq (n k : ℕ) (A : Array (Array ℤ))
    (st : DiskCovering.Energy.Schur.Exact.HermitianSchur.HTable × DiskCovering.Energy.Schur.Exact.HermitianSchur.HTable)
    (hA : SchurShape n A) (hag : UpperAgreesReal n k A st) (hzb : ZeroB n st) :
    Lower.NativeKernel.EarArea.runSchurReal n k A =
      DiskCovering.Energy.Schur.Exact.HermitianSchur.runSchur (n := n) k st := by
  unfold Lower.NativeKernel.EarArea.runSchurReal DiskCovering.Energy.Schur.Exact.HermitianSchur.runSchur
  split
  · next hk =>
    let kf : Fin n := ⟨k, hk⟩
    let rowA := A.getD k #[]
    have hdiag := hag kf kf (Nat.le_refl k) (Nat.le_refl k)
    have hp_eq : rowA.getD k 0 = DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf := hdiag
    have hrowA : ∀ j : Fin n, k < j.val → rowA.getD j.val 0 = DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf j :=
      fun j hkj => hag kf j (Nat.le_refl k) (Nat.le_of_lt hkj)
    have hact_list := collectActiveReal_toList_eq hk (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
      (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) hzb rowA hrowA
    have hact_size : (Lower.NativeKernel.EarArea.collectActiveReal rowA n (k + 1) #[]).size =
        DiskCovering.Energy.Schur.Exact.HermitianSchur.hActiveCount
          (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
          (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf := by
      unfold DiskCovering.Energy.Schur.Exact.HermitianSchur.hActiveCount
      have := congrArg List.length hact_list
      simpa using this
    dsimp only
    change (if rowA.getD k 0 == 0 then _ else _) =
      if (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf == 0) = true then _ else _
    rw [hp_eq]
    by_cases hp0 : (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf == 0) = true
    · simp only [hp0, ↓reduceIte]
      have hzero_iff : ((Lower.NativeKernel.EarArea.collectActiveReal rowA n (k + 1) #[]).size == 0) =
          (List.finRange n).all (fun j =>
            if k < j.val then DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf j == 0 &&
              DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2 kf j == 0 else true) := by
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, hact_size, DiskCovering.Energy.Schur.Exact.HermitianSchur.hActiveCount,
          List.length_eq_zero_iff, List.filter_eq_nil_iff, List.all_eq_true]
        constructor
        · intro h j hj
          have hna := h j hj
          unfold DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive at hna
          by_cases hkj : k < j.val
          · have hna' : ¬ (DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf j = true) := h j hj
            unfold DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive at hna'
            rw [hzb kf j] at hna'
            have hkj' : decide (kf.val < j.val) = true := decide_eq_true hkj
            simp only [hkj', Bool.true_and, bne_self_eq_false, Bool.or_false, bne_iff_ne, ne_eq,
              not_not] at hna'
            simp [hkj, hna', hzb kf j]
          · simp [hkj]
        · intro h j hj
          have hall := h j hj
          unfold DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive
          by_cases hkj : k < j.val
          · simp only [hkj, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hall
            simp [hall.1, hall.2]
          · simp [kf, hkj]
      rw [hzero_iff]
      split
      · exact runSchurReal_eq n (k + 1) A st hA
          (fun i j hi hij => hag i j (by omega) hij) hzb
      · rfl
    · have hp0f : (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf == 0) = false :=
        Bool.eq_false_iff.mpr hp0
      simp only [hp0f, Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : 0 < DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 ⟨k, hk⟩ ⟨k, hk⟩
      · have hpos_kf : 0 < DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf := hpos
        simp only [hpos_kf, ↓reduceIte]
        rw [ite_eq_left hpos]
        let act := Lower.NativeKernel.EarArea.collectActiveReal rowA n (k + 1) #[]
        have hinc := collectActiveReal_strictly_increasing rowA n k
        have hbd := collectActiveReal_bounds rowA n k
        have hbd_n : ∀ u, (hu : u < act.size) → act[u] < n := fun u hu => (hbd u hu).2
        have hmem_iff := collectActiveReal_mem_iff hk
          (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
          (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) hzb rowA hrowA
        have hnewZ : ZeroB n
            (DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix
              (DiskCovering.Energy.Schur.Exact.HermitianSchur.elimA
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf)
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hActiveCount
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf)),
             DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix
              (DiskCovering.Energy.Schur.Exact.HermitianSchur.elimB
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf))) := by
          intro i j
          have hviewB : DiskCovering.Energy.Schur.Exact.HermitianSchur.hView
              (DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.elimB
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf))) i j =
              DiskCovering.Energy.Schur.Exact.HermitianSchur.elimB
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf) i j := by
            simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.hView, DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix,
              Array.getD, i.isLt, j.isLt]
          rw [hviewB]
          unfold DiskCovering.Energy.Schur.Exact.HermitianSchur.elimB
          dsimp only [ZeroB] at hzb
          split_ifs <;> simp [hzb]
        by_cases hcnt0 : (act.size == 0) = true
        · have hcnt0' : ((Lower.NativeKernel.EarArea.collectActiveReal (A.getD k #[]) n (k + 1) #[]).size == 0) = true :=
            hcnt0
          simp only [hcnt0', ↓reduceIte]
          have hnoact : ∀ j : Fin n,
              DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf j = false := by
            intro j
            apply Bool.eq_false_iff.mpr
            intro ha
            have hm := (hmem_iff j).mpr ha
            have hnil : act.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using beq_iff_eq.mp hcnt0)
            rw [hnil] at hm
            simp at hm
          apply runSchurReal_eq n (k + 1) A _ hA _ hnewZ
          intro i j hi hij
          have hgt_ij : ¬ (i.val ≤ kf.val ∨ j.val ≤ kf.val) := by dsimp [kf]; omega
          have hpair := hag i j (by omega) hij
          have hviewA : DiskCovering.Energy.Schur.Exact.HermitianSchur.hView
              (DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.elimA
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf)
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hActiveCount
                    (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                    (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf))) i j =
              DiskCovering.Energy.Schur.Exact.HermitianSchur.elimA
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf)
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hActiveCount
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf) i j := by
            simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.hView,
              DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix, Array.getD, i.isLt, j.isLt]
          rw [hviewA, DiskCovering.Energy.Schur.Exact.HermitianSchur.elimA]
          by_cases heq : i = j
          · subst heq
            simp only [hgt_ij, ↓reduceIte, hnoact i, Bool.false_eq_true, hpair]
          · simp only [hgt_ij, heq, ↓reduceIte, hnoact i, Bool.false_and, Bool.false_eq_true, hpair]
        · have hcnt0f : ((Lower.NativeKernel.EarArea.collectActiveReal (A.getD k #[]) n (k + 1) #[]).size == 0) = false :=
            Bool.eq_false_iff.mpr hcnt0
          simp only [hcnt0f, Bool.false_eq_true, ↓reduceIte]
          let res := Lower.NativeKernel.EarArea.updateActiveRowsReal rowA act
            (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf) (2 * Int.ofNat (act.size - 1)) 0 A
          have hsh := updateActiveRowsReal_shape rowA act hbd_n
            (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf) (2 * Int.ofNat (act.size - 1)) 0 A hA
          apply runSchurReal_eq n (k + 1) res _ hsh _ hnewZ
          intro i j hi hij
          have hgt_ij : ¬ (i.val ≤ kf.val ∨ j.val ≤ kf.val) := by dsimp [kf]; omega
          have hpair := hag i j (by omega) hij
          have hviewA : DiskCovering.Energy.Schur.Exact.HermitianSchur.hView
              (DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.elimA
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf)
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hActiveCount
                    (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                    (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf))) i j =
              DiskCovering.Energy.Schur.Exact.HermitianSchur.elimA
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf)
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hActiveCount
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf) i j := by
            simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.hView,
              DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix, Array.getD, i.isLt, j.isLt]
          rw [hviewA, DiskCovering.Energy.Schur.Exact.HermitianSchur.elimA]
          by_cases hai : DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive
              (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
              (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf i = true
          · have hmi : i.val ∈ act.toList := (hmem_iff i).mpr hai
            obtain ⟨wi, hwi, hacti⟩ := List.getElem_of_mem hmi
            have hwi' : wi < act.size := by simpa using hwi
            have hacti' : act[wi] = i.val := by simpa using hacti
            have hrowSpec := updateActiveRowsReal_row_spec rowA act hinc hbd_n
              (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf) (2 * Int.ofNat (act.size - 1))
              0 A hA wi hwi' (Nat.zero_le _)
            dsimp only at hrowSpec
            rw [hacti'] at hrowSpec
            let aki := rowA.getD i.val 0
            let rA0 := (A.getD i.val #[]).set! i.val
              ((A.getD i.val #[]).getD i.val 0 -
                (aki * aki + DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf - 1) /
                  DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf -
                2 * Int.ofNat (act.size - 1))
            have hrowAsz : rA0.size = n := by rw [schur_size_set!, schurShape_getD_row hA i.isLt]
            have hbn_row : ∀ u, (hu : u < act.size) → act[u] < rA0.size := fun u hu => by
              rw [hrowAsz]; exact hbd_n u hu
            by_cases heq : i = j
            · subst heq
              have hno_later : ∀ w', (hw' : w' < act.size) → wi + 1 ≤ w' → act[w'] ≠ i.val := by
                intro w' hw' hle
                have hlt : act[wi] < act[w'] := hinc wi w' hwi' hw' (by omega)
                rw [hacti'] at hlt; exact Nat.ne_of_gt hlt
              have hpr := updateRowOffDiagReal_preserves rowA act aki
                (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf) (wi + 1) rA0 i.val hno_later
              rw [show res.getD i.val #[] = _ from hrowSpec, hpr]
              have hiA' : i.val < (A.getD i.val #[]).size :=
                (schurShape_getD_row hA i.isLt).symm ▸ i.isLt
              dsimp only [rA0]
              rw [schur_getD_set_eq _ _ _ _ hiA']
              have haki : aki = DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf i := hrowA i (by omega)
              simp only [hgt_ij, ↓reduceIte, hai, hpair, haki, hzb kf i, mul_zero, add_zero, act,
                hact_size]
            · have hlt_ij : i.val < j.val := Nat.lt_of_le_of_ne hij (fun h => heq (Fin.ext h))
              by_cases haj : DiskCovering.Energy.Schur.Exact.HermitianSchur.hActive
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1)
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.2) kf j = true
              · have hmj : j.val ∈ act.toList := (hmem_iff j).mpr haj
                obtain ⟨wj, hwj, hactj⟩ := List.getElem_of_mem hmj
                have hwj' : wj < act.size := by simpa using hwj
                have hactj' : act[wj] = j.val := by simpa using hactj
                have hwi_lt_wj : wi < wj := by
                  by_contra hle
                  have hge : wj ≤ wi := by omega
                  by_cases heqw : wj = wi
                  · subst heqw; omega
                  · have hlt := hinc wj wi hwj' hwi' (by omega)
                    rw [hacti', hactj'] at hlt; omega
                have hup := updateRowOffDiagReal_spec rowA act hinc aki
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf) (wi + 1) rA0 hbn_row j.val
                  ⟨wj, hwj', by omega, hactj'⟩
                rw [show res.getD i.val #[] = _ from hrowSpec, hup]
                have hj_ne_i : j.val ≠ i.val := by omega
                dsimp only [rA0]
                rw [schur_getD_set_ne _ _ _ _ _ hj_ne_i]
                have haki : aki = DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf i := hrowA i (by omega)
                have hakj : rowA.getD j.val 0 = DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf j :=
                  hrowA j (by omega)
                simp only [hgt_ij, heq, ↓reduceIte, hai, haj, Bool.and_self, hlt_ij, hpair, haki,
                  hakj, hzb kf i, hzb kf j, mul_zero, add_zero]
              · have hnot_mem : ¬ (j.val ∈ act.toList) := by
                  intro hm; exact haj ((hmem_iff j).mp hm)
                have hno_j : ∀ w', (hw' : w' < act.size) → wi + 1 ≤ w' → act[w'] ≠ j.val := by
                  intro w' hw' _ heq_j
                  exact hnot_mem (heq_j ▸ Array.getElem_mem_toList hw')
                have hpr := updateRowOffDiagReal_preserves rowA act aki
                  (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf) (wi + 1) rA0 j.val hno_j
                rw [show res.getD i.val #[] = _ from hrowSpec, hpr]
                have hj_ne_i : j.val ≠ i.val := by omega
                dsimp only [rA0]
                rw [schur_getD_set_ne _ _ _ _ _ hj_ne_i]
                simp only [hgt_ij, heq, ↓reduceIte, hai, haj, Bool.and_false, Bool.false_eq_true,
                  hpair]
          · have hnot_mem : ¬ (i.val ∈ act.toList) := by
              intro hm; exact hai ((hmem_iff i).mp hm)
            have hno_i : ∀ w', (hw' : w' < act.size) → 0 ≤ w' → act[w'] ≠ i.val := by
              intro w' hw' _ heq_i
              exact hnot_mem (heq_i ▸ Array.getElem_mem_toList hw')
            have hpres := updateActiveRowsReal_preserves_row rowA act
              (DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf) (2 * Int.ofNat (act.size - 1))
              0 A i.val hno_i
            rw [show res.getD i.val #[] = _ from hpres]
            by_cases heq : i = j
            · subst heq
              simp only [hgt_ij, ↓reduceIte, hai, Bool.false_eq_true, hpair]
            · simp only [hgt_ij, heq, ↓reduceIte, hai, Bool.false_and, Bool.false_eq_true, hpair]
      · have hpos_kf : ¬ (0 < DiskCovering.Energy.Schur.Exact.HermitianSchur.hView st.1 kf kf) := hpos
        rw [ite_eq_right hpos_kf, ite_eq_right hpos]
  · rfl
termination_by n - k

private theorem pairPerm_lt (v : ℕ) (i : Fin (v + v)) :
    Lower.NativeKernel.EarArea.pairPerm v i.val < v + v := by
  unfold Lower.NativeKernel.EarArea.pairPerm
  dsimp only
  have hi := i.isLt
  split_ifs <;> omega

private def pairPermFin (v : ℕ) (i : Fin (v + v)) : Fin (v + v) :=
  ⟨Lower.NativeKernel.EarArea.pairPerm v i.val, pairPerm_lt v i⟩

private def pairInvFin (v : ℕ) (x : Fin (v + v)) : Fin (v + v) :=
  ⟨if x.val < v then 2 * (v - 1 - x.val) else 2 * (v - 1 - (x.val - v)) + 1, by
    have hx := x.isLt; split_ifs <;> omega⟩

private theorem pairInvFin_left (v : ℕ) (i : Fin (v + v)) :
    pairInvFin v (pairPermFin v i) = i := by
  apply Fin.ext
  dsimp only [pairInvFin, pairPermFin, Lower.NativeKernel.EarArea.pairPerm]
  have hi := i.isLt
  by_cases hm : (i.val % 2 == 0) = true
  · have hm' : i.val % 2 = 0 := beq_iff_eq.mp hm
    simp only [hm, ↓reduceIte]
    have hlt : v - 1 - i.val / 2 < v := by omega
    rw [ite_eq_left hlt]
    omega
  · have hmFalse : (i.val % 2 == 0) = false := Bool.eq_false_iff.mpr hm
    have hm' : i.val % 2 ≠ 0 := fun h => hm (beq_iff_eq.mpr h)
    simp only [hmFalse, Bool.false_eq_true, ↓reduceIte]
    have hge : ¬ (v + (v - 1 - i.val / 2) < v) := by omega
    rw [ite_eq_right hge]
    omega

private theorem pairInvFin_right (v : ℕ) (x : Fin (v + v)) :
    pairPermFin v (pairInvFin v x) = x := by
  apply Fin.ext
  dsimp only [pairPermFin, pairInvFin, Lower.NativeKernel.EarArea.pairPerm]
  have hx := x.isLt
  by_cases hxv : x.val < v
  · rw [ite_eq_left hxv]
    have hm : (2 * (v - 1 - x.val) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
    rw [ite_eq_left hm]
    omega
  · rw [ite_eq_right hxv]
    have hm : ¬ ((2 * (v - 1 - (x.val - v)) + 1) % 2 == 0) = true := by simp
    rw [ite_eq_right hm]
    omega

private theorem pairPermFin_bijective (v : ℕ) : Function.Bijective (pairPermFin v) :=
  ⟨fun a b h => by
    have := congrArg (pairInvFin v) h
    rwa [pairInvFin_left, pairInvFin_left] at this,
   fun x => ⟨pairInvFin v x, pairInvFin_right v x⟩⟩

private def permMat (v : ℕ) (M : Array ℤ) (i j : Fin (v + v)) : ℤ :=
  let n := v + v
  let oi := Lower.NativeKernel.EarArea.pairPerm v i.val
  let oj := Lower.NativeKernel.EarArea.pairPerm v j.val
  let val := M.getD (oi * n + oj) 0
  if i = j then val - 1 else val

private theorem extractPairRow_size (v n : ℕ) (M : Array ℤ) (i j : ℕ) (acc : Array ℤ) :
    (Lower.NativeKernel.EarArea.extractPairRow v n M i j acc).size = acc.size + (n - j) := by
  unfold Lower.NativeKernel.EarArea.extractPairRow
  split
  · next hj =>
    rw [extractPairRow_size v n M i (j + 1)]
    simp only [Array.size_push]
    omega
  · next hge =>
    have : n - j = 0 := by omega
    simp [this]
termination_by n - j

private theorem extractPairRow_getD (v n : ℕ) (M : Array ℤ) (i j : ℕ) (acc : Array ℤ)
    (k : ℕ) (hk : k < acc.size + (n - j)) :
    (Lower.NativeKernel.EarArea.extractPairRow v n M i j acc).getD k 0 =
      if h : k < acc.size then acc.getD k 0
      else
        let jj := j + (k - acc.size)
        let oi := Lower.NativeKernel.EarArea.pairPerm v i
        let oj := Lower.NativeKernel.EarArea.pairPerm v jj
        let val := M.getD (oi * n + oj) 0
        if i == jj then val - 1 else val := by
  unfold Lower.NativeKernel.EarArea.extractPairRow
  split
  · next hj =>
    dsimp only
    rw [extractPairRow_getD v n M i (j + 1) _ k (by simp only [Array.size_push]; omega)]
    by_cases hk1 : k < acc.size
    · rw [dite_eq_left (by simp only [Array.size_push]; omega), dite_eq_left hk1]
      simp only [Array.getD]
      rw [dite_eq_left (by simp only [Array.size_push]; omega), dite_eq_left hk1]
      exact Array.getElem_push_lt hk1
    · by_cases hk2 : k = acc.size
      · subst hk2
        rw [dite_eq_left (by simp only [Array.size_push]; omega), dite_eq_right hk1]
        simp only [Array.getD, Nat.sub_self, Nat.add_zero]
        rw [dite_eq_left (by simp only [Array.size_push]; omega)]
        exact Array.getElem_push_eq
      · rw [dite_eq_right (by simp only [Array.size_push]; omega), dite_eq_right hk1]
        have hjj : j + 1 + (k - (acc.push
            (if i == j then M.getD (Lower.NativeKernel.EarArea.pairPerm v i * n +
                Lower.NativeKernel.EarArea.pairPerm v j) 0 - 1
             else M.getD (Lower.NativeKernel.EarArea.pairPerm v i * n +
                Lower.NativeKernel.EarArea.pairPerm v j) 0)).size) = j + (k - acc.size) := by
          simp only [Array.size_push]; omega
        simp only [hjj]
  · next hge =>
    have hlt : k < acc.size := by omega
    rw [dite_eq_left hlt]
termination_by n - j

private theorem extractPair_size (v : ℕ) (M : Array ℤ) (i : ℕ) (acc : Array (Array ℤ)) :
    (Lower.NativeKernel.EarArea.extractPair v M i acc).size = acc.size + (v + v - i) := by
  unfold Lower.NativeKernel.EarArea.extractPair
  dsimp only
  split
  · next hi =>
    rw [extractPair_size v M (i + 1)]
    simp only [Array.size_push]
    omega
  · next hge =>
    have : v + v - i = 0 := by omega
    simp [this]
termination_by (v + v) - i

private theorem extractPair_getElem (v : ℕ) (M : Array ℤ) (i : ℕ) (acc : Array (Array ℤ))
    (k : ℕ) (hk : k < (Lower.NativeKernel.EarArea.extractPair v M i acc).size) :
    (Lower.NativeKernel.EarArea.extractPair v M i acc)[k] =
      if h : k < acc.size then acc[k]
      else Lower.NativeKernel.EarArea.extractPairRow v (v + v) M (i + (k - acc.size)) 0
        (Array.mkEmpty (v + v)) := by
  unfold Lower.NativeKernel.EarArea.extractPair
  dsimp only
  split
  · next hi =>
    have hsz1 : (Lower.NativeKernel.EarArea.extractPair v M i acc).size = acc.size + (v + v - i) :=
      extractPair_size v M i acc
    have hsz2 : (Lower.NativeKernel.EarArea.extractPair v M (i + 1)
        (acc.push (Lower.NativeKernel.EarArea.extractPairRow v (v + v) M i 0 (Array.mkEmpty (v + v))))).size =
        acc.size + (v + v - i) := by
      rw [extractPair_size]; simp only [Array.size_push]; omega
    have hk' : k < (Lower.NativeKernel.EarArea.extractPair v M (i + 1)
        (acc.push (Lower.NativeKernel.EarArea.extractPairRow v (v + v) M i 0 (Array.mkEmpty (v + v))))).size := by
      omega
    rw [extractPair_getElem v M (i + 1) _ k hk']
    by_cases hk1 : k < acc.size
    · rw [dite_eq_left (by simp only [Array.size_push]; omega), dite_eq_left hk1,
        Array.getElem_push_lt hk1]
    · by_cases hk2 : k = acc.size
      · subst hk2
        rw [dite_eq_left (by simp only [Array.size_push]; omega), dite_eq_right hk1,
          Array.getElem_push_eq, Nat.sub_self, Nat.add_zero]
      · rw [dite_eq_right (by simp only [Array.size_push]; omega), dite_eq_right hk1]
        have hii : i + 1 + (k - (acc.push
            (Lower.NativeKernel.EarArea.extractPairRow v (v + v) M i 0 (Array.mkEmpty (v + v)))).size) =
            i + (k - acc.size) := by
          simp only [Array.size_push]; omega
        simp only [hii]
  · next hge =>
    have hlt : k < acc.size := by
      have hsz := extractPair_size v M i acc
      have h0 : v + v - i = 0 := by omega
      rw [hsz, h0, Nat.add_zero] at hk
      exact hk
    rw [dite_eq_left hlt]
termination_by (v + v) - i

private theorem extractPair_spec (v : ℕ) (M : Array ℤ) :
    let A := Lower.NativeKernel.EarArea.extractPair v M 0 (Array.mkEmpty (v + v))
    SchurShape (v + v) A ∧ ∀ i j : Fin (v + v), (A.getD i.val #[]).getD j.val 0 = permMat v M i j := by
  intro A
  have hsz : A.size = v + v := by
    dsimp [A]; rw [extractPair_size]; simp
  have hrow : ∀ i (hi : i < A.size),
      A[i] = Lower.NativeKernel.EarArea.extractPairRow v (v + v) M i 0 #[] := by
    intro i hi
    dsimp [A]
    rw [extractPair_getElem v M 0 #[] i hi]
    have h0 : (#[] : Array (Array ℤ)).size = 0 := rfl
    rw [dite_eq_right (by omega), h0, Nat.sub_zero, Nat.zero_add]
    rfl
  refine ⟨⟨hsz, fun i hi => ?_⟩, fun i j => ?_⟩
  · rw [hrow i hi, extractPairRow_size]; simp
  · have hiA : i.val < A.size := hsz.symm ▸ i.isLt
    have hget : A.getD i.val #[] = A[i.val] := by simp [Array.getD, hiA]
    rw [hget, hrow i.val hiA, extractPairRow_getD v (v + v) M i.val 0 _ j.val (by simp [j.isLt])]
    have h0 : (#[] : Array ℤ).size = 0 := rfl
    rw [dite_eq_right (by omega), h0, Nat.sub_zero, Nat.zero_add]
    unfold permMat
    by_cases heq : i = j
    · simp [heq]
    · have hij : (i.val == j.val) = false := beq_false_of_ne (fun h => heq (Fin.ext h))
      simp [heq, hij]

private theorem checkSymRowReal_spec {n : ℕ} (A : Array (Array ℤ)) (F : Fin n → Fin n → ℤ)
    (hF : ∀ i j : Fin n, (A.getD i.val #[]).getD j.val 0 = F i j)
    (i : ℕ) (hi : i < n) (j : ℕ) :
    Lower.NativeKernel.EarArea.checkSymRowReal n A i j = true ↔
      ∀ k : Fin n, j ≤ k.val → F ⟨i, hi⟩ k = F k ⟨i, hi⟩ := by
  unfold Lower.NativeKernel.EarArea.checkSymRowReal
  split
  · next hlt =>
    rw [hF ⟨i, hi⟩ ⟨j, hlt⟩, hF ⟨j, hlt⟩ ⟨i, hi⟩]
    split
    · next heq =>
      have heq' : F ⟨i, hi⟩ ⟨j, hlt⟩ = F ⟨j, hlt⟩ ⟨i, hi⟩ := by simpa using heq
      rw [checkSymRowReal_spec A F hF i hi (j + 1)]
      constructor
      · intro h k hk
        by_cases hkj : k.val = j
        · have hk' : k = ⟨j, hlt⟩ := Fin.ext hkj
          subst hk'; exact heq'
        · exact h k (by omega)
      · intro h k hk; exact h k (by omega)
    · next hne =>
      have hne' : F ⟨i, hi⟩ ⟨j, hlt⟩ ≠ F ⟨j, hlt⟩ ⟨i, hi⟩ := by simpa using hne
      constructor
      · intro h; simp at h
      · intro h; exact False.elim (hne' (h ⟨j, hlt⟩ (Nat.le_refl _)))
  · next hge =>
    constructor
    · intro _ k hk; omega
    · intro _; rfl
termination_by n - j

private theorem checkSymFromReal_spec {n : ℕ} (A : Array (Array ℤ)) (F : Fin n → Fin n → ℤ)
    (hF : ∀ i j : Fin n, (A.getD i.val #[]).getD j.val 0 = F i j) (i : ℕ) :
    Lower.NativeKernel.EarArea.checkSymFromReal n A i = true ↔
      ∀ x y : Fin n, i ≤ x.val → x.val < y.val → F x y = F y x := by
  unfold Lower.NativeKernel.EarArea.checkSymFromReal
  split
  · next hlt =>
    cases hj : Lower.NativeKernel.EarArea.checkSymRowReal n A i (i + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; simp at h
      · intro h
        have hm : ∀ k : Fin n, i + 1 ≤ k.val → F ⟨i, hlt⟩ k = F k ⟨i, hlt⟩ :=
          fun k hk => h ⟨i, hlt⟩ k (Nat.le_refl _) hk
        have ht := (checkSymRowReal_spec A F hF i hlt (i + 1)).mpr hm
        rw [ht] at hj; cases hj
    · simp only [↓reduceIte]
      have rowOk : ∀ k : Fin n, i + 1 ≤ k.val → F ⟨i, hlt⟩ k = F k ⟨i, hlt⟩ :=
        (checkSymRowReal_spec A F hF i hlt (i + 1)).mp hj
      rw [checkSymFromReal_spec A F hF (i + 1)]
      constructor
      · intro h x y hx hxy
        by_cases hxi : x.val = i
        · have hx' : x = ⟨i, hlt⟩ := Fin.ext hxi
          subst hx'; exact rowOk y hxy
        · exact h x y (by omega) hxy
      · intro h x y hx hxy; exact h x y (by omega) hxy
  · next hge =>
    constructor
    · intro _ x y hx _; omega
    · intro _; rfl
termination_by n - i

private theorem checkSymFromReal_all {n : ℕ} (A : Array (Array ℤ)) (F : Fin n → Fin n → ℤ)
    (hF : ∀ i j : Fin n, (A.getD i.val #[]).getD j.val 0 = F i j)
    (h : Lower.NativeKernel.EarArea.checkSymFromReal n A 0 = true) :
    ∀ i j : Fin n, F i j = F j i := by
  have hall := (checkSymFromReal_spec A F hF 0).mp h
  intro i j
  rcases Nat.lt_trichotomy i.val j.val with hij | hij | hij
  · exact hall i j (Nat.zero_le _) hij
  · have : i = j := Fin.ext hij
    subst this; rfl
  · exact (hall j i (Nat.zero_le _) hij).symm

theorem schurPairFast_sound {v : ℕ} (L : Terms v) (M : Array ℤ)
    (hmatEq : ∀ r col : Fin (v + v),
      (M.getD (r.val * (v + v) + col.val) 0 : ℚ) = (2000000 : ℚ) * matrix L r col)
    (hschur : Lower.NativeKernel.EarArea.schurPairFast v M = true) :
    pd L = true := by
  unfold Lower.NativeKernel.EarArea.schurPairFast at hschur
  dsimp only at hschur
  obtain ⟨hsymB, hrun⟩ := Bool.and_eq_true_iff.mp hschur
  have hex := extractPair_spec v M
  dsimp only at hex
  have hSymPerm : ∀ i j : Fin (v + v), permMat v M i j = permMat v M j i :=
    checkSymFromReal_all _ (permMat v M) hex.2 hsymB
  have hag0 : UpperAgreesReal (v + v) 0
      (Lower.NativeKernel.EarArea.extractPair v M 0 (Array.mkEmpty (v + v)))
      (DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix (permMat v M),
       DiskCovering.Energy.Schur.Exact.HermitianSchur.hZero (v + v)) := by
    intro i j _ _
    rw [hex.2 i j]
    simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.hView, DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix,
      Array.getD, i.isLt, j.isLt]
  have hzb0 : ZeroB (v + v)
      (DiskCovering.Energy.Schur.Exact.HermitianSchur.hOfMatrix (permMat v M),
       DiskCovering.Energy.Schur.Exact.HermitianSchur.hZero (v + v)) := by
    intro i j
    simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.hView, DiskCovering.Energy.Schur.Exact.HermitianSchur.hZero,
      Array.getD, i.isLt, j.isLt]
  rw [runSchurReal_eq (v + v) 0 _ _ hex.1 hag0 hzb0] at hrun
  have hCheck : DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt (permMat v M) = true := by
    unfold DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hSymPerm, hrun⟩
  have hSymM : ∀ i j : Fin (v + v),
      M.getD (i.val * (v + v) + j.val) 0 = M.getD (j.val * (v + v) + i.val) 0 := by
    intro i j
    by_cases heq : i = j
    · subst heq; rfl
    · let a := pairInvFin v i
      let b := pairInvFin v j
      have ha : pairPermFin v a = i := pairInvFin_right v i
      have hb : pairPermFin v b = j := pairInvFin_right v j
      have hab : a ≠ b := fun h => heq (by rw [← ha, ← hb, h])
      have hs := hSymPerm a b
      unfold permMat at hs
      have hba : b ≠ a := hab.symm
      simp only [hab, hba, ↓reduceIte] at hs
      change M.getD ((pairPermFin v a).val * (v + v) + (pairPermFin v b).val) 0 =
        M.getD ((pairPermFin v b).val * (v + v) + (pairPermFin v a).val) 0 at hs
      rwa [ha, hb] at hs
  have hSymL : ∀ i j : Fin (v + v), matrix L i j = matrix L j i := by
    intro i j
    have h1 := hmatEq i j
    have h2 := hmatEq j i
    have h3 : ((M.getD (i.val * (v + v) + j.val) 0 : ℤ) : ℚ) =
        ((M.getD (j.val * (v + v) + i.val) 0 : ℤ) : ℚ) := by
      exact_mod_cast hSymM i j
    nlinarith
  have hPD : ∀ x : Fin (v + v) → ℚ, x ≠ 0 →
      0 < ∑ i : Fin (v + v), ∑ j : Fin (v + v), x i * matrix L i j * x j := by
    intro x hx
    let y : Fin (v + v) → ℝ := fun a => (x (pairPermFin v a) : ℝ)
    have hnonneg := DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt_sound (permMat v M) hCheck y
    have hSplit : ∑ a : Fin (v + v), ∑ b : Fin (v + v), (permMat v M a b : ℝ) * y a * y b =
        (∑ a : Fin (v + v), ∑ b : Fin (v + v),
          ((M.getD ((pairPermFin v a).val * (v + v) + (pairPermFin v b).val) 0 : ℤ) : ℝ) * y a * y b) -
        ∑ a : Fin (v + v), y a * y a := by
      have hterm : ∀ a b : Fin (v + v), (permMat v M a b : ℝ) * y a * y b =
          ((M.getD ((pairPermFin v a).val * (v + v) + (pairPermFin v b).val) 0 : ℤ) : ℝ) * y a * y b -
            (if a = b then y a * y a else 0) := by
        intro a b
        unfold permMat
        dsimp only
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, Int.cast_sub, Int.cast_one, sub_mul, one_mul, pairPermFin]
        · simp only [hab, ↓reduceIte, sub_zero, pairPermFin]
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    have hPermSum1 : ∑ a : Fin (v + v), ∑ b : Fin (v + v),
        ((M.getD ((pairPermFin v a).val * (v + v) + (pairPermFin v b).val) 0 : ℤ) : ℝ) * y a * y b =
        ∑ i : Fin (v + v), ∑ j : Fin (v + v),
          ((M.getD (i.val * (v + v) + j.val) 0 : ℤ) : ℝ) * (x i : ℝ) * (x j : ℝ) := by
      refine Fintype.sum_bijective (pairPermFin v) (pairPermFin_bijective v) _ _ fun a => ?_
      exact Fintype.sum_bijective (pairPermFin v) (pairPermFin_bijective v) _ _ fun b => rfl
    have hPermSum2 : ∑ a : Fin (v + v), y a * y a = ∑ i : Fin (v + v), (x i : ℝ) * (x i : ℝ) :=
      Fintype.sum_bijective (pairPermFin v) (pairPermFin_bijective v) _ _ fun a => rfl
    rw [hSplit, hPermSum1, hPermSum2] at hnonneg
    have hxEx : ∃ i0 : Fin (v + v), x i0 ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨i0, hi0⟩ := hxEx
    have hxi0 : (0 : ℝ) < (x i0 : ℝ) * (x i0 : ℝ) :=
      mul_self_pos.mpr (by exact_mod_cast hi0)
    have hSumPos : (0 : ℝ) < ∑ i : Fin (v + v), (x i : ℝ) * (x i : ℝ) :=
      lt_of_lt_of_le hxi0 (Finset.single_le_sum (fun i _ => mul_self_nonneg (x i : ℝ)) (Finset.mem_univ i0))
    have hMR : (0 : ℝ) < ∑ i : Fin (v + v), ∑ j : Fin (v + v),
        ((M.getD (i.val * (v + v) + j.val) 0 : ℤ) : ℝ) * (x i : ℝ) * (x j : ℝ) := by
      linarith only [hnonneg, hSumPos]
    have hMQ : (0 : ℚ) < ∑ i : Fin (v + v), ∑ j : Fin (v + v),
        ((M.getD (i.val * (v + v) + j.val) 0 : ℤ) : ℚ) * x i * x j := by
      exact_mod_cast hMR
    have hEq : ∑ i : Fin (v + v), ∑ j : Fin (v + v),
        ((M.getD (i.val * (v + v) + j.val) 0 : ℤ) : ℚ) * x i * x j =
        (2000000 : ℚ) * ∑ i : Fin (v + v), ∑ j : Fin (v + v), x i * matrix L i j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmatEq i j]; ring
    rw [hEq] at hMQ
    nlinarith
  have hLDL := Lower.Classification.NativeBridge.ldl_check_of_posDef (matrix L) hSymL hPD
  unfold pd
  rwa [Exact.Certificate.FiniteTable.materialize_get (matrix L)]

theorem localPd_of_fast (p : Key) (hp : shape p = true) (w : Slot → ℕ)
    (tbl : Vector Triple 26) (ph : Vector Phase 136)
    (wArr : Array ℕ) (tblArr : Array (ℕ × ℕ × ℕ)) (phCos phSin : Array ℤ)
    (hwArr : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (htblArr : ∀ j : Face, tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (ph.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (ph.get k).sine)
    (base : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags → DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Cell) (hbase : ∀ e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags, (base e).form = (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows w tbl ph e).form)
    (cArr : Array ℤ) (c : Tags p → ℤ) (hc : ∀ e : Tags p, cArr.getD e.val 0 = c e)
    (hpd : Lower.NativeKernel.EarArea.pdFastIntFlat 148 2000000
      (Lower.NativeKernel.EarArea.addLocalExtraFlat 74 (localOffArr.get p)
        (localEdgesArr.get p) (localFacesArr.get p)
        (Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 74 true wArr tblArr phCos phSin cArr) cArr) = true) :
    pd (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined (lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective) c (family p base)) = true :=
  DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pdFastIntFlat_sound _ 2000000 (by decide) _
    (localMat_eq p hp w tbl ph wArr tblArr phCos phSin hwArr htblArr hcos hsin base hbase cArr c hc) hpd

theorem localPd_of_schurFast (p : Key) (hp : shape p = true) (w : Slot → ℕ)
    (tbl : Vector Triple 26) (ph : Vector Phase 136)
    (wArr : Array ℕ) (tblArr : Array (ℕ × ℕ × ℕ)) (phCos phSin : Array ℤ)
    (hwArr : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (htblArr : ∀ j : Face, tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (ph.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (ph.get k).sine)
    (base : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags → DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Cell) (hbase : ∀ e : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.Tags, (base e).form = (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rows w tbl ph e).form)
    (cArr : Array ℤ) (c : Tags p → ℤ) (hc : ∀ e : Tags p, cArr.getD e.val 0 = c e)
    (hschur : Lower.NativeKernel.EarArea.schurPairFast 74
      (Lower.NativeKernel.EarArea.addLocalExtraFlat 74 (localOffArr.get p)
        (localEdgesArr.get p) (localFacesArr.get p)
        (Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 74 true wArr tblArr phCos phSin cArr) cArr) = true) :
    pd (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.combined (lift embed DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.objective) c (family p base)) = true :=
  schurPairFast_sound _ _
    (localMat_eq p hp w tbl ph wArr tblArr phCos phSin hwArr htblArr hcos hsin base hbase cArr c hc) hschur

end

end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
