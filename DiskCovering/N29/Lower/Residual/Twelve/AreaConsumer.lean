module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price
open Bridge.Receiver.BridgeLeaf (Slot)
open DiskCovering.N29.Lower.Residual.Receiver (prices shell table)
open Geometry.Basic (cross dot sqNorm vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section

def phaseValid (id : Id) (p : Vector Phase 136) : Bool :=
  let t := table id
  decide (∀ k : Fin 136,(p.get k).checked=true ∧ rowPhase (p.get k) t (pair k).1 (pair k).2)

def coins (row : Fin 416) (i : Tags) := (prices row).getD i.val 0
def plainCheck (id : Id) : Bool :=
  let ref := index id
  if h : 0≤ref ∧ ref<134 then
    let j : Fin 416 := ⟨ref.toNat,by omega⟩
    let w := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id
    let t := faceTable w
    let p := phaseTable id
    let b := rows w t p
    let c := coins j
    decide ((prices j).size=271 ∧ realRows w t) && (phaseValid id p && (numeric c b && pd (total c b)))
  else false

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

theorem get_area {m : ℕ} [NeZero m] (f : Fin m→Node) (z : Node→Point) :
    value z (area f)=∑ i : Fin m,flow (z (f i)) (z (f (i+1))) := by
  simp only [area,det,value_weight,value_all,value_one,Form.Atom.value,flow,←Finset.sum_div]
  norm_num;ring

theorem get_triangle (t : Triple) (z : Node→Point) :
    value z (tri t)=orient (z (center t.1)) (z (center t.2.1)) (z (center t.2.2))/2 := by
  simp only [tri,value_weight,value_append,det,value_one,Form.Atom.value]
  dsimp [orient,cross,vsub];push_cast;ring

theorem get_list (z : Node→Point) (m : ℕ) (f : ℕ→Expr) :
    value z (((List.range m).map f).flatten)=∑ k∈Finset.range m,value z (f k) := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem area_values (K : CanonicalAnnulus Y) (T : Orientation A.labels) (w : Face→Point) :
    value (place K w) (area O)=ownerPoly K ∧ value (place K w) (area Snode)=shellPoly K ∧
      value (place K w) (fanSum K.w)=shellsArea K T := by
  refine ⟨?_,?_,?_⟩
  · simp only [get_area,O,center_at,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.owner,ownerPoly,flow]
  · simp only [get_area,Snode,center_at,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.shell,shellPoly]
  · simp only [fanSum,value_all,get_list,get_triangle,ss,center_at,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.owner,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.shell,shellsArea]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j hj
    exact (shell_raw K T i j (Finset.mem_range.mp hj)).symm

theorem objective_value (K : CanonicalAnnulus Y) (w : Face→Point) : value (place K w) objective=charge (anchor K) := by
  simp only [objective,charge,get_area,value_append,value_weight,value_all,sq,value_one,Form.Atom.value,q_at,flow,
    Finset.sum_add_distrib,←Finset.sum_div]
  push_cast;ring

private theorem valid_area (K : CanonicalAnnulus Y) (T : Orientation A.labels) (tax : ThreeCaps K T) (w : Face→Point)
    (k : Fin 6) : Valid (place K w) r (bounds K.w k) := by
  obtain ⟨O',S',F'⟩ := area_values K T w
  fin_cases k <;> simp [Valid,bounds,O',S',F',value_weight,value_append] <;>
    first | exact tax.full | exact tax.core | exact tax.strip | linarith only [tax.nonnegative.1,tax.nonnegative.2]

theorem feasible (K : CanonicalAnnulus Y) (T : Orientation A.labels) (caps : ThreeCaps K T)
    (id : Id) (same : K.w=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id) (t : Vector Triple 26) (p : Vector Phase 136)
    (hw : realRows K.w t) (cached : phaseValid id p=true) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ w : Face→Point,∀ e,Valid (place K w) r (rows K.w t p e) := by
  obtain ⟨w,face⟩ := source_placement K t hw hc
  let z := place K w
  have tx (i : Slot) : Valid z r (hand i) ∧ Valid z r (equalHand i) ∧ Valid z r (unit i) := by
    obtain ⟨U,E,H⟩ := handover K hc i
    simp only [hand,equalHand,unit,Valid,ite_true,ite_false,Bool.false_eq_true,norm,sc,sq,O,value_weight,
      value_append,value_one,Form.Atom.value,z,q_at,center_at,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.owner]
    have dotSelf : Geometry.Basic.dot (anchor K i) (anchor K i)=sqNorm (anchor K i) := by dsimp [Geometry.Basic.dot,sqNorm];ring
    rw [dotSelf]
    norm_num
    split_ands <;> linarith only [U,E,H]
  have rodE (j : Face) (i : Fin 3) : value z (rod t j i)≤r^2 ∧ value z (rod t j i)=value z (rod t j 0) := by
    simpa only [rod,sq,value_one,Form.Atom.value,z] using face j i
  have faceBound (j : Face) : Valid z r (facial t j) := by
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (rodE j k).1)
    simpa [facial,Valid,value_all] using sum
  have eqFace (j : Face) (k : Fin 2) : Valid z r (equalFace t j k) := by
    simp [equalFace,Valid,(rodE j k.succ).2]
  unfold phaseValid at cached
  dsimp only at cached
  have phaseFacts := of_decide_eq_true cached
  have omegaP (k : Fin 136) : Valid z r (interval (pair k).1 (pair k).2 (p.get k)) := by
    have H := phaseFacts k
    have price := original_support K id same hc hu (pair k).1 (pair k).2 (p.get k) H.1 H.2.1 H.2.2
    simpa [Valid,interval,sc,det,z,Form.Atom.value,q_at,sub_eq_add_neg] using price
  refine ⟨w,fun e => ?_⟩
  unfold rows
  split
  · exact (tx _).1
  split
  · exact faceBound _
  split
  · exact valid_area K T caps w _
  split
  · exact omegaP _
  split
  · exact eqFace _ _
  split
  · exact (tx _).2.1
  · exact (tx _).2.2

theorem exclude_plain {id : Id} (checked : plainCheck id=true) (K : CanonicalAnnulus Y) (same : K.w=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id)
    (hn : n=29) (dis : Disjoint Q (positiveOwners d)) (tax : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.StarTax.Budget Y)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  unfold plainCheck at checked
  dsimp only at checked
  split at checked
  next h =>
    obtain ⟨src,rst⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨phase,rst⟩ := Bool.and_eq_true_iff.mp rst
    obtain ⟨num,pd⟩ := Bool.and_eq_true_iff.mp rst
    obtain ⟨T,tax⟩ := three_caps K hn dis tax
    have srcFacts : (prices ⟨(index id).toNat,by omega⟩).size=271 ∧
        realRows (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id) (faceTable (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id)) := of_decide_eq_true src
    have real : realRows K.w (faceTable (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id)) := same.symm ▸ srcFacts.2
    obtain ⟨w,all⟩ := feasible K T tax id same _ _ real phase hc hu
    rw [same] at all
    exact expense (place K w) hc.1 hu all num pd ((original_charge K).trans_eq (objective_value K w).symm)
  next => contradiction

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price
