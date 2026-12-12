module

public import DiskCovering.N29.Lower.Residual.Nine.EarAreaModel
public import DiskCovering.N29.Lower.Residual.Nine.EarAreaLoss

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (dot length sqNorm)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price Fin.NatCast
open scoped BigOperators Classical
noncomputable section

def lowerFace : ℚ := 12990380957/10^10
def areaCells (w : Slot→ℕ) (loss : ℚ) : Fin 6→Cell :=
  let h := area Snode
  let fan := fanSum w
  ![⟨area O,39*faceCap,0,false⟩,⟨h,13*faceCap,0,false⟩,⟨h++fan,22*faceCap,0,false⟩,
    ⟨weight (-1) (h++fan),loss-22*lowerFace,0,false⟩,
    ⟨weight (-1) h,loss-13*lowerFace,0,false⟩,⟨weight (-1) fan,loss-9*lowerFace,0,false⟩]
def accounts (loss : ℚ) (w : Slot→ℕ) (T : Vector Triple 26) (p : Vector Phase 136) (e : Fin 271) : Cell :=
  if h : e.val<17 then hand ⟨e.val,h⟩
  else if h : e.val<43 then facial T ⟨e.val-17,by omega⟩
  else if h : e.val<49 then areaCells w loss ⟨e.val-43,by omega⟩
  else if h : e.val<185 then
    let k : Fin 136 := ⟨e.val-49,by omega⟩
    interval (pair k).1 (pair k).2 (p.get k)
  else if h : e.val<237 then equalFace T ⟨(e.val-185)/2,by omega⟩ (((e.val-185:ℕ):Fin 2))
  else if h : e.val<254 then equalHand ⟨e.val-237,by omega⟩
  else unit ⟨e.val-254,by omega⟩

def within (w : Slot→ℕ) (p : Vector Phase 136) : Prop := ∀ k : Fin 136,
  let xy:=pair k
  (p.get k).checked=true ∧ (p.get k).lo≤lo w xy.1 xy.2 ∧ hi w xy.1 xy.2≤(p.get k).hi
instance (w p) : Decidable (within w p) := by unfold within;infer_instance

def realFaces (w : Slot→ℕ) (t : Vector Triple 26) := ∀ j,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.vertices (t.get j)∈annulus w
instance (w t) : Decidable (realFaces w t) := by unfold realFaces;infer_instance

def wallet (loss : ℚ) (w : Slot→ℕ) (v : Array ℤ) (p : Vector Phase 136) :=
  numeric (fun e => v.getD e.val 0) (accounts loss w (table w) p)

def check (loss : ℚ) (w : Slot→ℕ) (v : Array ℤ) (p : Vector Phase 136) : Bool :=
  let t:=table w
  let b:=accounts loss w t p
  let c:=fun e : Fin 271 => v.getD e.val 0
  decide (v.size=271 ∧ (faces w).length=26 ∧ realFaces w t ∧ within w p) &&
    (numeric c b && pd (combined objective c b))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {P : ShellPatch (positiveOwners d) Q A.labels.1}
variable {hs : P.size=9} {B : Placed A Q hb P hs}

def owner (K : Canonical B) := ∑ i : Slot,flow (point K (K.o i)) (point K (K.o (i+1)))
def shell (K : Canonical B) := ∑ j : S,flow (point K (K.s j)) (point K (K.s (j+1)))
def strip (K : Canonical B) := ∑ i : Slot,∑ j∈Finset.range (K.w i-1),
  let e : S:=(cursor K.w i.val+j:S)
  orient (point K (K.s (e+1))) (point K (K.s e)) (point K (K.o i))/2

structure Measured (K : Canonical B) (loss : ℚ) : Prop where
  total : owner K≤39*(faceCap:ℝ)*r^2
  central : shell K≤13*(faceCap:ℝ)*r^2
  joined : shell K+strip K≤22*(faceCap:ℝ)*r^2
  joined_low : (22*(lowerFace:ℝ)-(loss:ℝ))*r^2≤shell K+strip K
  central_low : (13*(lowerFace:ℝ)-(loss:ℝ))*r^2≤shell K
  strip_low : (9*(lowerFace:ℝ)-(loss:ℝ))*r^2≤strip K

theorem measurable (K : Canonical B) (v : Face→Point) :
    value (placement K v) (area O)=owner K ∧ value (placement K v) (area Snode)=shell K ∧
    value (placement K v) (fanSum K.w)=strip K := by
  refine ⟨?_,?_,?_⟩
  · simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.get_area,O,Area.center_at,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atOwner,owner]
  · simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.get_area,Snode,Area.center_at,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atShell,shell]
  · simp only [fanSum,value_all,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.get_list,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.get_triangle,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.ss,Area.center_at,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atOwner,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atShell,strip,Nat.cast_add]

theorem physical_charge (K : Canonical B) (v : Face→Point) :
    (floorCharge:ℝ)≤value (placement K v) objective := by
  obtain ⟨g,h⟩ := K.ordered
  have J := jensen h
  have id : value (placement K v) objective=charge (phasePoint K) := by
    simp only [objective,charge,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.get_area,value_append,value_weight,value_all,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sq,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_one,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,
      Area.q_at,flow,Finset.sum_add_distrib,←Finset.sum_div]
    push_cast;ring
  exact id.symm ▸ J

private theorem area_ok (K : Canonical B) (loss : ℚ) (H : Measured K loss) (v : Face→Point) (i : Fin 6) :
    Valid (placement K v) r (areaCells K.w loss i) := by
  obtain ⟨ow,sh,fan⟩ := measurable K v
  fin_cases i <;> simp [areaCells,Valid,value_append,value_weight,ow,sh,fan] <;>
    linarith only [H.total,H.central,H.joined,H.joined_low,H.central_low,H.strip_low]
theorem feasible (K : Canonical B) (loss : ℚ) (caps : Measured K loss)
    (t : Vector Triple 26) (p : Vector Phase 136) (src : realFaces K.w t) (cached : within K.w p)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ w : Face→Point,∀ e : Fin 271,Valid (placement K w) r (accounts loss K.w t p e) := by
  obtain ⟨w,face⟩ := Area.source_placement K t src hc
  let z := placement K w
  have tx (i : Slot) : Valid z r (hand i) ∧ Valid z r (equalHand i) ∧ Valid z r (unit i) := by
    obtain ⟨U,E,H⟩ := handover K hc i
    simp only [hand,equalHand,unit,Valid,ite_true,ite_false,Bool.false_eq_true,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.norm,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sc,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sq,O,value_weight,
      value_append,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_one,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,z,q_at,center_at,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atOwner]
    have dotSelf : Geometry.Basic.dot (phasePoint K i) (phasePoint K i)=sqNorm (phasePoint K i) := by dsimp [Geometry.Basic.dot,sqNorm];ring
    rw [dotSelf]
    norm_num; split_ands <;> linarith only [U,E,H]
  have rodE (j : Face) (i : Fin 3) : value z (rod t j i)≤r^2 ∧ value z (rod t j i)=value z (rod t j 0) := by
    simpa only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.rod,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sq,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.value_one,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,z] using face j i
  have faceBound (j : Face) : Valid z r (facial t j) := by
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => (rodE j k).1)
    simpa [facial,Valid,value_all] using sum
  have eqFace (j : Face) (k : Fin 2) : Valid z r (equalFace t j k) := by
    simp [equalFace,Valid,(rodE j k.succ).2]
  have omegaP (k : Fin 136) : Valid z r (interval (pair k).1 (pair k).2 (p.get k)) := by
    have H := cached k
    have price := phase_cap K hc hu (pair k).1 (pair k).2 (p.get k) H
    simpa [Valid,interval,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.sc,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.det,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,z,sub_eq_add_neg] using price
  refine ⟨w,fun e => ?_⟩
  unfold accounts
  split
  · exact (tx _).1
  split
  · exact faceBound _
  split
  · exact area_ok K loss caps w _
  split
  · exact omegaP _
  split
  · exact eqFace _ _
  split
  · exact (tx _).2.1
  · exact (tx _).2.2

theorem excludes (K : Canonical B) (loss : ℚ) (caps : Measured K loss) (v : Array ℤ) (p : Vector Phase 136)
    (test : check loss K.w v p=true) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  obtain ⟨src,res⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨num,psd⟩ := Bool.and_eq_true_iff.mp res
  obtain ⟨_,_,real,cached⟩ := of_decide_eq_true src
  obtain ⟨w,paid⟩ := feasible K loss caps (table K.w) p real cached hc hu
  exact expense (placement K w) hc.1 hu paid num psd (physical_charge K w)

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area
