module

public import DiskCovering.N29.Lower.B17.MarkedLedgerData
public import DiskCovering.N29.Lower.B17.RadialExtraExit
meta import DiskCovering.N29.Lower.B17.MarkedLedgerData
meta import DiskCovering.N29.Lower.B17.RadialExtraExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle vsmul)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra Classification.TenInnerRadial Geometry.Rod.TwoLayerBoundaryCount Exact.Interval
open scoped BigOperators

abbrev Slot := Fin 26
abbrev State := Fin 29 × Fin 29
def sourceState (w : List Int) (j : Slot) : State :=
  let vs := fs w (j.val+1)
  if j.val<16 then (site (vs.getD 0 0),site (chord (j.val+1)).1) else (site (vs.getD 0 0),site (vs.getD 2 0))
def targetState (w : List Int) (j : Slot) : State :=
  let vs := fs w (j.val+1)
  if j.val<16 then (site (vs.getD 0 0),site (chord (j.val+1)).2) else (site (vs.getD 1 0),site (vs.getD 2 0))
def oldSite (w : List Int) (j : Slot) := if j.val<16 then (sourceState w j).2 else (sourceState w j).1
def kind (j : Slot) : Fin 3 := if j.val=0 then 2 else if j.val<16 then 0 else 1
def ownerSet := Finset.univ.image (fun j : Fin 17 => site j.val)
def covered (w : List Int) := decide (Function.Injective (sourceState w) ∧ Function.Injective (targetState w) ∧
  Finset.univ.image (sourceState w)=Finset.univ.image (targetState w) ∧ Function.Injective (oldSite w) ∧
  ∀ a b : Fin 2,a≠b → Finset.univ.image (oldSite w)=(ordinarySites a b).erase 1)
theorem checked : Fan.B17Unit22.FanFine.radialWords.all (fun row => validFaces row.word && covered row.word)=true := by native_decide

theorem records {w : List Int} {i : Nat} (special : Fan.B17Unit22.FanFine.isRadial w i=true) : validFaces w=true ∧ covered w=true := by
  obtain ⟨row,known,match_⟩ := List.any_eq_true.mp special
  obtain ⟨_,e,_⟩ := of_decide_eq_true match_
  exact e ▸ Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked row known)

theorem labels (a b : Fin 2) (ne : a≠b) :
    (ordinarySites a b).filter (fun j => j.val<17)=ownerSet ∧
    (ordinarySites a b).filter (fun j => j∈markedSites a b)=markedSites a b ∧
    (1:Fin 29)∈ordinarySites a b ∧ (1:Fin 29)∉markedSites a b := by
  revert a b ne; native_decide
theorem charge_numbers : (∑ j : Slot,constants (kind j))=15*constants 0+10*constants 1+constants 2 := by native_decide
theorem strict : 15*constants 0+10*constants 1+constants 2+earCap+DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra.cap <
    (demand+2*advanceRate)*(31415/10000) := by norm_num [constants,demand,weight,lam,earCap,DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra.cap,advanceRate,rimWeight]

noncomputable section
def polynomial (coeffs : List (Nat × Nat × Nat × ℚ)) (x y s : ℝ) :=
  (coeffs.map fun term => (term.2.2.2:ℝ)*x^term.1*y^term.2.1*s^term.2.2.1).sum
def price (z : Fin 29→Point) (a b : Fin 2) (state : State) :=
  let s := (length (z state.1)-A)/3
  let v := length (z state.2)-(Q-1)
  let d := Geometry.Basic.SignedAngle.value (z state.1) (z state.2)/(61/100)
  polynomial potential s v d+(if state.1∈markedSites a b then polynomial correction s v d else 0)
def earned (z : Fin 29→Point) (a b : Fin 2) (j : Fin 29) :=
  fixedMass (length (z j))+(if j.val<17 then rimMass (length (z j)) else 0)+
    (if j∈markedSites a b then (lam:ℝ)*harmonic (z j) (z (deep a)) else 0)
def turn (z : Fin 29→Point) (j : Slot) : ℝ :=
  if j.val<16 then DiskCovering.N29.Lower.B17.B17Unit22.TipChain.angle (fun v => z (site v)) (j.val+1) else 0

theorem earned_sum (z : Fin 29→Point) (a b : Fin 2) (ne : a≠b) :
    ∑ j∈ordinarySites a b,earned z a b j=remainingMass z a b := by
  obtain ⟨owners,marks,_,_⟩ := labels a b ne
  have inj : Function.Injective (fun j : Fin 17 => site j.val) := by native_decide
  simp only [earned,remainingMass,Finset.sum_add_distrib,←Finset.sum_filter,owners,marks,ownerSet,Finset.sum_image inj.injOn]

theorem total_turn {w : List Int} {z : Fin 29→Point} (ring : DiskCovering.N29.Lower.B17.B17Unit22.TipChain.Ring w (fun v => z (site v))) :
    ∑ j : Slot,turn z j=2*Real.pi := by
  have algebra : (∑ j : Slot,turn z j)=((1::ordinary).map (DiskCovering.N29.Lower.B17.B17Unit22.TipChain.angle (fun v => z (site v)))).sum := by
    norm_num [turn,Slot,ordinary,List.range_succ,Fin.sum_univ_succ]
  exact algebra.trans (closed_angles ring)

theorem telescope (w : List Int) (z : Fin 29→Point) {a b : Fin 2} (ne : a≠b) (ok : covered w=true) :
    (∑ j : Slot,price z a b (sourceState w j))=(∑ j : Slot,price z a b (targetState w j)) ∧
    (∑ j : Slot,earned z a b (oldSite w j))+earned z a b 1=remainingMass z a b := by
  obtain ⟨hs,ht,equal,ho,how⟩ := of_decide_eq_true ok
  have ids := congrArg (fun S : Finset State => ∑ v∈S,price z a b v) equal
  simp only [Finset.sum_image hs.injOn,Finset.sum_image ht.injOn] at ids
  have costs := congrArg (fun S : Finset (Fin 29) => ∑ v∈S,earned z a b v) (how a b ne)
  rw [Finset.sum_image ho.injOn] at costs
  refine ⟨ids,?_⟩
  rw [costs,Finset.sum_erase_add _ _ (labels a b ne).2.2.1,earned_sum z a b ne]

theorem scale_eq : (Classification.B17Unit22.OrdinaryFoot.q:ℝ)=Q := by norm_num [Classification.B17Unit22.OrdinaryFoot.q]

def earBox : Bounds := ⟨3609/800-1,3609/800⟩
theorem ear_checked : RadialExtra.Box.fixedOK earBox=true ∧ (angleRow earBox (3609/800)).check earBox (3609/800)=true ∧
    RadialExtra.Box.fixedPay earBox+rimWeight*(angleRow earBox (3609/800)).upper≤earCap := by native_decide

theorem ear_bound {w : List Int} {p : Nat→Point} (r : DiskCovering.N29.Lower.B17.B17Unit22.TipChain.Ring w p) : fixedMass (length (p 1))+rimMass (length (p 1))≤(earCap:ℝ) := by
  obtain ⟨W,rad,near,_⟩ := r.switches 1
  have rr := length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤1)
    (show sqDist (p 1) W≤1^2 by simpa using near)
  have tri := length_vsub_triangle W (p 1) (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap W (p 1)] at tri
  have normW : length W=Q := (sq_eq_sq₀ (length_nonneg _) (by norm_num)).mp (by
    rw [length_sq,←scale_eq]
    exact rad)
  rw [normW] at tri
  have upper : length (p 1)≤(Classification.B17Unit22.OrdinaryFoot.q:ℝ) := (r.radial 1).2
  rw [scale_eq] at upper
  have inBox : Contains earBox (length (p 1)) := ⟨by norm_num [earBox] at tri rr ⊢;linarith,
    by simpa only [earBox,Rat.cast_div,Rat.cast_ofNat,Q] using upper⟩
  have fixed := fixed_sound ear_checked.1 inBox
  have rim := (angleRow earBox (3609/800)).sound ear_checked.2.1 inBox
  have price := mul_le_mul_of_nonneg_left rim (show (0:ℝ)≤rimWeight by norm_num [rimWeight])
  unfold rimMass
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at price
  have bill := (Rat.cast_le (K:=ℝ)).mpr ear_checked.2.2
  push_cast at bill
  exact (add_le_add fixed price).trans bill

def unpaid (w : List Int) (z : Fin 29→Point) (a b : Fin 2) (j : Slot) : Prop :=
  (constants (kind j):ℝ)+price z a b (targetState w j)-price z a b (sourceState w j) <
    earned z a b (oldSite w j)+(advanceRate:ℝ)*turn z j

def defect {n : Nat} (w : List Int) (d : Fin n→Point) (label : Fin 29 ↪ Fin n) : Prop :=
  ∃ a b : Fin 2,a≠b ∧ length (pairAt d label a)≤E ∧ A<length (pairAt d label b) ∧
      ∃ j : Slot,unpaid w (scaledSite d label) a b j

theorem original_face {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) {i : Nat}
    (special : Fan.B17Unit22.FanFine.isRadial T.word i=true) (H : placed d T.label) :
    defect T.word d T.label := by
  obtain ⟨a,b,ne,near,far,budget⟩ := H
  refine ⟨a,b,ne,near,far,?_⟩
  let z := scaledSite d T.label
  let w := T.word
  obtain ⟨vf,data⟩ := records special
  have ring := from_original w D.incidences.recurs L.covering hu T.arcs vf T.faces_mem
  have same : scaled d T.label = fun i => z (site i) := by
    funext i
    change vsmul (Classification.B17Unit22.OrdinaryFoot.q:ℝ) (d (T.label (site i)))=vsmul Q (d (T.label (site i)))
    rw [scale_eq]
  have originalRing : DiskCovering.N29.Lower.B17.B17Unit22.TipChain.Ring w (fun i => z (site i)) := same ▸ ring
  have rt := total_turn originalRing
  have ear : earned z a b 1≤(earCap:ℝ) := by
    have one : site 1=(1:Fin 29) := by decide
    simpa [earned,(labels a b ne).2.2.2,one] using ear_bound originalRing
  obtain ⟨fees,total⟩ := telescope w z ne data
  by_contra absent
  have fail (j : Slot) : ¬unpaid w z a b j := fun h => absent ⟨j,h⟩
  have paid (j : Slot) : earned z a b (oldSite w j)+(advanceRate:ℝ)*turn z j ≤
      (constants (kind j):ℝ)+price z a b (targetState w j)-price z a b (sourceState w j) :=
    le_of_not_gt (fail j)
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => paid j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,rt,fees,add_sub_cancel_right] at all
  have ct : (∑ j : Slot,(constants (kind j):ℝ))=15*(constants 0:ℝ)+10*(constants 1:ℝ)+constants 2 := by exact_mod_cast charge_numbers
  have price' := (Rat.cast_lt (K:=ℝ)).mpr strict
  push_cast at price'
  have πlo := mul_le_mul_of_nonneg_left (show (31415/10000:ℝ)≤Real.pi by linarith only [Real.pi_gt_d4])
    (show 0≤(demand:ℝ)+2*(advanceRate:ℝ) by norm_num [demand,weight,lam,rimWeight,advanceRate])
  change (demand:ℝ)*Real.pi-(DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra.cap:ℝ)≤remainingMass z a b at budget
  linarith only [all,ct,ear,total,budget,price',πlo]

end
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger
