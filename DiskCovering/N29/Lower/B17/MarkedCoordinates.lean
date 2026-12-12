module

public import DiskCovering.N29.Lower.B17.MarkedLedger
public import DiskCovering.N29.Lower.B17.Fan.Radii
public import DiskCovering.Energy.Analytic.RadialEndpointCapacity
meta import DiskCovering.N29.Lower.B17.MarkedLedger

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger
open Geometry.Basic (dot length length_le_of_sq_le length_vsub_triangle vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle

/-- The two endpoints of each original directed state are both vertices of
the current actual face. Marked states share a further actual face with X. -/
def IndexedState (w : List Int) (j : Slot) (s : State) : Prop :=
  s.2.val<17 ∧ s.1.val∈fs w (j.val+1) ∧ s.2.val∈fs w (j.val+1) ∧
    ∀ a b : Fin 2,a≠b → s.1∈markedSites a b →
      ∃ k : Fin 39,s.1.val∈fs w k.val ∧ (deep a).val∈fs w k.val
instance (w : List Int) (j : Slot) (s : State) : Decidable (IndexedState w j s) := by
  unfold IndexedState
  infer_instance

def IndexedSlot (w : List Int) (j : Slot) : Prop :=
  (∀ s∈[sourceState w j,targetState w j],IndexedState w j s) ∧
  (j.val<16 → (sourceState w j).1=(targetState w j).1 ∧
     (sourceState w j).2=site (chord (j.val+1)).1 ∧ (targetState w j).2=site (chord (j.val+1)).2) ∧
  (16≤j.val → (sourceState w j).2=(targetState w j).2)
instance (w : List Int) (j : Slot) : Decidable (IndexedSlot w j) := by
  unfold IndexedSlot
  letI : Decidable (∀ s∈[sourceState w j,targetState w j],IndexedState w j s) :=
    List.decidableBAll (IndexedState w j) _
  infer_instance

def indexed (w : List Int) := decide (∀ j : Slot,IndexedSlot w j)
theorem source_indices : Fan.B17Unit22.FanFine.radialWords.all (fun row => indexed row.word)=true := by native_decide

noncomputable section
def δ (z : Fin 29→Point) (s : State) := Geometry.Basic.SignedAngle.value (z s.1) (z s.2)

structure StateDomain (z : Fin 29→Point) (a b : Fin 2) (s : State) : Prop where
  shell : length (z s.1)∈Set.Icc A (441631/100000)
  owner : length (z s.2)∈Set.Icc (Q-1) (441631/100000)
  phase : |δ z s|≤607/1000
  rod : sqDist (z s.1) (z s.2)≤4
  marked : s.1∈markedSites a b → length (vsub (z s.1) (z (deep a)))≤2 ∧ length (z s.1)≤2+E

structure ChartDomain (w : List Int) (z : Fin 29→Point) (a b : Fin 2) (j : Slot) : Prop where
  start : StateDomain z a b (sourceState w j)
  stop : StateDomain z a b (targetState w j)
  common : ∃ o,∀ s∈[sourceState w j,targetState w j],sqDist (z s.1) o≤1 ∧ sqDist (z s.2) o≤1
  ownerStep : j.val<16 → (sourceState w j).1=(targetState w j).1 ∧
    δ z (targetState w j)-δ z (sourceState w j)=turn z j
  shellStep : 16≤j.val → (sourceState w j).2=(targetState w j).2

theorem phase_bound {S O : Point} (low : Q-1≤length O) (rod : sqDist S O≤4) :
    |Geometry.Basic.SignedAngle.value S O|≤607/1000 := by
  norm_num [Q] at low
  have positive : 0<length O := by linarith only [low]
  have range := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (r:=2) (w:=O) (x:=S)
    (by norm_num) (by linarith only [low]) (by norm_num; exact rod)
  have ratio : 2/length O≤1600/2809 := (div_le_iff₀ positive).mpr (by linarith only [low])
  have ratQ : (1600/2809:ℚ)<(Exact.Interval.RationalTrig.sinRadianBounds (607/1000)).1 := by native_decide
  have rat := (Rat.cast_lt (K:=ℝ)).mpr ratQ
  push_cast at rat
  have trig := (Real.arcsin_lt_iff_lt_sin (by norm_num : (1600/2809:ℝ)∈Set.Icc (-1) 1)
    (by constructor <;> linarith only [Real.pi_gt_three] :
      (607/1000:ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2))).mpr
    (rat.trans_le (by simpa using (Exact.Interval.RationalTrig.sinRadian_enclosed (607/1000) (by norm_num)).1))
  rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.VectorAngle.angle_symm]
  exact range.trans ((Real.arcsin_le_arcsin ratio).trans trig.le)

private theorem origin_triangle (x y : Point) : length x≤length (vsub x y)+length y := by
  simpa [vsub] using length_vsub_triangle x y (0,0)

theorem actual_chart {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (hu : r≤(Root.cap:ℝ))
    {i : Nat} (special : Fan.B17Unit22.FanFine.isRadial T.word i=true) {a b : Fin 2}
    (ne : a≠b) (near : length (pairAt d T.label a)≤E) (j : Slot) :
    ChartDomain T.word (scaledSite d T.label) a b j := by
  let z := scaledSite d T.label
  let w := T.word
  have ring := from_original w D.incidences.recurs L.covering hu T.arcs (records special).1 T.faces_mem
  obtain ⟨row,known,match_⟩ := List.any_eq_true.mp special
  obtain ⟨_,e,_⟩ := of_decide_eq_true match_
  have wi : indexed w=true := by
    change indexed T.word=true
    rw [←e]
    exact List.all_eq_true.mp source_indices row known
  unfold indexed at wi
  have entry := (of_decide_eq_true wi : ∀ k : Slot,IndexedSlot w k) j
  unfold IndexedSlot at entry
  obtain ⟨membership,soo,sso⟩ := entry
  unfold IndexedState at membership
  have atSite (v : Fin 29) : scaled d T.label v.val=z v := by
    have eq : site v.val=v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    simp only [scaled,scaledSite,z,eq,scale_eq]
  have support (k : Fin 39) : ∃ o,∀ v : Fin 29,v.val∈fs w k.val → sqDist (z v) o≤1 := by
    obtain ⟨o,h⟩ := ring.common k
    exact ⟨o,fun v hv => atSite v ▸ h v.val hv⟩
  obtain ⟨o,ho⟩ := support ⟨j.val+1,by omega⟩
  have common (s : State) (m : s∈[sourceState w j,targetState w j]) : sqDist (z s.1) o≤1 ∧ sqDist (z s.2) o≤1 :=
    ⟨ho _ (membership s m).2.1,ho _ (membership s m).2.2.1⟩
  have high (v : Fin 29) : length (z v)≤441631/100000 := atSite v ▸ Fan.B17Unit22.FanProduct.site_max (label:=T.label) L coarse v.val
  have rod {x y o : Point} (hx : sqDist x o≤1) (hy : sqDist y o≤1) : sqDist x y≤4 := by
    have K := same_ball (r:=1) (by simpa using hx) (by simpa using hy)
    norm_num at K;exact K
  have norms {x y : Point} (h : sqDist x y≤4) : length (vsub x y)≤2 :=
    length_le_of_sq_le (by norm_num : (0:ℝ)≤2) (by
      change sqDist x y≤(2:ℝ)^2
      simpa only [show (2:ℝ)^2=4 by norm_num] using h)
  have dom (s : State) (m : s∈[sourceState w j,targetState w j]) : StateDomain z a b s := by
    obtain ⟨own,_,_,links⟩ := membership s m
    have lo : Q-1≤length (z s.2) := atSite s.2 ▸ Fan.B17Unit22.FanProduct.owner_min ring ⟨s.2.val,own⟩
    obtain ⟨hs,ho'⟩ := common s m
    have r₀ := rod hs ho'
    have ds := norms (rod ho' hs)
    have lower : A≤length (z s.1) := by
      have lo' := lo
      norm_num [Q,A] at lo' ⊢
      linarith only [origin_triangle (z s.2) (z s.1),ds,lo']
    refine ⟨⟨lower,high _⟩,⟨lo,high _⟩,phase_bound lo r₀,r₀,?_⟩
    intro marked
    obtain ⟨k,ks,kx⟩ := links a b ne marked
    obtain ⟨witness,real⟩ := support k
    have dt := norms (rod (real _ ks) (real _ kx))
    change length (z (deep a))≤E at near
    exact ⟨dt,by linarith only [dt,origin_triangle (z s.1) (z (deep a)),near]⟩
  have dm := dom (sourceState w j) (by simp)
  have dn := dom (targetState w j) (by simp)
  refine ⟨dm,dn,⟨o,common⟩,?_,sso⟩
  intro isSOO
  obtain ⟨same,src,dst⟩ := soo isSOO
  obtain ⟨os,ov⟩ := common (sourceState w j) (by simp)
  have oy := (common (targetState w j) (by simp)).2
  have pos {v : Point} (far : (1:ℝ)<length v) (close : sqDist v o≤1) : 0<dot o v := by
    apply Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (by norm_num) far
    rw [show sqDist o v=sqDist v o by dsimp [sqDist];ring]
    simpa using close
  have shellFar : (1:ℝ)<A := by norm_num [A]
  have ownerFar : (1:ℝ)<Q-1 := by norm_num [Q]
  have add := Geometry.Basic.SignedAngle.value_add_of_halfPlane (pos (shellFar.trans_le dm.shell.1) os)
    (pos (ownerFar.trans_le dm.owner.1) ov) (pos (ownerFar.trans_le dn.owner.1) oy)
  refine ⟨same,?_⟩
  unfold δ
  rw [←same]
  have turnEq : turn z j=Geometry.Basic.SignedAngle.value (z (sourceState w j).2) (z (targetState w j).2) := by
    simp only [turn,isSOO,ite_true,DiskCovering.N29.Lower.B17.B17Unit22.TipChain.angle,src,dst]
  rw [turnEq]
  linarith only [add]

def physicalDefect {n : Nat} (w : List Int) (d : Fin n→Point) (l : Fin 29 ↪ Fin n) :=
  ∃ a b : Fin 2,a≠b ∧ length (pairAt d l a)≤E ∧ A<length (pairAt d l b) ∧
    ∃ j : Slot,ChartDomain w (scaledSite d l) a b j ∧ unpaid w (scaledSite d l) a b j

theorem original_domain {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (hu : r≤(Root.cap:ℝ))
    {i : Nat} (special : Fan.B17Unit22.FanFine.isRadial T.word i=true) (H : defect T.word d T.label) :
    physicalDefect T.word d T.label := by
  obtain ⟨a,b,ne,near,far,j,debt⟩ := H
  exact ⟨a,b,ne,near,far,j,actual_chart T L coarse hu special ne near j,debt⟩

end
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger
