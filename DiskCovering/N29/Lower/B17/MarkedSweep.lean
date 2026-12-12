module

public import DiskCovering.N29.Lower.B17.MarkedPruning
public import DiskCovering.N29.Lower.B17.Fan.Telescoping
public import DiskCovering.N29.Lower.B17.Fan.CoarseEdge
meta import DiskCovering.N29.Lower.B17.MarkedPruning

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
open Geometry.Basic (cross length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.TenInnerRadial Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter

noncomputable def sweep (role : Fin 3) (p : Coordinates) : Prop := role≠1 →
  0≤p.β-p.α ∧ p.β-p.α≤(if role=2 then 29/50 else 56/125) ∧
  (role=0 → p.β-p.α≤beta Q p.v+beta Q p.y)

theorem foot_eq (s : ℝ) : foot s=beta Q s := by
  unfold foot Classification.TenInnerRadial.beta Geometry.Circle.CircleDiskCapacity.width
  rw [div_mul_cancel₀ _ Real.pi_ne_zero]
  congr 1
  norm_num [q]; ring

theorem real_sweep {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat}
    (special : Fan.B17Unit22.FanFine.isRadial T.word i=true) {a b : Fin 2} {j : Slot} (C : ChartDomain T.word (scaledSite d T.label) a b j) :
    sweep (kind j) (coordinates T.word (scaledSite d T.label) j) := by
  intro soo
  have small : j.val<16 := by
    by_contra h;apply soo;simp [kind,h,show j.val≠0 by omega]
  have input : ∀ v : Fin 16,v.val+1∈1::ordinary := by native_decide
  have stored : ∀ j : Slot,j.val<16 → (sourceState T.word j).2=site (chord (j.val+1)).1 ∧
      (targetState T.word j).2=site (chord (j.val+1)).2 := by
    intro k h;simp [sourceState,targetState,h]
  let p := scaled d T.label
  let z := scaledSite d T.label
  have faces := (records special).1
  have ring := from_original T.word D.incidences.recurs L.covering cap T.arcs faces T.faces_mem
  have jm : j.val+1∈1::ordinary := input ⟨j.val,small⟩
  have cross := Fan.B17Unit22.FanOuter.consecutive_cross ring L T.order T.arcs jm
  have positive : 0≤Geometry.Basic.cross (p (chord (j.val+1)).1) (p (chord (j.val+1)).2) := cross.le
  have zero : 0≤angle p (j.val+1) := by
    rw [angle,Geometry.Basic.SignedAngle.value,ite_eq_left positive]
    exact (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
  have upper := Fan.B17Unit22.FanCoarse.actual_turn ring jm zero
  have eq := (C.ownerStep small).2
  simp only [turn,small,ite_true] at eq
  have point_eq (u : ℕ) : z (DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.site u)=p u := by
    dsimp [z,p,scaledSite,scaled]
    norm_num [Q,q]
  change δ z (targetState T.word j)-δ z (sourceState T.word j)=
    DiskCovering.N29.Lower.B17.B17Unit22.TipChain.angle (fun v=>z (DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.site v)) (j.val+1) at eq
  simp_rw [point_eq] at eq
  simp only [coordinates,small,ite_true]
  change (δ z (targetState T.word j)-δ z (sourceState T.word j)) = _ at eq
  rw [eq]
  refine ⟨zero,?_,?_⟩
  · by_cases h : j.val=0
    · simpa [Fan.B17Unit22.FanCoarse.delta,kind,h] using upper
    · simpa [Fan.B17Unit22.FanCoarse.delta,kind,h,small,show j.val+1≠1 by omega] using upper
  · intro tag
    have non : j.val≠0 := by intro h;simp [kind,h] at tag
    have ch : chord (j.val+1)=(j.val+1,(j.val+2)%17) := ite_eq_right (by omega)
    have hh := Fan.B17Unit22.FanOuter.handover ring ⟨j.val+1,by omega⟩
    have e := stored j small
    simp only [e.1,e.2,ch,foot_eq] at hh ⊢
    change angle p (j.val+1)≤beta Q (length (z (DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.site (j.val+1))))+
      beta Q (length (z (DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.site ((j.val+2)%17))))
    rw [angle,ch,point_eq,point_eq]
    exact (le_abs_self _).trans hh

def phaseImpossible (u : Receipt) : Bool := if u.role=1 then false else
  let a := angleRow u.box.v (3609/800)
  let b := angleRow u.box.y (3609/800)
  decide (u.box.β.hi<u.box.α.lo ∨ (if u.role=2 then (29/50:ℚ) else 56/125)<u.box.β.lo-u.box.α.hi) ||
    (decide (u.role=0) && a.check u.box.v (3609/800) && b.check u.box.y (3609/800) &&
      decide (a.upper+b.upper<u.box.β.lo-u.box.α.hi))

theorem phase_reject {u : Receipt} {p : Coordinates} (good : phaseImpossible u=true)
    (inside : encloses u.box p) (s : sweep u.role p) : False := by
  obtain ⟨_,uv,yv,α,β⟩ := inside
  by_cases k : u.role=1
  · simp [phaseImpossible,k] at good
  obtain ⟨nonneg,maxpay,ordinary⟩ := s k
  unfold phaseImpossible at good
  rw [ite_eq_right k] at good
  rcases Bool.or_eq_true_iff.mp good with zero | fee
  · rcases of_decide_eq_true zero with neg | far
    · have c : (u.box.β.hi:ℝ)<(u.box.α.lo:ℝ) := by exact_mod_cast neg
      linarith only [β.2,α.1,nonneg,c]
    · by_cases j : u.role=2
      · rw [ite_eq_left j] at maxpay far
        have c := (Rat.cast_lt (K:=ℝ)).2 far
        push_cast at c
        linarith only [β.1,α.2,maxpay,c]
      · rw [ite_eq_right j] at maxpay far
        have c := (Rat.cast_lt (K:=ℝ)).2 far
        push_cast at c
        linarith only [β.1,α.2,maxpay,c]
  · obtain ⟨abc,no⟩ := Bool.and_eq_true_iff.mp fee
    obtain ⟨ab,bc⟩ := Bool.and_eq_true_iff.mp abc
    obtain ⟨ac,acost⟩ := Bool.and_eq_true_iff.mp ab
    have upper := add_le_add ((angleRow u.box.v (3609/800)).sound acost uv) ((angleRow u.box.y (3609/800)).sound bc yv)
    have impossible : ((angleRow u.box.v (3609/800)).upper:ℝ)+((angleRow u.box.y (3609/800)).upper:ℝ)<
      (u.box.β.lo:ℝ)-(u.box.α.hi:ℝ) := by exact_mod_cast (of_decide_eq_true no)
    linarith only [ordinary (of_decide_eq_true ac),upper,impossible,β.1,α.2]

end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
