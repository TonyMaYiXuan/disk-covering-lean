module

public import DiskCovering.N29.Lower.B17.MarkedCoordinates
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N29.Lower.B17.MarkedCoordinates

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle Classification.TenInnerRadial Exact.Interval

def powBounds (t : Bounds) : Nat→Bounds
  | 0 => pointBounds 1
  | n+1 => mulBounds (powBounds t n) t
private theorem power {t : Bounds} {x : ℝ} (ok : Contains t x) (n : Nat) : Contains (powBounds t n) (x^n) := by
  induction n with
  | zero => simpa [powBounds] using pointBounds_contains 1
  | succ n ih => simpa only [powBounds,pow_succ] using mulBounds_contains ih ok

abbrev Monomial := Nat × Nat × Nat × ℚ
def polyBounds (x y s : Bounds) : List Monomial→Bounds
  | [] => pointBounds 0
  | v::vs => addBounds (mulBounds (mulBounds (mulBounds (pointBounds v.2.2.2) (powBounds x v.1))
      (powBounds y v.2.1)) (powBounds s v.2.2.1)) (polyBounds x y s vs)
theorem poly_sound {X Y S : Bounds} {x y s : ℝ} (hx : Contains X x) (hy : Contains Y y) (hs : Contains S s)
    (vs : List Monomial) : Contains (polyBounds X Y S vs) (polynomial vs x y s) := by
  induction vs with
  | nil => simpa [polyBounds,polynomial] using pointBounds_contains 0
  | cons v vs ih =>
    simpa only [polyBounds,polynomial,List.map_cons,List.sum_cons] using
      addBounds_contains (mulBounds_contains (mulBounds_contains (mulBounds_contains
        (pointBounds_contains v.2.2.2) (power hx v.1)) (power hy v.2.1)) (power hs v.2.2.1)) ih

structure Window where
  h : Bounds
  v : Bounds
  y : Bounds
  α : Bounds
  β : Bounds
structure Receipt where
  role : Fin 3
  oldMark : Bool
  newMark : Bool
  box : Window

def shellBox : Bounds := ⟨1209/800,441631/100000⟩
def shellCap := RadialExtra.Box.fixedPay shellBox
theorem shell_check : RadialExtra.Box.fixedOK shellBox=true := by native_decide

def fee (s v a : Bounds) (marked : Bool) :=
  let x := scaleBounds (subBounds s (pointBounds (1209/800))) (1/3)
  let y := subBounds v (pointBounds (3609/800-1))
  let d := scaleBounds a (100/61)
  addBounds (polyBounds x y d potential) (if marked then polyBounds x y d correction else pointBounds 0)
def startShell (u : Receipt) := if u.role=1 then u.box.v else u.box.h
def startOwner (u : Receipt) := if u.role=1 then u.box.h else u.box.v
def endShell (u : Receipt) := if u.role=1 then u.box.y else u.box.h
def endOwner (u : Receipt) := if u.role=1 then u.box.h else u.box.y
def massCap (u : Receipt) := if u.role=1 then (if u.oldMark then DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra.cap else shellCap) else earCap
def advanceCap (u : Receipt) := if u.role=1 then 0 else u.box.β.hi-u.box.α.lo
def check (u : Receipt) := decide (massCap u+advanceRate*advanceCap u ≤ constants u.role+
      (fee (endShell u) (endOwner u) u.box.β u.newMark).lo-
      (fee (startShell u) (startOwner u) u.box.α u.oldMark).hi)

noncomputable section
def inState (s v α : Bounds) (z : Fin 29→Point) (st : State) : Prop :=
  Contains s (length (z st.1)) ∧ Contains v (length (z st.2)) ∧ Contains α (δ z st)
def fits (w : List Int) (z : Fin 29→Point) (a b : Fin 2) (j : Slot) (u : Receipt) : Prop :=
  u.role=kind j ∧ u.oldMark=decide ((sourceState w j).1∈markedSites a b) ∧
    u.newMark=decide ((targetState w j).1∈markedSites a b) ∧
    inState (startShell u) (startOwner u) u.box.α z (sourceState w j) ∧
    inState (endShell u) (endOwner u) u.box.β z (targetState w j)

theorem fee_sound {s v α : Bounds} {z : Fin 29→Point} {a b : Fin 2} {st : State} {M : Bool}
    (hm : M=decide (st.1∈markedSites a b)) (h : inState s v α z st) :
    Contains (fee s v α M) (price z a b st) := by
  obtain ⟨hs,hv,hd⟩ := h
  let X := scaleBounds (subBounds s (pointBounds (1209/800))) (1/3)
  let Y := subBounds v (pointBounds (3609/800-1))
  let D := scaleBounds α (100/61)
  have hx : Contains X ((length (z st.1)-A)/3) := by
    have found := scaleBounds_contains (subBounds_contains hs (pointBounds_contains (1209/800))) (1/3)
    have a_cast : ((1209/800:ℚ):ℝ)=A := by norm_num [A]
    have q_cast : ((1/3:ℚ):ℝ)=(3:ℝ)⁻¹ := by norm_num
    rw [a_cast,q_cast] at found
    simpa only [X,div_eq_mul_inv] using found
  have hy : Contains Y (length (z st.2)-(Q-1)) := by
    simpa only [Y,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      subBounds_contains hv (pointBounds_contains (3609/800-1))
  have dd : Contains D (δ z st/(61/100)) := by
    have rr : ((100/61:ℚ):ℝ)=((61/100:ℝ))⁻¹ := by norm_num
    have found := scaleBounds_contains hd (100/61)
    rw [rr] at found
    simpa only [D,div_eq_mul_inv] using found
  by_cases m : st.1∈markedSites a b
  · simpa [fee,price,hm,m,X,Y,D,δ] using
      addBounds_contains (poly_sound hx hy dd potential) (poly_sound hx hy dd correction)
  · simpa [fee,price,hm,m,X,Y,D,δ] using addBounds_contains (poly_sound hx hy dd potential) (pointBounds_contains 0)

def roles (w : List Int) := decide (∀ j : Slot,17≤(sourceState w j).1.val ∧ (sourceState w j).2.val<17 ∧
  ∀ a b : Fin 2,a≠b → (sourceState w j).2∉markedSites a b)
theorem original_roles : Fan.B17Unit22.FanFine.radialWords.all (fun row => roles row.word)=true := by native_decide

private theorem earBound {t : ℝ} (h : t∈Set.Icc (Q-1) (441631/100000)) : fixedMass t+rimMass t≤(earCap:ℝ) := by
  have ht : Contains earBox t := ⟨by simpa [earBox] using h.1, le_trans h.2 (by norm_num [earBox])⟩
  have fixed := fixed_sound ear_checked.1 ht
  have angle := (angleRow earBox (3609/800)).sound ear_checked.2.1 ht
  have rim := mul_le_mul_of_nonneg_left angle (show (0:ℝ)≤rimWeight by norm_num [rimWeight])
  have upper := (Rat.cast_le (K:=ℝ)).mpr ear_checked.2.2
  push_cast at upper
  have q_cast : ((3609/800:ℚ):ℝ)=Q := by norm_num [Q]
  rw [q_cast] at rim
  exact (add_le_add fixed rim).trans upper

private theorem not_shell_role {j : Slot} (hh : j.val<16) : kind j≠1 := by
  unfold kind
  by_cases first : j.val=0
  · rw [ite_eq_left first]
    decide
  · rw [ite_eq_right first,ite_eq_left hh]
    decide

private theorem earned_le {w : List Int} {z : Fin 29→Point} {a b : Fin 2} {j : Slot} {u : Receipt}
    (ne : a≠b) (near : length (z (deep a))≤E) (r : roles w=true)
    (C : ChartDomain w z a b j) (box : fits w z a b j u) : earned z a b (oldSite w j)≤(massCap u:ℝ) := by
  obtain ⟨tag,mark,_,_,_⟩ := box
  unfold roles at r
  obtain ⟨shell,owner,absent⟩ := (of_decide_eq_true r) j
  by_cases hh : j.val<16
  · have k : u.role≠1 := tag.symm ▸ not_shell_role hh
    simpa only [oldSite,hh,ite_eq_left,earned,owner,absent a b ne,ite_false,massCap,k,add_zero] using
      earBound C.start.owner
  · have k : u.role=1 := by rw [tag];simp [kind,hh,show j.val≠0 by omega]
    have haveShell : ¬(sourceState w j).1.val<17 := by omega
    by_cases m : (sourceState w j).1∈markedSites a b
    · have bd := on_near_edge near C.start.shell.1 (C.start.marked m).1
      simpa [oldSite,hh,earned,haveShell,m,massCap,k,mark,harmonic,supply] using bd
    · have ht : Contains shellBox (length (z (sourceState w j).1)) := by
        have rad := C.start.shell
        norm_num [shellBox,Contains,A] at rad ⊢
        exact rad
      simpa [oldSite,hh,earned,haveShell,m,massCap,k,mark,shellCap] using fixed_sound shell_check ht

theorem fund {w : List Int} {z : Fin 29→Point} {a b : Fin 2} {j : Slot} {u : Receipt}
    (ne : a≠b) (near : length (z (deep a))≤E) (r : roles w=true)
    (C : ChartDomain w z a b j) (box : fits w z a b j u) (ok : check u=true) : ¬unpaid w z a b j := by
  have mass := earned_le ne near r C box
  obtain ⟨tag,ma,mb,hA,hB⟩ := box
  have fst := (fee_sound ma hA).2
  have snd := (fee_sound mb hB).1
  have cap : turn z j≤(advanceCap u:ℝ) := by
    by_cases hh : j.val<16
    · have k : u.role≠1 := tag.symm ▸ not_shell_role hh
      rw [←(C.ownerStep hh).2,advanceCap,ite_eq_right k,Rat.cast_sub]
      exact sub_le_sub hB.2.2.2 hA.2.2.1
    · have k : u.role=1 := by rw [tag];simp [kind,hh,show j.val≠0 by omega]
      simp only [advanceCap,k,ite_true,Rat.cast_zero,turn,ite_eq_right hh,le_rfl]
  have passed : (massCap u:ℝ)+(advanceRate:ℝ)*(advanceCap u:ℝ)≤(constants u.role:ℝ)+
      ((fee (endShell u) (endOwner u) u.box.β u.newMark).lo:ℝ)-
      ((fee (startShell u) (startOwner u) u.box.α u.oldMark).hi:ℝ) := by
    unfold check at ok
    have bound := (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true ok)
    push_cast at bound
    exact bound
  rw [tag] at passed
  have cost := mul_le_mul_of_nonneg_left cap (by norm_num [advanceRate] : (0:ℝ)≤advanceRate)
  unfold unpaid
  linarith only [mass,cost,passed,fst,snd]

end
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
