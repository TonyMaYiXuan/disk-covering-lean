module

public import DiskCovering.N29.Lower.B18.MixedGroups
public import DiskCovering.N29.Lower.B18.BlendPhase
meta import DiskCovering.N29.Lower.B18.MixedGroups
meta import DiskCovering.N29.Lower.B18.BlendPhase

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
open Geometry.Basic (dot dot_self length length_sq sqDist_eq)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section

def pad {m : ℕ} (f : Fin m→ℝ) (i : Fin 9) : ℝ := if h : i.val<m then f ⟨i.val,h⟩ else 0
def embed {m : ℕ} (h : m≤9) (i : Fin m) : Fin 9 := ⟨i.val,by omega⟩
theorem pad_sum {m : ℕ} (hm : m≤9) (f : Fin m→ℝ) : (∑ i : Fin 9,pad f i)=∑ i,f i := by
  let e := embed hm
  have inj : Function.Injective e := fun i j eq => Fin.ext (congrArg (fun k : Fin 9 => k.val) eq)
  have sub := Finset.subset_univ (Finset.univ.image e)
  have outside (i : Fin 9) (_ : i∈Finset.univ) (hi : i∉Finset.univ.image e) : pad f i=0 := by
    by_cases v : i.val<m
    · exact (hi (Finset.mem_image.mpr ⟨⟨i.val,v⟩,Finset.mem_univ _,rfl⟩)).elim
    · simp [pad,v]
  rw [←Finset.sum_subset sub outside,Finset.sum_image inj.injOn]
  apply Finset.sum_congr rfl
  intro i _
  simp [pad,e,embed,i.isLt]

def sourceIndex {m : ℕ} [NeZero m] (i : Fin 9) : Fin m :=
  if h : i.val<m then ⟨i.val,h⟩ else 0

def extPoint {m : ℕ} [NeZero m] (c : Fin m→Point) (i : Fin 9) := c (sourceIndex i)

private theorem next_index_seven : ∀ i : Fin 9,
    if h : i.val < 7 then sourceIndex (finRotate 9 i) = finRotate 7 ⟨i.val, h⟩
    else (sourceIndex i : Fin 7) = 0 ∧ (sourceIndex (finRotate 9 i) : Fin 7) = 0 := by
  decide +kernel

private theorem next_index_eight : ∀ i : Fin 9,
    if h : i.val < 8 then sourceIndex (finRotate 9 i) = finRotate 8 ⟨i.val, h⟩
    else (sourceIndex i : Fin 8) = 0 ∧ (sourceIndex (finRotate 9 i) : Fin 8) = 0 := by
  decide +kernel

theorem next_index {m : ℕ} [NeZero m] (sizes : m=7 ∨ m=8)
    (i : Fin 9) : if h : i.val<m then sourceIndex (finRotate 9 i)=finRotate m ⟨i.val,h⟩
      else (sourceIndex i : Fin m)=0 ∧ (sourceIndex (finRotate 9 i) : Fin m)=0 := by
  rcases sizes with rfl|rfl
  · exact next_index_seven i
  · exact next_index_eight i

theorem next_pad {m : ℕ} [NeZero m] (sizes : m=7 ∨ m=8) (c : Fin m→Point) (pos : ∀ i,0<length (c i)) (i : Fin 9) :
    turn (extPoint c) i=pad (gap c) i := by
  have rule := next_index sizes i
  by_cases hi : i.val<m
  · rw [dite_eq_left hi] at rule
    unfold turn extPoint pad gap
    rw [dite_eq_left hi,rule]
    have h : sourceIndex i = (⟨i.val,hi⟩ : Fin m) := by unfold sourceIndex; rw [dite_eq_left hi]
    rw [h]
  · rw [dite_eq_right hi] at rule
    unfold turn extPoint pad
    rw [dite_eq_right hi,rule.1,rule.2]
    have h : 0<dot (c 0) (c 0) := by rw [dot_self,←length_sq]; exact sq_pos_of_pos (pos 0)
    linarith only [Geometry.Basic.SignedAngle.value_antisymm_of_halfPlane h h]

def capSum' (C : Fin 9→ℚ) := ∑ i,C i
def surplusOf (C : Fin 9→ℚ) : ℝ := (capSum' C:ℝ)-2*Real.pi
def coordinates (C : Fin 9→ℚ) (t : Fin 9→ℝ) (i : Fin 9) := ((C i:ℝ)-t i)/surplusOf C

theorem simplex' (C : Fin 9→ℚ) (t : Fin 9→ℝ) (sum : (∑ i,t i)=2*Real.pi)
    (cap : ∀ i,t i≤(C i:ℝ)) (margin : 0<surplusOf C) :
    (∀ i,0≤coordinates C t i) ∧ (∑ i,coordinates C t i)=1 ∧
      ∀ i,t i=(C i:ℝ)-surplusOf C*coordinates C t i := by
  refine ⟨fun i => div_nonneg (sub_nonneg.mpr (cap i)) margin.le,?_,fun i => ?_⟩
  · unfold coordinates; rw [←Finset.sum_div,Finset.sum_sub_distrib,sum,←Rat.cast_sum]; exact div_self margin.ne'
  · dsimp [coordinates]; field_simp [margin.ne']; ring

theorem chords {m : ℕ} [NeZero m] (sizes : m=7 ∨ m=8) (c : Fin m→Point) (C : Fin 9→ℚ)
    (wind : (∑ i,gap c i)=2*Real.pi) (hp : ∀ i,0<length (c i)) (margin : 0<surplusOf C)
    (cap : ∀ i,pad (gap c) i≤(C i:ℝ)) (p : Fin 36) :
    let w := extPoint c
    let x := coordinates C (pad (gap c))
    sqDist (anchor (w (portData.get p).1)) (anchor (w (portData.get p).2))=
      2*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)^2*(1-Real.cos ((∑ i∈mask p,(C i:ℝ))-surplusOf C*share p x)) := by
  intro w x
  let i := (portData.get p).1
  let j := (portData.get p).2
  have hw (i : Fin 9) : 0<length (w i) := hp _
  have hm : m≤9 := by omega
  have tp := (simplex' C _ ((pad_sum hm _).trans wind) cap margin).2.2
  have turnEq (i) : turn w i=(C i:ℝ)-surplusOf C*x i := (next_pad sizes c hp i).trans (tp i)
  have phase : turnSum w i (steps p)=(∑ i∈mask p,(C i:ℝ))-surplusOf C*share p x := by
    unfold turnSum
    simp_rw [turnEq]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.segment p x]
    have e := DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.segment p (fun j => (C j:ℝ))
    exact congrArg (fun v : ℝ => v-surplusOf C*share p x) e
  have endrep := DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.lifted w hw i (steps p)
  change w (slot (portData.get p).1 (steps p))=_ at endrep
  rw [DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.arrival] at endrep
  have start := DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor_of_phase (hw i) (Geometry.CentralPatch.DiskRayCone.phase_rep _ (hw i))
  have stop := DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor_of_phase (hw j) endrep
  change sqDist (anchor (w i)) (anchor (w j))=_
  rw [start,stop,←phase,sqDist_eq,sqNorm_polarPoint,
    sqNorm_polarPoint,dot_polarPoint,add_sub_cancel_left]
  ring

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
