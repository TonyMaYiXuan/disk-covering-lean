module

public import DiskCovering.N18.Lower.Classification.CensusAngles
public import DiskCovering.N18.Lower.Classification.Prepared

@[expose] public section

/-!
The angular matrix uses the very same physical anchor turns as the rods.

The base DBM is derived from adjacent responsibility gaps, including the
seam gap. Model windows are transported from their actual lifted spans by
the exact integer quotient in `windowEdge`. Every constructed realization
has the literal coordinate vector `x i = 100000 * theta i`; no independent
or existential angle assignment is introduced.
-/

namespace DiskCovering.N18.Lower.Classification.Census.PhysicalAngleBase

noncomputable section

def scaledAngles {B : ℕ} (theta : Fin B → ℝ) : Fin B → ℝ :=
  fun i => 100000*theta i

/-- Integer lifts retain both the actual boundary label and the full-turn
quotient. Negative indices, notably the first window's `first-1`, are
handled by Euclidean integer division. -/
def liftTurn {B : ℕ} (hB : 0<B) (theta : Fin B → ℝ) (z : ℤ) : ℝ :=
  theta (cyclicIndex B hB z)+((z/(B : ℤ) : ℤ) : ℝ)

@[simp] theorem cyclicIndex_nat {B : ℕ} (hB : 0<B) (i : Fin B) :
    cyclicIndex B hB (i.val : ℤ)=i := by
  apply Fin.ext
  simp only [cyclicIndex]
  rw [Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le i.val)
    (by exact_mod_cast i.isLt)]
  simp

@[simp] theorem liftTurn_at_fin {B : ℕ} (hB : 0<B) (theta : Fin B → ℝ) (i : Fin B) :
    liftTurn hB theta (i.val : ℤ)=theta i := by
  rw [liftTurn,cyclicIndex_nat,
    Int.ediv_eq_zero_of_lt (by exact_mod_cast Nat.zero_le i.val)
      (by exact_mod_cast i.isLt)]
  simp

theorem cyclicIndex_add_periods {B : ℕ} (hB : 0<B) (z n : ℤ) :
    cyclicIndex B hB (z+n*(B : ℤ))=cyclicIndex B hB z := by
  apply Fin.ext
  simp [cyclicIndex,Int.add_emod]

theorem liftTurn_add_periods {B : ℕ} (hB : 0<B) (theta : Fin B → ℝ) (z n : ℤ) :
    liftTurn hB theta (z+n*(B : ℤ))=liftTurn hB theta z+(n : ℝ) := by
  have hB0 : (B : ℤ)≠0 := by exact_mod_cast Nat.ne_of_gt hB
  rw [liftTurn,cyclicIndex_add_periods,Int.add_mul_ediv_right z n hB0,liftTurn]
  push_cast
  ring

theorem liftTurn_add_one_period {B : ℕ} (hB : 0<B) (theta : Fin B → ℝ) (z : ℤ) :
    liftTurn hB theta (z+(B : ℤ))=liftTurn hB theta z+1 := by
  simpa using liftTurn_add_periods hB theta z 1

theorem liftTurn_add_phase {B : ℕ} (hB : 0<B) (theta : Fin B → ℝ) (phase : ℝ) (z : ℤ) :
    liftTurn hB (fun i => theta i+phase) z=liftTurn hB theta z+phase := by
  dsimp [liftTurn]
  ring

/-- Adding a common phase leaves every lifted window length unchanged. -/
theorem lifted_span_add_phase {B : ℕ} (hB : 0<B) (theta : Fin B → ℝ)
    (phase : ℝ) (a b : ℤ) :
    liftTurn hB (fun i => theta i+phase) b-liftTurn hB (fun i => theta i+phase) a=
      liftTurn hB theta b-liftTurn hB theta a := by
  rw [liftTurn_add_phase,liftTurn_add_phase]
  ring

private theorem advance_bounds {B : ℕ} (T : ℕ → ℝ)
    (hgap : ∀ n<B, 0≤T (n+1)-T n ∧ T (n+1)-T n≤9372/100000)
    (start span : ℕ) : start+span≤B →
    0≤T (start+span)-T start ∧
      T (start+span)-T start≤(span : ℝ)*(9372/100000) := by
  induction span with
  | zero => intro _; simp
  | succ d ih =>
      intro hspan
      have hp := ih (by omega)
      have hs := hgap (start+d) (by omega)
      have hindex : start+(d+1)=start+d+1 := by omega
      rw [hindex]
      norm_num only [Nat.cast_add,Nat.cast_one]
      constructor <;> nlinarith [hp.1,hp.2,hs.1,hs.2]

private theorem span_bounds {B : ℕ} (T : ℕ → ℝ)
    (hgap : ∀ n<B, 0≤T (n+1)-T n ∧ T (n+1)-T n≤9372/100000)
    (i j : ℕ) (hij : i≤j) (hj : j≤B) :
    0≤T j-T i ∧ T j-T i≤((j-i : ℕ) : ℝ)*(9372/100000) := by
  have h := advance_bounds T hgap i (j-i) (by omega)
  simpa only [Nat.add_sub_of_le hij] using h

/-- All ordered-pair constraints of the base matrix follow by telescoping
the actual adjacent gaps. The bound by one whole turn and the sharper
bound by the number of crossed responsibility arcs are both retained. -/
theorem baseMatrix_of_nat_turns {B : ℕ} (_hB : 0<B) (T : ℕ → ℝ)
    (hperiod : T B=T 0+1)
    (hgap : ∀ n<B, 0≤T (n+1)-T n ∧ T (n+1)-T n≤9372/100000) :
    (baseMatrix B).Contains (fun i => 100000*T i.val) := by
  intro i j
  by_cases hij : i=j
  · subst j
    simp [baseMatrix]
  by_cases hji : j.val < i.val
  · let d := j.val+B-i.val
    have hdB : d<B := by dsimp [d]; omega
    have hmod : (j.val+B-i.val)%B=d := Nat.mod_eq_of_lt hdB
    have hiB := span_bounds T hgap i.val B i.isLt.le le_rfl
    have h0j := span_bounds T hgap 0 j.val (Nat.zero_le _) j.isLt.le
    have hjiSpan := span_bounds T hgap j.val i.val hji.le i.isLt.le
    have hd : d=(B-i.val)+j.val := by dsimp [d]; omega
    have hdR : (d : ℝ)=((B-i.val : ℕ) : ℝ)+(j.val : ℝ) := by exact_mod_cast hd
    have harc : T j.val+1-T i.val≤(d : ℝ)*(9372/100000) := by
      simp only [Nat.sub_zero] at h0j
      nlinarith [hiB.2,h0j.2]
    have hone : T j.val+1-T i.val≤1 := by linarith [hjiSpan.1]
    have hnum : 100000*(T j.val+1-T i.val)≤((d*9372 : ℕ) : ℝ) := by
      norm_num only [Nat.cast_mul,Nat.cast_ofNat]
      nlinarith
    have hwhole : 100000*(T j.val+1-T i.val)≤(100000 : ℝ) := by nlinarith
    have hmin : 100000*(T j.val+1-T i.val)≤
        ((min (d*9372) 100000 : ℕ) : ℝ) := by
      by_cases hm : d*9372≤100000
      · simpa only [min_eq_left hm] using hnum
      · simpa only [min_eq_right (le_of_lt (lt_of_not_ge hm)),Nat.cast_ofNat] using hwhole
    have hM : (baseMatrix B i j : ℝ)=
        ((min (d*9372) 100000 : ℕ) : ℝ)-100000 := by
      simp [baseMatrix,hij,hji,hmod]
    rw [hM]
    nlinarith
  · have hijVal : i.val≤j.val := Nat.le_of_not_gt hji
    let d := j.val-i.val
    have hdB : d<B := by dsimp [d]; omega
    have hsum : j.val+B-i.val=d+B := by dsimp [d]; omega
    have hmod : (j.val+B-i.val)%B=d := by
      rw [hsum,Nat.add_mod_right,Nat.mod_eq_of_lt hdB]
    have hijSpan := span_bounds T hgap i.val j.val hijVal j.isLt.le
    have h0i := span_bounds T hgap 0 i.val (Nat.zero_le _) i.isLt.le
    have hjB := span_bounds T hgap j.val B j.isLt.le le_rfl
    have hnum : 100000*(T j.val-T i.val)≤((d*9372 : ℕ) : ℝ) := by
      norm_num only [Nat.cast_mul,Nat.cast_ofNat]
      have hspan : T j.val-T i.val≤(d : ℝ)*(9372/100000) := hijSpan.2
      nlinarith [hspan]
    have hwhole : 100000*(T j.val-T i.val)≤(100000 : ℝ) := by
      nlinarith [h0i.1,hjB.1]
    have hmin : 100000*(T j.val-T i.val)≤
        ((min (d*9372) 100000 : ℕ) : ℝ) := by
      by_cases hm : d*9372≤100000
      · simpa only [min_eq_left hm] using hnum
      · simpa only [min_eq_right (le_of_lt (lt_of_not_ge hm)),Nat.cast_ofNat] using hwhole
    have hM : (baseMatrix B i j : ℝ)=
        ((min (d*9372) 100000 : ℕ) : ℝ) := by
      simp [baseMatrix,hij,hji,hmod]
    rw [hM]
    nlinarith

def turnsNat {B : ℕ} (turns : Fin (B+1) → ℝ) (n : ℕ) : ℝ :=
  if hn : n<B+1 then turns ⟨n,hn⟩ else 0

theorem baseMatrix_of_turns {B : ℕ} (hB : 0<B) (turns : Fin (B+1) → ℝ)
    (hperiod : turns (Fin.last B)=turns ⟨0,by omega⟩+1)
    (hgap : ∀ i : Fin B,
      0≤turns i.succ-turns i.castSucc ∧ turns i.succ-turns i.castSucc≤9372/100000) :
    (baseMatrix B).Contains (scaledAngles (fun i => turns i.castSucc)) := by
  have hcast (i : Fin B) : turnsNat turns i.val = turns i.castSucc := by
    simp only [turnsNat,dite_eq_left (show i.val<B+1 by omega)]
    exact congrArg turns (Fin.ext rfl)
  have hsucc (i : Fin B) : turnsNat turns (i.val+1) = turns i.succ := by
    simp only [turnsNat,dite_eq_left (show i.val+1<B+1 by omega)]
    exact congrArg turns (Fin.ext rfl)
  have hstep (n : ℕ) (hn : n<B) :
      0≤turnsNat turns (n+1)-turnsNat turns n ∧
      turnsNat turns (n+1)-turnsNat turns n≤9372/100000 := by
    simpa only [← hsucc ⟨n,hn⟩,← hcast ⟨n,hn⟩] using hgap ⟨n,hn⟩
  have hper : turnsNat turns B=turnsNat turns 0+1 := by
    have hlast : turnsNat turns B = turns (Fin.last B) := by
      simp only [turnsNat,dite_eq_left (show B<B+1 by omega)]
      exact congrArg turns (Fin.ext rfl)
    rw [hlast,hcast ⟨0,hB⟩]
    exact hperiod
  have hh := baseMatrix_of_nat_turns hB (turnsNat turns) hper hstep
  intro i j
  have h := hh i j
  simpa only [scaledAngles,hcast] using h

/-- Complete one actual anchor row by its same first anchor one turn later. -/
def turnsOfAnchors {B : ℕ} (hB : 0<B) (theta : Fin B → ℝ) (i : Fin (B+1)) : ℝ :=
  if hi : i.val<B then theta ⟨i.val,hi⟩ else theta ⟨0,hB⟩+1

@[simp] theorem turnsOfAnchors_castSucc {B : ℕ} (hB : 0<B)
    (theta : Fin B → ℝ) (i : Fin B) : turnsOfAnchors hB theta i.castSucc=theta i := by
  simp [turnsOfAnchors,i.isLt]

@[simp] theorem turnsOfAnchors_last {B : ℕ} (hB : 0<B) (theta : Fin B → ℝ) :
    turnsOfAnchors hB theta (Fin.last B)=theta ⟨0,hB⟩+1 := by
  simp [turnsOfAnchors]

def successorGap {B : ℕ} (hB : 0<B) (theta : Fin B → ℝ) (i : Fin B) : ℝ :=
  turnsOfAnchors hB theta i.succ-theta i

theorem baseMatrix_of_cyclic_gaps {B : ℕ} (hB : 0<B) (theta : Fin B → ℝ)
    (hgap : ∀ i, 0≤successorGap hB theta i ∧ successorGap hB theta i≤9372/100000) :
    (baseMatrix B).Contains (scaledAngles theta) := by
  have hperiod : turnsOfAnchors hB theta (Fin.last B)=
      turnsOfAnchors hB theta ⟨0,by omega⟩+1 := by
    simp [turnsOfAnchors,hB]
  have hh := baseMatrix_of_turns hB (turnsOfAnchors hB theta) hperiod (by
    intro i
    simpa only [turnsOfAnchors_castSucc,successorGap] using hgap i)
  simpa only [turnsOfAnchors_castSucc] using hh

/-- An actual lifted window span becomes exactly the stored DBM edge,
including its signed integer seam correction. -/
theorem windowEdge_of_lifted_span {B : ℕ} (hB : 0<B) (theta : Fin B → ℝ)
    (w : CyclicWindow)
    (hspan : liftTurn hB theta (w.first+(w.span : ℤ))-
      liftTurn hB theta (w.first-1)≤(w.cap : ℝ)/100000) :
    scaledAngles theta (windowEdge B hB w).target-
      scaledAngles theta (windowEdge B hB w).source≤((windowEdge B hB w).weight : ℝ) := by
  dsimp [liftTurn] at hspan
  dsimp [scaledAngles,windowEdge]
  push_cast
  nlinarith

/-- The supplied physical theta is retained literally in the resulting
realization. Geometric window producers only need their lifted span bound. -/
def angleRealizationOfAnchors (m : NormalForm) (hB : 0<m.kernel.branch.B)
    (theta : Fin m.kernel.branch.B → ℝ)
    (hgap : ∀ i, 0≤successorGap hB theta i ∧ successorGap hB theta i≤9372/100000)
    (hwindow : ∀ w∈modelWindows m,
      liftTurn hB theta (w.first+(w.span : ℤ))-liftTurn hB theta (w.first-1)≤
        (w.cap : ℝ)/100000) : AngleRealization m where
  boundary_pos := hB
  x := scaledAngles theta
  base := baseMatrix_of_cyclic_gaps hB theta hgap
  windows := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    exact windowEdge_of_lifted_span hB theta w (hwindow w hw)

@[simp] theorem angleRealizationOfAnchors_x (m : NormalForm) (hB)
    (theta : Fin m.kernel.branch.B → ℝ) (hgap) (hwindow) (i) :
    (angleRealizationOfAnchors m hB theta hgap hwindow).x i=100000*theta i := rfl

def angleRealizationOfTurns (m : NormalForm) (hB : 0<m.kernel.branch.B)
    (turns : Fin (m.kernel.branch.B+1) → ℝ)
    (hperiod : turns (Fin.last m.kernel.branch.B)=turns ⟨0,by omega⟩+1)
    (hgap : ∀ i : Fin m.kernel.branch.B,
      0≤turns i.succ-turns i.castSucc ∧ turns i.succ-turns i.castSucc≤9372/100000)
    (hwindow : ∀ w∈modelWindows m,
      liftTurn hB (fun i => turns i.castSucc) (w.first+(w.span : ℤ))-
        liftTurn hB (fun i => turns i.castSucc) (w.first-1)≤(w.cap : ℝ)/100000) :
    AngleRealization m where
  boundary_pos := hB
  x := scaledAngles (fun i => turns i.castSucc)
  base := baseMatrix_of_turns hB turns hperiod hgap
  windows := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    exact windowEdge_of_lifted_span hB (fun i => turns i.castSucc) w (hwindow w hw)

end
end DiskCovering.N18.Lower.Classification.Census.PhysicalAngleBase

namespace DiskCovering.N18.Lower.Classification.StrictInput
open Root (arcCapA)

open DiskCovering.N18.Lower.Classification.Census Census.PhysicalAngleBase

variable {R : ℝ} (P : StrictInput R)

/-- The matrix's entire base part is already true for the original actual
boundary cycle. Only model-specific short rod windows remain to be supplied. -/
theorem actual_boundary_baseMatrix :
    (baseMatrix P.boundary.count).Contains
      (scaledAngles (fun i => P.boundary.turns i.castSucc)) := by
  apply baseMatrix_of_turns P.boundary.count_pos P.boundary.turns P.boundary.period
  intro i
  have hp := (P.arc_pos i).le
  have hu := (P.arc_lt_cap i).le
  change 0≤P.arc i ∧ P.arc i≤9372/100000
  constructor
  · exact hp
  · norm_num [arcCapA] at hu ⊢
    exact hu

end DiskCovering.N18.Lower.Classification.StrictInput
