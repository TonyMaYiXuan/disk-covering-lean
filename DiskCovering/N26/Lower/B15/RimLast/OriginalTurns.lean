module

public import DiskCovering.N26.Lower.B15.RimLast.ArcBudget

@[expose] public section

namespace DiskCovering.N26.Lower.B15.RimLast.Residual.B15RimLast.ArcBudget

theorem share_le_cap {a : ℝ} (ha : 0≤a) (small : a≤1/2)
    (physical : Real.sin (Real.pi*a) ≤ 234700091/10^9) : a ≤ (arcCap:ℝ) := by
  have hcap : (0:ℝ)≤arcCap ∧ (arcCap:ℝ)≤1/2 := by
    norm_num [arcCap]
  by_contra! large
  have xa : Real.pi*a ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · nlinarith only [Real.pi_pos,mul_nonneg Real.pi_pos.le ha]
    · nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr small)]
  have xc : Real.pi*(arcCap:ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    constructor
    · nlinarith only [Real.pi_pos,mul_nonneg Real.pi_pos.le hcap.1]
    · nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hcap.2)]
  have h := Real.strictMonoOn_sin xc xa (mul_lt_mul_of_pos_left large Real.pi_pos)
  linarith only [h,physical,radius_lt_sin_cap]

def turns (angle : ℤ → ℝ) (j : ℤ) : Nat → List ℝ
  | 0 => []
  | n+1 => (angle (j+1)-angle j)::turns angle (j+1) n

@[simp] theorem count_turns (angle : ℤ → ℝ) (j : ℤ) (n : Nat) :
    (turns angle j n).length=n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [turns,ih]

@[simp] theorem sum_turns (angle : ℤ → ℝ) (j : ℤ) (n : Nat) :
    (turns angle j n).sum=angle (j+(n:ℤ))-angle j := by
  induction n generalizing j with
  | zero => simp [turns]
  | succ n ih =>
    rw [turns,List.sum_cons,ih]
    have key : j+1+(n:ℤ)=j+(n+1:Nat) := by omega
    rw [key]; ring

private theorem turns_between (angle : ℤ → ℝ) (j : ℤ) (n : Nat)
    (single : ∀ x, 0≤angle (x+1)-angle x ∧ angle (x+1)-angle x≤(arcCap:ℝ)) :
    ∀ a∈turns angle j n, 0≤a ∧ a≤(arcCap:ℝ) := by
  induction n generalizing j with
  | zero => simp [turns]
  | succ n ih =>
    intro a ha
    rcases List.mem_cons.mp ha with top|more
    · rw [top]; exact single j
    · exact ih (j+1) a more

/-- Each turn is measured in whole-circle units. The cut can be any integral
    lift of the true owner index, including cuts crossing the original seam. -/
theorem lifted_rod (angle : ℤ → ℝ) (period : ∀ j, angle (j+15)=angle j+1)
    (single : ∀ j, 0≤angle (j+1)-angle j ∧ angle (j+1)-angle j≤(arcCap:ℝ))
    (j : ℤ) (i : Fin 7) :
    (Real.cos (2*Real.pi*angle (j+(i.val+1:Nat)))-
       ((C i:ℝ)*Real.cos (2*Real.pi*angle j)-(S i:ℝ)*Real.sin (2*Real.pi*angle j)))^2+
    (Real.sin (2*Real.pi*angle (j+(i.val+1:Nat)))-
       ((C i:ℝ)*Real.sin (2*Real.pi*angle j)+(S i:ℝ)*Real.cos (2*Real.pi*angle j)))^2≤(F i:ℝ) := by
  let k := i.val+1
  let r := 14-i.val
  let front := turns angle j k
  let back := turns angle (j+(k:ℤ)) r
  have sizes : j+(k:ℤ)+(r:ℤ)=j+15 := by dsimp [k,r]; have := i.isLt; omega
  have total : front.sum+back.sum=1 := by
    dsimp [front,back]
    rw [sum_turns,sum_turns,sizes,period]
    ring
  have each : ∀ a∈front++back, 0≤a ∧ a≤(arcCap:ℝ) := by
    intro a h
    rcases List.mem_append.mp h with u|v
    · exact turns_between angle j k single a u
    · exact turns_between angle (j+(k:ℤ)) r single a v
  have step := fifteen_original_turns i front back (count_turns _ _ _) (count_turns _ _ _) each total
  have unit := Real.sin_sq_add_cos_sq (2*Real.pi*angle j)
  have cost := unit_rod
    (Real.cos (2*Real.pi*angle j)) (Real.sin (2*Real.pi*angle j))
    (Real.cos (2*Real.pi*front.sum)) (Real.sin (2*Real.pi*front.sum))
    (C i) (S i) (F i) (by linarith only [unit]) step
  have rotation : 2*Real.pi*angle (j+(k:ℤ))=2*Real.pi*front.sum+2*Real.pi*angle j := by
    simp only [front,sum_turns]
    ring
  change (Real.cos (2*Real.pi*angle (j+(k:ℤ)))-_)^2+
    (Real.sin (2*Real.pi*angle (j+(k:ℤ)))-_)^2≤_
  rw [rotation,Real.cos_add,Real.sin_add]
  convert cost using 1 ; ring

/-- Reflecting the cyclic order and conjugating every original complex
    coordinate preserves positive oriented differences. -/
def reflected (angle : ℤ → ℝ) (cut j : ℤ) := -angle (cut-j)

theorem reflected_inputs (angle : ℤ → ℝ) (cut : ℤ)
    (period : ∀ j, angle (j+15)=angle j+1)
    (single : ∀ j, 0≤angle (j+1)-angle j ∧ angle (j+1)-angle j≤(arcCap:ℝ)) :
    (∀ j, reflected angle cut (j+15)=reflected angle cut j+1) ∧
    (∀ j, 0≤reflected angle cut (j+1)-reflected angle cut j ∧
      reflected angle cut (j+1)-reflected angle cut j≤(arcCap:ℝ)) := by
  constructor
  · intro j
    have h := period (cut-(j+15))
    rw [show cut-(j+15)+15=cut-j by omega] at h
    dsimp [reflected]; linarith
  · intro j
    have h := single (cut-(j+1))
    rw [show cut-(j+1)+1=cut-j by omega] at h
    dsimp [reflected]; constructor <;> linarith [h.1,h.2]

end DiskCovering.N26.Lower.B15.RimLast.Residual.B15RimLast.ArcBudget

