module

public import DiskCovering.N29.Lower.B17.SwitchMatrix
public import DiskCovering.N29.Lower.B17.Unit22Secant

@[expose] public section

/-! Physical capped gaps and one positive turn imply the four joint Hermitian
winding budgets of both switch families in unit 22. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix
open Geometry.Basic (cross length sqNorm vsub)
open Fin.NatCast
open scoped BigOperators

noncomputable def turnPoint (t : ℝ) (p : Point) : Point :=
  (Real.cos t*p.1-Real.sin t*p.2,Real.sin t*p.1+Real.cos t*p.2)

private theorem turn_add (t u : ℝ) (p : Point) :
    turnPoint u (turnPoint t p) = turnPoint (t+u) p := by
  ext <;> simp [turnPoint,Real.cos_add,Real.sin_add] <;> ring

private theorem turn_pair (p : Point) (h : sqNorm p = 1) (t : ℝ) :
    p.1*(turnPoint t p).1+p.2*(turnPoint t p).2 = Real.cos t ∧
    cross p (turnPoint t p) = Real.sin t := by
  have h₁ := congrArg ((Real.cos t)*·) h
  have h₂ := congrArg ((Real.sin t)*·) h
  unfold sqNorm at h₁ h₂
  constructor <;> simp [turnPoint,cross] <;> nlinarith only [h₁,h₂]

structure PhysicalGaps (p : Nat → Point) (g : Fin 17 → ℝ) : Prop where
  unit_length : ∀ i : Fin 17, sqNorm (p i.val) = 1
  bounded : ∀ i, 0 ≤ g i ∧ g i ≤ 2*Real.pi*(turnCap : ℝ)
  winding : ∑ i, g i = 2*Real.pi
  transport : ∀ i : Fin 17, p (i+1 : Fin 17).val = turnPoint (g i) (p i.val)

noncomputable def arc (g : Fin 17 → ℝ) : Nat → Fin 17 → ℝ
  | 0,_ => 0
  | n+1,i => arc g n i + g (i+(n:Fin 17))

private theorem arc_sum (g : Fin 17 → ℝ) (n : Nat) :
    (∑ i, arc g n i) = (n:ℝ)*∑ i, g i := by
  induction n with
  | zero => simp [arc]
  | succ n ih =>
    have perf : (∑ i, g (i+(n:Fin 17))) = ∑ i, g i :=
      Equiv.sum_comp (Equiv.addRight (n:Fin 17)) g
    simp only [arc,Finset.sum_add_distrib,perf,ih,Nat.cast_succ]
    ring

private theorem arc_cap {p : Nat → Point} {g : Fin 17 → ℝ} (h : PhysicalGaps p g)
    (n : Nat) (i : Fin 17) : arc g n i ≤ (n:ℝ)*(2*Real.pi*(turnCap : ℝ)) := by
  induction n with
  | zero => simp [arc]
  | succ n ih =>
    simp only [arc,Nat.cast_succ]
    linarith [(h.bounded (i+(n:Fin 17))).2]

theorem arc_transport {p : Nat → Point} {g : Fin 17 → ℝ} (h : PhysicalGaps p g)
    (n : Nat) (i : Fin 17) :
    p (i+(n:Fin 17)).val = turnPoint (arc g n i) (p i.val) := by
  induction n with
  | zero => ext <;> simp [arc,turnPoint]
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,h.transport,ih,turn_add]; rfl

private theorem from_gaps {p : Nat → Point} {g : Fin 17 → ℝ} (h : PhysicalGaps p g)
    (w : CenteredForm) (mode : w = w1 ∨ w = w2 ∨ w = w3 ∨ w = w4) : centered w p ≤ 0 := by
  let θ := 2*Real.pi*((w.step:ℝ)/17)
  have one (i : Fin 17) :
      (w.diag:ℝ)*sqNorm (p i.val) +
        2*(w.re:ℝ)*((p i.val).1*(p ((i.val+w.step)%17)).1+(p i.val).2*(p ((i.val+w.step)%17)).2) -
        2*(w.im:ℝ)*cross (p i.val) (p ((i.val+w.step)%17)) ≤ -(arc g w.step i-θ)/2 := by
    have idx : (i+(w.step:Fin 17)).val = (i.val+w.step)%17 := by
      simp [Fin.val_add,Fin.val_natCast]
    have pa := arc_transport h w.step i
    rw [idx] at pa
    have pr := turn_pair (p i.val) (h.unit_length i) (arc g w.step i)
    rw [pa,pr.1,pr.2,h.unit_length i,mul_one]
    apply centered_term_le w mode
    calc
      _ ≤ (w.step:ℝ)*(2*Real.pi*(turnCap:ℝ)) := arc_cap h w.step i
      _ = _ := by ring
  have balance : (∑ i : Fin 17, (arc g w.step i-θ)) = 0 := by
    simp only [Finset.sum_sub_distrib,arc_sum,h.winding,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,θ]
    push_cast
    ring
  have s := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => one i)
  simpa only [centered,← Finset.sum_div,Finset.sum_neg_distrib,balance,neg_zero,zero_div] using s

theorem centered_from_physical_gaps {p : Nat → Point} {g : Fin 17 → ℝ} (h : PhysicalGaps p g) :
    centered w2 p ≤ 0 ∧ centered w1 p ≤ 0 ∧ centered w3 p ≤ 0 ∧ centered w4 p ≤ 0 :=
  ⟨from_gaps h _ (Or.inr (Or.inl rfl)),from_gaps h _ (Or.inl rfl),
    from_gaps h _ (Or.inr (Or.inr (Or.inl rfl))),from_gaps h _ (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem area_from_physical_gaps {p : Nat → Point} {g : Fin 17 → ℝ} (h : PhysicalGaps p g) :
    (areaFloor : ℝ) ≤ cycleArea p 0 := by
  have he : cycleArea p 0 = (1/2)*∑ i : Fin 17, Real.sin (g i) := by
    unfold cycleArea Energy.Analytic.CircleAnchorArea.area
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i+1 : Fin 17).val = (i.val+1)%17 := rfl
    have hp := h.transport i
    rw [hi] at hp
    simpa only [Nat.zero_add,hp] using
      (show cross (p i.val) (p ((i.val+1)%17)) = Real.sin (g i) by
        rw [hp]; exact (turn_pair _ (h.unit_length i) _).2)
  rw [he]
  exact anchor_floor_of_sine_sum g h.bounded h.winding

theorem ordered_switch_contradiction {p : Nat → Point} {g : Fin 17 → ℝ}
    {r : ℝ} {pack : Packet} {c : PaidWord}
    (hp : pack ∈ switchPackets.toList) (hc : c ∈ pack.cases) (hr : 0 ≤ r)
    (hu : r ≤ (upperBound : ℝ))
    (actual : ∀ uv ∈ rods faces c.word, length (vsub (p uv.1) (p uv.2)) ≤ r)
    (gaps : PhysicalGaps p g)
    (owner : cycleArea p 17 ≤ 39*(ownerFaceArea : ℝ)*upperBound^2)
    (deep : sqNorm (p 44)+sqNorm (p 45) ≤ (deepUnitBudget : ℝ)) : False := by
  obtain ⟨h2,h1,h3,h4⟩ := centered_from_physical_gaps gaps
  exact actual_switch_contradiction hp hc hr hu actual gaps.unit_length (area_from_physical_gaps gaps)
    owner deep h2 h1 h3 h4

end DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix
