module

public import DiskCovering.N30.Lower.B15.PositiveCells.Consequences
public import DiskCovering.N30.Lower.B16.LongCells.Prices
public import DiskCovering.N30.Lower.Classification.MinimumStress

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification Classification.OwnerWindows Classification.PinRodWindow B15.Endpoint
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

def halfAngle (i j : Fin 16) : ℝ := Real.pi*delta M.diagram i j

/-- End data refer to the very same arc and the incident rods in the diagram. -/
structure EndCell (hb : M.diagram.B=16) (l : LengthBand) (i j : Fin 16) (s : ℕ) : Prop where
  positive : 0<s
  count : steps i j=s+2
  short : delta M.diagram i j≤1/2
  rods : Joins M.diagram hb l i j
  common : ∃ v : ℝ,0≤v ∧ halfAngle M i j+v≤Real.pi/2 ∧
    halfAngle M i j≤2*beta (1/M.diagram.rho) v+s*Real.arcsin M.diagram.rho ∧
    (l.steps:ℝ)/2*Real.sin (halfAngle M i j+v)≤(1/M.diagram.rho)*Real.sin (halfAngle M i j)

theorem of_ordered (hb : M.diagram.B=16) (C : B15.PositiveCells.OrderedCell M.diagram hb) :
    EndCell M hb C.lengthBand C.first C.last C.inside := by
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have pos:=Classification.OwnerAreaBudget.positive_radius M.diagram
  have q : 2<1/M.diagram.rho := (lt_div_iff₀ pos).mpr (by
    norm_num [upperRadius,upperRadiusQ] at hU
    linarith)
  obtain ⟨x,y⟩:=C.direction_sums
  obtain ⟨v,hv,top,pay,proj⟩:=B15.PositiveCells.common_end_from_rods C.half_pos q C.theta_nonnegative
    C.theta_half C.left_range C.right_range C.leftArc_range.1 C.leftArc_range.2
    C.rightArc_range.1 C.rightArc_range.2 C.left_rod C.right_rod C.remainder C.responsibility
    C.individual_cap C.angle C.ordered x y
  have size : (C.lengthBand.steps:ℝ)/2=C.halfSteps := by rw [C.steps_eq];push_cast;ring
  refine ⟨C.inside_pos,C.owner_count,C.short_arc,C.physical_path,v,hv,?_,?_,?_⟩
  · simpa only [halfAngle,←C.theta_eq] using top
  · simpa only [halfAngle,←C.theta_eq] using pay
  · simpa only [size,halfAngle,←C.theta_eq] using proj

def Priced (l : LengthBand) (s : ℕ) (θ : ℝ) : Prop :=
  (l=.four ∧ s=1 ∧ θ<113/250) ∨
  (l=.six ∧ s=1 ∧ θ<13/40) ∨
  (l=.six ∧ s=2 ∧ θ<357/500) ∨
  (l=.eight ∧ s=3 ∧ θ<3/4) ∨
  (l=.eight ∧ s=4 ∧ θ<53/50)

theorem price_of_bounds (l : LengthBand) (s : ℕ) (r q θ v : ℝ)
    (spos : 0<s) (pos : 0<r) (inv : q*r=1) (hU : r<upperRadius)
    (q9 : 9/2≤q) (q5 : q≤5) (hθ : 0<θ) (v0 : 0≤v) (top : θ+v≤Real.pi/2)
    (pay : θ≤2*beta q v+s*Real.arcsin r)
    (proj : (l.steps:ℝ)/2*Real.sin (θ+v)≤q*Real.sin θ)
    (circle : Real.pi≤θ+(14-(s:ℝ))*(11/50)) (angle : θ<Real.pi*(l.cap:ℝ)) :
    Priced l s θ := by
  have span : (l = .four → s+2≤3) ∧ (l = .six → s+2≤4) ∧ (l = .eight → s+2≤6) := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · by_contra! large
      have n : (2:ℝ)≤s:=by exact_mod_cast (show 2≤s by omega)
      norm_num [Classification.OwnerWindows.LengthBand.cap] at angle
      linarith only [circle,angle,n,Real.pi_gt_d4,Real.pi_lt_d4]
    · by_contra! large
      have n : (3:ℝ)≤s:=by exact_mod_cast (show 3≤s by omega)
      norm_num [Classification.OwnerWindows.LengthBand.cap] at angle
      linarith only [circle,angle,n,Real.pi_gt_d4,Real.pi_lt_d4]
    · by_contra! large
      have n : (5:ℝ)≤s:=by exact_mod_cast (show 5≤s by omega)
      norm_num [Classification.OwnerWindows.LengthBand.cap] at angle
      linarith only [circle,angle,n,Real.pi_gt_d4,Real.pi_lt_d4]
  have endprice {m : ℕ} (hm : m=3 ∨ m=4) (steps_eq : (l.steps:ℝ)/2=m)
      (sc : (s:ℝ)≤(if m=3 then 1 else 3)) (target : ℚ)
      (ok : check m s target 17 (9/2) 5 0 (1/3)=true) : θ<(target:ℝ) := by
    rw [steps_eq] at proj
    exact common_endpoint q9 q5 pos inv hU hθ v0 top m s hm sc target pay proj ok
  cases l with
  | four =>
    exact Or.inl ⟨rfl,by have := span.1 rfl; omega,by norm_num [Classification.OwnerWindows.LengthBand.cap] at angle;linarith [Real.pi_lt_d4]⟩
  | six =>
    rcases (show s=1 ∨ s=2 by have := span.2.1 rfl; omega) with rfl|rfl
    · have h:=endprice (m:=3) (Or.inl rfl) (by norm_num [Classification.OwnerWindows.LengthBand.steps]) (by norm_num) _ price31
      exact Or.inr (Or.inl ⟨rfl,rfl,by push_cast at h; exact h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by norm_num [Classification.OwnerWindows.LengthBand.cap] at angle;linarith [Real.pi_lt_d4]⟩))
  | eight =>
    rcases (show s=1 ∨ s=2 ∨ s=3 ∨ s=4 by have := span.2.2 rfl; omega) with rfl|rfl|rfl|rfl
    · have h:=endprice (m:=4) (Or.inr rfl) (by norm_num [Classification.OwnerWindows.LengthBand.steps]) (by norm_num) _ price41
      norm_num at h circle
      exfalso;linarith only [circle,h,Real.pi_gt_d4]
    · have h:=endprice (m:=4) (Or.inr rfl) (by norm_num [Classification.OwnerWindows.LengthBand.steps]) (by norm_num) _ price42
      norm_num at h circle
      exfalso;linarith only [circle,h,Real.pi_gt_d4]
    · have h:=endprice (m:=4) (Or.inr rfl) (by norm_num [Classification.OwnerWindows.LengthBand.steps]) (by norm_num) _ price43
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by push_cast at h; exact h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,by norm_num [Classification.OwnerWindows.LengthBand.cap] at angle;linarith [Real.pi_lt_d4]⟩)))

theorem physical (hb : M.diagram.B=16) (l : LengthBand) (i j : Fin 16) (s : ℕ)
    (F : EndCell M hb l i j s) : Priced l s (halfAngle M i j) := by
  let D:=M.diagram
  let θ:=halfAngle M i j
  let q:=1/D.rho
  obtain ⟨spos,count,short,walk,v,v0,top,pay,proj⟩:=F
  have lower : optimalRadius D.m≤D.rho := csInf_le (feasible_bddBelow _)
    (show feasible D.m D.rho from ⟨D.center,D.covering⟩)
  have band:=M.above_fifth
  have same : optimalRadius D.m=optimalRadius M.count := congrArg optimalRadius M.same_count
  have rpos : 1/5<D.rho := by linarith only [lower,same,band]
  have pos : 0<D.rho := by linarith
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have inv : q*D.rho=1 := by dsimp [q];field_simp
  have q9 : 9/2≤q := by
    apply (le_div_iff₀ pos).mpr
    norm_num [upperRadius,upperRadiusQ] at hU
    linarith
  have q5 : q≤5 := (div_le_iff₀ pos).mpr (by linarith)
  have ne : i≠j := by
    intro e
    subst j
    have eq : steps i i=0 := by simp [steps,show i.val+16-i.val=16 by omega]
    omega
  have countBoth:=cyclic_count i j ne
  have rest : (steps j i:ℝ)+s=14 := by exact_mod_cast (show steps j i+s=14 by omega)
  have total:=congrArg (fun x : ℝ=>Real.pi*x) (swap_delta D ne)
  have outside:=mul_le_mul_of_nonneg_left (actual_window_upper D hb j i) Real.pi_pos.le
  have unit : Real.pi*(maxTurn:ℝ)≤11/50 := by norm_num [maxTurn];linarith [Real.pi_lt_d4]
  have sum:=mul_le_mul_of_nonneg_left unit (Nat.cast_nonneg (steps j i):0≤(steps j i:ℝ))
  have circle : Real.pi≤θ+(14-(s:ℝ))*(11/50) := by
    dsimp only [θ,halfAngle,Function.comp_apply]
    nlinarith only [rest,total,outside,sum]
  have one : 1≤(s:ℝ) := by exact_mod_cast spos
  have hθ : 0<θ:=by linarith only [circle,one,Real.pi_gt_three]
  have lo : 0≤delta D i j:=by
    apply nonneg_of_mul_nonneg_right (show 0≤Real.pi*delta D i j from hθ.le) Real.pi_pos
  have hi : (l.cap:ℝ)<1/2 := by
    have h := Rat.cast_lt (K := ℝ).mpr (short_gates l).2
    push_cast at h; exact h
  have rod:=cap D hb l i j walk lo (by linarith only [hi,short])
  have angle : θ<Real.pi*(l.cap:ℝ):=mul_lt_mul_of_pos_left rod Real.pi_pos
  exact price_of_bounds l s D.rho q θ v spos pos inv hU q9 q5 hθ v0 top pay proj circle angle
end
end DiskCovering.N30.Lower.B16.LongCells
