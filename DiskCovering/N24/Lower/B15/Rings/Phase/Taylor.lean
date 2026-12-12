module

public import DiskCovering.N24.Lower.B15.Rings.Phase.Curvature
public import DiskCovering.N24.Lower.B15.Rings.Phase.Domain

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor
open DiskCovering.N24.Lower.B15.Rings.Phase.PhaseNetwork DiskCovering.N24.Lower.B15.Rings.Phase.PhaseAffine DiskCovering.N24.Lower.B15.Rings.Phase.PhaseCurvature
open scoped BigOperators
noncomputable section

def θ (x : Axis → ℝ) : Port → ℝ := Fin.cases 0 x
def angle (q : Pairs) (x : Axis → ℝ) := θ x q.2-θ x q.1
def weight (n : Net) (q : Pairs) : ℚ := (conductance n q:ℚ)/scale
def curv (n : Net) (m : Modes) (q : Pairs) : ℚ :=
  scaledCurvature (weight n q) (m.lowerCos.getD (q.2.val-q.1.val-1) (-1))

def InRange (x : Axis → ℝ) : Prop :=
  ∀ q : Pairs, q.1<q.2 → angle q x∈Set.Icc (lo (q.2.val-q.1.val):ℝ) (hi (q.2.val-q.1.val))

def E (n : Net) (x : Axis → ℝ) :=
  ∑ q : Pairs, 2*(weight n q:ℝ)*(1-Real.cos (2*Real.pi*angle q x))
def linear (n : Net) (a y : Axis → ℝ) :=
  ∑ q : Pairs,4*Real.pi*(weight n q:ℝ)*Real.sin (2*Real.pi*angle q a)*(angle q y-angle q a)

theorem E_boundary (n : Net) (x : Axis → ℝ) : E n x=boundaryEnergy n (θ x) := by
  unfold E boundaryEnergy angle weight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  push_cast
  ring

private theorem unit_apply (p : Port) (v : Axis → ℝ) :
    (∑ i,(unit p i:ℝ)*v i)=θ v p := by
  cases p using Fin.cases with
  | zero => simp [unit,θ]
  | succ j => simp [unit,θ,apply_ite,ite_mul]

private theorem pair_apply (q : Pairs) (v : Axis → ℝ) :
    (∑ i,(pairForm q i:ℝ)*v i)=angle q v := by
  simp only [pairForm,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib,unit_apply,angle]

private theorem flat_sum {A B : Type*} (L : List A) (f : A → List B) (g : B → ℝ) :
    ((L.flatMap f).map g).sum=(L.map (fun a=>((f a).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem curvature_eq (n : Net) (m : Modes) (v : Axis → ℝ) :
    value (pairs n m) v=∑ q : Pairs,(curv n m q:ℝ)*(angle q v)^2 := by
  simp only [pairs,pairsAt,value,flat_sum,List.map_map,Function.comp_def,pair_apply]
  simp [curv,weight,conductance,←Fin.sum_univ_def,Fintype.sum_prod_type,apply_ite]

private theorem sub_theta (x y : Axis → ℝ) (i : Port) :
    θ (fun k=>y k-x k) i=θ y i-θ x i := by
  cases i using Fin.cases <;> simp [θ]

private theorem delta (a y : Axis → ℝ) (q : Pairs) :
    angle q (fun k=>y k-a k)=angle q y-angle q a := by
  simp only [angle,sub_theta]
  ring

/-- A single tangent on a common physical phase vector. Only the three
explicit projections and the isotropic term can decrease its affine bound. -/
theorem lower (n : Net) (m : Modes) (ok : DiskCovering.N24.Lower.B15.Rings.Phase.PhaseCurvature.check n m=true)
    (a y : Axis → ℝ) (ha : InRange a) (hy : InRange y) :
    E n a+linear n a y - value (penalties m) (fun i=>y i-a i)/2 ≤ E n y := by
  have h (q : Pairs) :
      2*(weight n q:ℝ)*(1-Real.cos (2*Real.pi*angle q a))+
      4*Real.pi*(weight n q:ℝ)*Real.sin (2*Real.pi*angle q a)*(angle q y-angle q a)+
      (curv n m q:ℝ)*(angle q y-angle q a)^2/2 ≤
      2*(weight n q:ℝ)*(1-Real.cos (2*Real.pi*angle q y)) := by
    by_cases ij : q.1<q.2
    · let k : Fin 14 := ⟨q.2.val-q.1.val-1,by have := q.2.isLt; omega⟩
      have idx : k.val+1=q.2.val-q.1.val := by change q.2.val-q.1.val-1+1=_; have := Fin.lt_def.mp ij; omega
      have hn : (0:ℚ)≤weight n q := by unfold weight; positivity
      have H := tangent m n ok k _ hn (angle q a) (angle q y)
        (by rw [idx]; exact ha q ij) (by rw [idx]; exact hy q ij)
      simpa only [curv,k,div_mul_eq_mul_div] using H
    · simp [weight,conductance,ij,curv,scaledCurvature]
  have rhs := Finset.sum_le_sum (s:=Finset.univ) (fun q _ => h q)
  simp only [Finset.sum_add_distrib,←Finset.sum_div] at rhs
  have paid := curvature_sound n m ok (fun i=>y i-a i)
  rw [curvature_eq] at paid
  simp_rw [delta] at paid
  change E n a+linear n a y+_/2≤E n y at rhs
  linarith only [rhs,paid]

end
end DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor
