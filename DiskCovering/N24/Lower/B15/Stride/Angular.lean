module

public import DiskCovering.N24.Lower.B15.Stride.AngularBoxes
meta import DiskCovering.N24.Lower.B15.Stride.AngularBoxes

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.Angular
open DiskCovering.N24.Lower.B15.Stride.Cells DiskCovering.N24.Lower.B15.Stride.RadialCost
open scoped BigOperators
noncomputable section

def labels {d m : ℕ} (β : Fin d→Fin m) := List.ofFn fun j=>(β j).val
def gapSample (c : Cell) (β : List ℕ) (j : ℕ) :=
  (β.map (fun h=>vertex c h (j+1)-vertex c h j)).sum/(degree c:ℚ)

private theorem avg_add {d m : ℕ} (x : Fin m→ℝ) (f g : (Fin d→Fin m)→ℝ) :
    DiskCovering.N24.Lower.B15.Stride.Polar.average x (fun s=>f s+g s)=DiskCovering.N24.Lower.B15.Stride.Polar.average x f+DiskCovering.N24.Lower.B15.Stride.Polar.average x g := by
  simp [DiskCovering.N24.Lower.B15.Stride.Polar.average,mul_add,Finset.sum_add_distrib]

theorem mean_upper (c : Cell) (y : ℕ→ℝ) (x : Fin (m c)→ℝ) (positive : ∀ h,0≤x h)
    (total : ∑ h,x h=1) (rep : ∀ j,y j=∑ h,x h*(vertex c h.val j:ℝ)) (p : Pair) :
    Real.cos (2*Real.pi*(y (ports c p).2-y (ports c p).1))≤
      DiskCovering.N24.Lower.B15.Stride.Polar.average (d:=degree c) x (fun s=>(co c (labels s) p:ℝ)) := by
  let t:=template c p
  let q:=fun h : Fin (m c)=>middle t (classOf c p h.val)
  let U:ℝ:=Real.pi*(origin t:ℝ)
  let v:=fun h : Fin (m c)=>Real.pi*(q h:ℝ)
  let R:ℝ:=Real.pi*(size t:ℝ)
  have hR : 0≤R := mul_nonneg Real.pi_pos.le (by exact_mod_cast (ranges c p).2.1)
  have hr (h) : |v h|≤R := by
    dsimp only [v,R];rw [abs_mul,abs_of_pos Real.pi_pos]
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    exact_mod_cast (ranges c p).2.2.2.2 h
  have phaseForm : U+∑ h,x h*v h=2*Real.pi*(y (ports c p).2-y (ports c p).1) := by
    let r:=(ports c p).2
    let l:=(ports c p).1
    have each (h : Fin (m c)) :
        x h*v h=2*Real.pi*(x h*(vertex c h.val r:ℝ)-x h*(vertex c h.val l:ℝ))-U*x h := by
      have atH:=sample_eq c p h
      change t.knots.getD (classOf c p h.val) 0=vertex c h.val r-vertex c h.val l at atH
      dsimp [v,q,U,middle];rw [atH];push_cast;ring
    simp_rw [each]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum,total,
      ←rep r,←rep l,mul_one]
    ring
  rw [←phaseForm]
  apply (DiskCovering.N24.Lower.B15.Stride.Polar.mean_upper (d:=degree c) x v positive total U R hR hr).trans
  have narrow:=DiskCovering.N24.Lower.B15.Stride.Polar.mono x positive (fun s=>sample_bound c p s)
  rw [avg_add,DiskCovering.N24.Lower.B15.Stride.Polar.constant x total] at narrow
  exact narrow

private theorem coordinate {m d : ℕ} (x : Fin m→ℝ) (total : ∑ i,x i=1)
    (f : Fin m→ℝ) (k : Fin d) :
    DiskCovering.N24.Lower.B15.Stride.Polar.average x (fun s=>f (s k))=∑ j,x j*f j := by
  let g (i : Fin d) (j : Fin m):=if i=k then f j else 1
  have left (s : Fin d→Fin m) : (∏ i,g i (s i))=f (s k) := by simp [g]
  have right (i : Fin d) : (∑ j,x j*g i j)=if i=k then ∑ j,x j*f j else 1 := by
    by_cases h:i=k <;> simp [g,h,total]
  have E:=DiskCovering.N24.Lower.B15.Stride.Polar.expectation_mul x g
  simp_rw [left,right] at E
  simpa [Finset.prod_ite] using E

private theorem positiveDegree : ∀ c : Cell,0<degree c := by native_decide

theorem mean_gap (c : Cell) (y : ℕ→ℝ) (x : Fin (m c)→ℝ) (total : ∑ i,x i=1)
    (rep : ∀ j,y j=∑ h,x h*(vertex c h.val j:ℝ)) (j : ℕ) :
    y (j+1)-y j=DiskCovering.N24.Lower.B15.Stride.Polar.average (d:=degree c) x (fun β=>(gapSample c (labels β) j:ℝ)) := by
  let f (h : Fin (m c)) : ℝ := (vertex c h.val (j+1):ℝ)-(vertex c h.val j:ℝ)
  have one (β : Fin (degree c)→Fin (m c)) :
      (gapSample c (labels β) j:ℝ)=(1/(degree c:ℝ))*(∑ k,f (β k)) := by
    simp [gapSample,labels,List.map_ofFn,List.sum_ofFn,f,Rat.cast_sum,div_eq_inv_mul]
  have d0 : (degree c:ℝ)≠0:=by exact_mod_cast (positiveDegree c).ne'
  have eliminate : (∑ h,x h*f h)=y (j+1)-y j := by
    simp [f,mul_sub,Finset.sum_sub_distrib,←rep]
  simp_rw [one]
  rw [DiskCovering.N24.Lower.B15.Stride.Polar.scale,DiskCovering.N24.Lower.B15.Stride.Polar.sum_average]
  simp_rw [coordinate x total f]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,eliminate]
  field_simp [d0]

end
end DiskCovering.N24.Lower.B15.Stride.Angular
