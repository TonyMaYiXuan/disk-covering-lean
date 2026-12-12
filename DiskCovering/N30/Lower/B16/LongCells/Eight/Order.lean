module

public import DiskCovering.Exact.Certificate.FastFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N30.Lower.B16.LongCells.Eight.Vertices
meta import DiskCovering.N30.Lower.B16.LongCells.Eight.Vertices

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells.Eight

open scoped BigOperators Classical
noncomputable section

def jumps (x : Fin 8→ℝ) (j : Fin 9) : ℝ :=
  (![(1+x 0)/2,(x 1-x 0)/2,(x 2-x 1)/2,(x 3-x 2)/2,(x 4-x 3)/2,
      (x 5-x 4)/2,(x 6-x 5)/2,(x 7-x 6)/2,(1-x 7)/2] : Fin 9→ℝ) j

private theorem jump_nonneg (x : Fin 8→ℝ) (mono : Monotone x) (lo : -1≤x 0) (hi : x 7≤1) :
    ∀ j,0≤jumps x j := by
  intro j
  fin_cases j <;> dsimp [jumps] <;> first
    | positivity
    | exact div_nonneg (sub_nonneg.mpr (mono (by decide))) (by norm_num)
    | linarith only [lo,hi]

def lidx (a : Fin 4) : Fin 9:=⟨a.val,by omega⟩
def ridx (b : Fin 4) : Fin 9:=⟨8-b.val,by omega⟩
def margin (a : Fin 4) : ℝ:=4-(a.val:ℝ)
private theorem positive (a : Fin 4) : 0<margin a:=by fin_cases a <;> norm_num [margin]

private theorem split_sum (f : Fin 9→ℝ) :
    (∑ j,f j)=f 4+(∑ a : Fin 4,f (lidx a))+∑ b : Fin 4,f (ridx b):=by
  simp [Fin.sum_univ_succ,lidx,ridx]; ring

private theorem cuts (x : Fin 8→ℝ) (i : Fin 8) :
    (∑ j : Fin 9,jumps x j*(cut j.val i:ℝ))=x i := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ,jumps,cut] <;> ring

/-- Express every sorted mean-zero octuple as one convex combination of
the 17 two-threshold vertices. The same weights work in all coordinates. -/
theorem decompose (x : Fin 8→ℝ) (mono : Monotone x) (lo : -1≤x 0) (hi : x 7≤1)
    (balance : ∑ i,x i=0) :
    ∃ w : Atom→ℝ,(∀ h,0≤w h) ∧ (∑ h,w h)=1 ∧ ∀ i,(∑ h,w h*(value h i:ℝ))=x i := by
  let d:=jumps x
  let L:=fun a=>d (lidx a)
  let R:=fun b=>d (ridx b)
  let m:=∑ a,L a*margin a
  have hL (a : Fin 4) : 0≤L a:=jump_nonneg x mono lo hi _
  have hR (a : Fin 4) : 0≤R a:=jump_nonneg x mono lo hi _
  have h4 : 0≤d 4:=jump_nonneg x mono lo hi _
  have total : (∑ j,d j)=1:=by norm_num [Fin.sum_univ_succ,d,jumps]; ring
  have wind : ∑ b,R b*margin b=m:=by
    simp [Fin.sum_univ_succ,L,R,m,d,margin,lidx,ridx,jumps] at balance ⊢
    linarith only [balance]
  have non : 0≤m:=Finset.sum_nonneg (fun i _=>mul_nonneg (hL i) (positive i).le)
  rcases non.eq_or_lt with zero|pos
  · have lz:=Finset.sum_eq_zero_iff_of_nonneg (fun a (_ : a∈(Finset.univ:Finset (Fin 4)))=>mul_nonneg (hL a) (positive a).le)
    have rz:=Finset.sum_eq_zero_iff_of_nonneg (fun a (_ : a∈(Finset.univ:Finset (Fin 4)))=>mul_nonneg (hR a) (positive a).le)
    have noL (i : Fin 4) : d (lidx i)=0:= (mul_eq_zero.mp (lz.mp zero.symm i (Finset.mem_univ i))).resolve_right (positive i).ne'
    have noR (i : Fin 4) : d (ridx i)=0:= (mul_eq_zero.mp (rz.mp (wind.trans zero.symm) i (Finset.mem_univ i))).resolve_right (positive i).ne'
    rw [split_sum] at total
    simp only [noL,noR,Finset.sum_const_zero,add_zero] at total
    let w : Atom→ℝ:=fun h=>if h=none then 1 else 0
    refine ⟨w,fun h=>by dsimp [w];split <;> norm_num,by simp [w],?_⟩
    intro i
    have v:=cuts x i
    rw [split_sum] at v
    change d 4*(cut 4 i:ℝ)+(∑ a : Fin 4,d (lidx a)*(cut (lidx a).val i:ℝ))+
      (∑ a : Fin 4,d (ridx a)*(cut (ridx a).val i:ℝ))=_ at v
    rw [Fintype.sum_option]
    simp only [w,ite_eq_left rfl,one_mul,Option.some_ne_none,ite_false,zero_mul,Finset.sum_const_zero,add_zero]
    simpa only [value,total,noL,noR,zero_mul,one_mul,Finset.sum_const_zero,add_zero] using v
  · let w : Atom→ℝ
          | none=>d 4
          | some (a,b)=>L a*R b*(margin a+margin b)/m
    have wpos (h : Atom) : 0≤w h:=by
      rcases h with _|⟨a,b⟩
      · exact h4
      · exact div_nonneg (mul_nonneg (mul_nonneg (hL a) (hR b)) (add_nonneg (positive a).le (positive b).le)) pos.le
    have affine (f : Fin 9→ℝ) (g : Atom→ℝ) (at4 : g none=f 4)
        (pair : ∀ a b,g (some (a,b))=(margin b*f (lidx a)+margin a*f (ridx b))/(margin a+margin b)) :
        (∑ h,w h*g h)=∑ j,d j*f j:=by
      have row (a b : Fin 4) : w (some (a,b))*g (some (a,b))*m=
          (L a*f (lidx a))*(R b*margin b)+(L a*margin a)*(R b*f (ridx b)):=by
        rw [pair]
        dsimp only [w]
        field_simp [pos.ne',(add_pos (positive a) (positive b)).ne']
      have inner (a : Fin 4) :
          (∑ b,w (some (a,b))*g (some (a,b))*m)=
            L a*f (lidx a)*m+(L a*margin a)*(∑ b,R b*f (ridx b)):=by
        simp only [row,Finset.sum_add_distrib,←Finset.mul_sum,wind]
      have collect :
          (∑ a,∑ b,w (some (a,b))*g (some (a,b))*m)=
              (∑ a,L a*f (lidx a))*m+m*(∑ b,R b*f (ridx b)):=by
        simp only [inner,Finset.sum_add_distrib,←Finset.sum_mul,m]
      apply mul_right_cancel₀ pos.ne'
      calc
        (∑ h,w h*g h)*m=d 4*f 4*m+∑ a : Fin 4,∑ b : Fin 4,w (some (a,b))*g (some (a,b))*m:=by
          conv_lhs => rw [Fintype.sum_option,Fintype.sum_prod_type,add_mul];simp only [Finset.sum_mul,at4]
        _=(d 4*f 4+(∑ a,L a*f (lidx a))+∑ b,R b*f (ridx b))*m:=by rw [collect];ring
        _=(∑ j : Fin 9,d j*f j)*m:=by
          rw [split_sum (fun j=>d j*f j)]
    refine ⟨w,wpos,?_,?_⟩
    · have eq:=affine (fun _=>1) (fun _=>1) rfl (fun a b=>by field_simp [(add_pos (positive a) (positive b)).ne']; ring)
      simpa only [mul_one,total] using eq
    · intro i
      apply (affine (fun j=>(cut j.val i:ℝ)) (fun h=>(value h i:ℝ)) rfl (fun a b=>?_)).trans (cuts x i)
      fin_cases a <;> fin_cases b <;> fin_cases i <;> norm_num [value,mix,cut,margin,lidx,ridx]

end
end DiskCovering.N30.Lower.B16.LongCells.Eight
