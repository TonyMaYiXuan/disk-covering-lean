module

public import DiskCovering.N24.Lower.B16.PhaseSamples

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseTransfer
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (dot)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B16.PhaseNetwork DiskCovering.N24.Lower.B16.PhaseAffine DiskCovering.N24.Lower.B16.PhaseCurvature DiskCovering.N24.Lower.B16.PhaseTaylor DiskCovering.N24.Lower.B16.PhaseDomain DiskCovering.N24.Lower.B16.PhaseSamples
open DiskCovering.N24.Lower.B16.PhasePayments (T charge fee lower_for_cover)
open scoped BigOperators
noncomputable section

structure Frame where
  atPoint : Array ℚ
  slopes : Array ℚ

def a (f : Frame) (i : Axis) := f.atPoint.getD i.val 0

def planes (m : Modes) (c : Cell) (f : Frame) : List DiskCovering.N24.Lower.B16.PhasePayments.Plane :=
  [⟨⟨m.b₁,fun i=>m.v₁.getD i.val 0⟩,f.slopes.getD 0 0,(channel c 0).lower,(channel c 0).upper⟩,
   ⟨⟨m.b₂,fun i=>m.v₂.getD i.val 0⟩,f.slopes.getD 1 0,(channel c 1).lower,(channel c 1).upper⟩] ++
    (List.finRange 15).map (fun j => ⟨⟨m.shift,fun i=>if i=j then 1 else 0⟩,
      f.slopes.getD (2+j.val) 0,lo (j.val+1),hi (j.val+1)⟩)

def feeQ (p : DiskCovering.N24.Lower.B16.PhasePayments.Plane) (α : Axis → ℚ) :=
  let v:=∑ i,p.term.form i*α i
  max (p.term.weight*(p.lo-v)^2-p.slope*p.lo) (p.term.weight*(p.hi-v)^2-p.slope*p.hi)
def sumSlope (ps : List DiskCovering.N24.Lower.B16.PhasePayments.Plane) (i : Axis) := (ps.map (fun p=>p.slope*p.term.form i)).sum
def sumFee (ps : List DiskCovering.N24.Lower.B16.PhasePayments.Plane) (α : Axis → ℚ) := (ps.map (fun p=>feeQ p α)).sum

def check (n : Net) (m : Modes) (c : Cell) (f : Frame) :=
  let α:=a f
  let ps:=planes m c f
  let sm:=packet n α
  let gr:=Array.ofFn (gradient sm)
  let get (i : Axis) := gr.getD i.val ⟨0,0⟩
  let constant:=energyLower sm-(∑ i,(get i).hi*α i)-sumFee ps α/2
  let residual:=(∑ i,max 0 (coeff c i-((get i).lo-sumSlope ps i/2)))
  decide (f.atPoint.size=15 ∧ f.slopes.size=17 ∧ ordered α=true ∧ (∀ i,0≤α i) ∧
    (channel c 0).direction=m.v₁ ∧ (channel c 1).direction=m.v₂ ∧
    c.constant-roundingPayment+residual≤constant)

private theorem fee_cast (p : DiskCovering.N24.Lower.B16.PhasePayments.Plane) (α : Axis → ℚ) :
    (feeQ p α:ℝ)=fee p (fun i=>(α i:ℝ)) := by
  simp [feeQ,fee,T]

private theorem charge_sum (ps : List DiskCovering.N24.Lower.B16.PhasePayments.Plane) (α : Axis → ℚ) (y : Axis → ℝ) :
    (ps.map (fun p=>charge p (fun i=>(α i:ℝ)) y)).sum =
      (∑ i,(sumSlope ps i:ℝ)*y i)+(sumFee ps α:ℝ) := by
  induction ps with
  | nil => simp [sumSlope,sumFee]
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    have a (i) : sumSlope (p::ps) i=p.slope*p.term.form i+sumSlope ps i := rfl
    have b : sumFee (p::ps) α=feeQ p α+sumFee ps α := rfl
    simp only [a,b,Rat.cast_add,Rat.cast_mul,add_mul,Finset.sum_add_distrib,fee_cast,charge,T,Finset.mul_sum]
    simp_rw [mul_assoc]
    ring

private theorem bound_error (x l u : ℝ) (hu : u∈Set.Icc (0:ℝ) 1) :
    x*u≤l*u+max 0 (x-l) := by
  rcases le_total x l with less|more
  · linarith only [mul_le_mul_of_nonneg_right less hu.1,le_max_left 0 (x-l)]
  · have z:=mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr more)
    nlinarith only [z,le_max_right 0 (x-l)]

theorem sound_at (n : Net) (m : Modes) (hm : DiskCovering.N24.Lower.B16.PhaseCurvature.check n m=true)
    (c : Cell) (f : Frame) (hf : check n m c f=true) (y : Axis → ℝ)
    (range : InRange y) (bounds : ∀ j,y j∈Set.Icc (0:ℝ) 1) (hp : Projected c y) :
    support c y≤E n y := by
  let α:=a f
  let ps:=planes m c f
  let sm:=packet n α
  let gr:=gradient sm
  have raw :
      f.atPoint.size=15 ∧ f.slopes.size=17 ∧ ordered α=true ∧ (∀ i,0≤α i) ∧
      (channel c 0).direction=m.v₁ ∧ (channel c 1).direction=m.v₂ ∧
      c.constant-roundingPayment+(∑ i,max 0 (coeff c i-((gr i).lo-sumSlope ps i/2)))≤
        energyLower sm-(∑ i,(gr i).hi*α i)-sumFee ps α/2 := by
    simpa [check,α,ps,sm,gr,Array.getD_eq_getD_getElem?,Fin.isLt] using of_decide_eq_true hf
  obtain ⟨_,_,ord,hn,h₁,h₂,cmp⟩ := raw
  obtain ⟨_,_,_,b₁,b₂,isot,_⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp hm).1
  have hsame : ps.map PhasePayments.Plane.term=penalties m := by simp [ps,planes,penalties,List.map_map,Function.comp_def]
  have weightpos : ∀ p∈ps,0≤p.term.weight := by
    intro p h
    rcases List.mem_append.mp h with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> assumption
    · obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
      exact isot
  have box : ∀ p∈ps,T p.term y∈Set.Icc (p.lo:ℝ) p.hi := by
    intro p h
    rcases List.mem_append.mp h with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · simpa [T,DiskCovering.Exact.Interval.AffineBound.dot,h₁] using hp (0:Fin 2)
      · simpa [T,DiskCovering.Exact.Interval.AffineBound.dot,h₂] using hp (1:Fin 2)
    · obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
      have b:=range ((0:Port),j.succ) (by change 0<j.val+1; omega)
      simpa [T,angle,θ,apply_ite,ite_mul] using b
  have B:=DiskCovering.N24.Lower.B16.PhasePayments.lower n m hm (fun i=>(α i:ℝ)) y (DiskCovering.N24.Lower.B16.PhaseSamples.in_range α ord) range
    ps hsame weightpos box
  rw [charge_sum,linear_eval] at B
  have q := energy_bound n α ord
  let g:=actualDerivative n (fun i=>(α i:ℝ))
  have G (i : Axis) := gradient_mem n α ord i
  have one (i : Axis) : (coeff c i:ℝ)*y i ≤
      g i*(y i-α i)+(gr i).hi*α i-(sumSlope ps i:ℝ)*y i/2+
      ((max 0 (coeff c i-((gr i).lo-sumSlope ps i/2)):ℚ):ℝ) := by
    have loG : ((gr i).lo:ℝ)≤g i:=(G i).1
    have hiG : g i≤(gr i).hi:=(G i).2
    have byy:=bounds i
    have err:=bound_error (coeff c i) (((gr i).lo:ℝ)-sumSlope ps i/2) (y i) byy
    have nonneg : 0≤(α i:ℝ) := by exact_mod_cast hn i
    push_cast
    nlinarith only [err,mul_le_mul_of_nonneg_right loG byy.1,mul_le_mul_of_nonneg_right hiG nonneg]
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)
  have cmpR : (c.constant:ℝ)-roundingPayment+
      (∑ i, ((max 0 (coeff c i-((gr i).lo-sumSlope ps i/2)):ℚ):ℝ)) ≤
      (energyLower sm:ℝ)-(∑ i,((gr i).hi:ℝ)*(α i:ℝ))-(sumFee ps α:ℝ)/2 := by exact_mod_cast cmp
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div] at all
  let X : ℝ := ∑ i, (coeff c i : ℝ) * y i
  let Gstep : ℝ := ∑ i, g i * (y i - α i)
  let Hstep : ℝ := ∑ i, ((gr i).hi : ℝ) * (α i : ℝ)
  let Sstep : ℝ := ∑ i, (sumSlope ps i : ℝ) * y i
  let error : ℝ := ∑ i, ((max 0 (coeff c i - ((gr i).lo - sumSlope ps i / 2)) : ℚ) : ℝ)
  let K : ℝ := (c.constant : ℝ) - roundingPayment
  let Q : ℝ := energyLower sm
  let F : ℝ := sumFee ps α
  let E₀ : ℝ := E n (fun i => (α i : ℝ))
  have hAll : X ≤ Gstep + Hstep - Sstep / 2 + error := all
  have hMargin : K + error ≤ Q - Hstep - F / 2 := cmpR
  have hEnergy : Q ≤ E₀ := q
  have hBound : E₀ + Gstep - (Sstep + F) / 2 ≤ E n y := B
  change K + X ≤ E n y
  linarith only [hAll, hMargin, hEnergy, hBound]

theorem sound {N : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover N R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) (n : Net) (m : Modes) (hm : DiskCovering.N24.Lower.B16.PhaseCurvature.check n m=true)
    (c : Cell) (f : Frame) (hf : check n m c f=true) (hp : Projected c (x D hb)) :
    support c (x D hb)≤boundaryEnergy n (DiskCovering.N24.Lower.B16.PathExclusion.switchTurn D hb) := by
  rw [←DiskCovering.N24.Lower.B16.PhaseRange.network_energy]
  exact sound_at n m hm c f hf (x D hb) (DiskCovering.N24.Lower.B16.PhaseRange.original D hb hu) (coord_box D hb) hp

end
end DiskCovering.N24.Lower.B16.PhaseTransfer
