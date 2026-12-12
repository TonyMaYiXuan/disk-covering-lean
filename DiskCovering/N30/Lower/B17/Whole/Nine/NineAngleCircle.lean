module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleProof
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleProof

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleCircle
open Exact.Root (ClosedBox)
open DiskCovering.Geometry.Basic (cross dot sqNorm)
open NineAnnulus.Chart DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusFees DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleProof DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleRange
open DiskCovering.Exact Exact.Interval Exact.Certificate
open scoped BigOperators

noncomputable section
def phase (g : I→ℝ) (i : ℕ) :=∑j : I,if j.val < i then g j else 0
def angle (g : I→ℝ) (e : Pair):=Exact.Interval.GapAngleBox.segmentSumR g e.val.1.val e.val.2.val

theorem phase_add (g : I→ℝ) (i : I) : phase g (i.val+1)=phase g i.val+g i:=by
  have h (j : I) : (if j.val < i.val+1 then g j else 0)=(if j.val < i.val then g j else 0)+(if j=i then g i else 0):=by
    by_cases eq:j=i
    · subst j;simp
    · by_cases l:j.val < i.val <;> simp [eq,l,show j.val < i.val+1 ↔ j.val < i.val by
                                           have ne:j.val≠i.val:=fun q=>eq (Fin.ext q);omega]
  simp only [phase,h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem identity (g : I→ℝ) (e : Pair) : angle g e=phase g e.val.2.val-phase g e.val.1.val:=by
  unfold angle Exact.Interval.GapAngleBox.segmentSumR
  rw [phase,phase,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold Exact.Interval.GapAngleBox.inSegment
  have ab : e.val.1.val < e.val.2.val := e.property
  by_cases h1 : e.val.1.val ≤ j.val <;> by_cases h2 : j.val < e.val.2.val
  · have h1' : ¬j.val < e.val.1.val := by omega
    simp [h1,h2,h1']
  · have h1' : ¬j.val < e.val.1.val := by omega
    simp [h1,h2,h1']
  · have h1' : j.val < e.val.1.val := by omega
    simp [h1,h2,h1']
  · exfalso; omega

private theorem multiply (a b c : Point) (unit : sqNorm b=1) :
    dot a c=dot a b*dot b c-cross a b*cross b c ∧
      cross a c=cross a b*dot b c+dot a b*cross b c:=by
  dsimp [sqNorm] at unit
  dsimp [dot,cross]
  constructor <;> nlinarith only [congrArg (fun u : ℝ=>u*(a.1*c.1+a.2*c.2)) unit,
    congrArg (fun u : ℝ=>u*(a.1*c.2-a.2*c.1)) unit]

theorem cos_sin {r : ℝ} {w : Word} (T : Realized w r)
    (g : I→ℝ) (pairs : ∀i,dot (T.pin i) (T.pin (i+1))=Real.cos (g i) ∧
       cross (T.pin i) (T.pin (i+1))=Real.sin (g i)) (e : Pair) :
    dot (T.pin e.val.1) (T.pin e.val.2)=Real.cos (angle g e) ∧
      cross (T.pin e.val.1) (T.pin e.val.2)=Real.sin (angle g e):=by
  have origin (k : ℕ) (hk:k<17) :
      dot (T.pin 0) (T.pin ⟨k,hk⟩)=Real.cos (phase g k) ∧
      cross (T.pin 0) (T.pin ⟨k,hk⟩)=Real.sin (phase g k):=by
    induction k with
    | zero=>
      have len:=T.unit 0
      simp only [phase,Nat.not_lt_zero,ite_false,Finset.sum_const_zero,Real.cos_zero,Real.sin_zero]
      constructor
      · simpa [dot,sqNorm,pow_two] using len
      · change (T.pin 0).1*(T.pin 0).2-(T.pin 0).2*(T.pin 0).1=0; ring
    | succ k ih=>
      let j : I:=⟨k,by omega⟩
      have h:=multiply (T.pin 0) (T.pin j) (T.pin (j+1)) (T.unit j)
      have q:=ih j.isLt
      have idx:(j+1:I)=⟨k+1,hk⟩:=by apply Fin.ext;exact Nat.mod_eq_of_lt hk
      have step:=phase_add g j
      rw [idx] at h
      have qq:=pairs j
      rw [idx] at qq
      change phase g (k+1)=phase g k+g j at step
      rw [step,Real.cos_add,Real.sin_add]
      simpa only [j,q.1,q.2,qq.1,qq.2] using h
  let i:=e.val.1;let j:=e.val.2
  have a:=origin i.val i.isLt;have b:=origin j.val j.isLt
  have h:=multiply (T.pin i) (T.pin 0) (T.pin j) (T.unit 0)
  have hr : cross (T.pin i) (T.pin 0)= -cross (T.pin 0) (T.pin i):=by unfold cross;ring
  have hd : dot (T.pin i) (T.pin 0)=dot (T.pin 0) (T.pin i):=by unfold dot;ring
  rw [identity,Real.cos_sub,Real.sin_sub]
  rw [hd,hr,a.1,a.2,b.1,b.2] at h
  constructor <;> linarith only [h.1,h.2]

def σ : ℝ:=17*(cap:ℝ)-2*Real.pi
def lambda (g : I→ℝ) : I→ℝ:=Energy.Analytic.GapSimplex.coordinate cap σ g
def zeta (c : Certificate) (e : Pair) (k : I) : ℝ:=(delta e:ℝ)*cap-(anchor c e:ℝ)-(if hits e k then σ else 0)

theorem geometry (g : I→ℝ) (total : ∑i,g i=2*Real.pi) (within : ∀i,0≤g i ∧ g i≤cap) :
    (∀i,0≤lambda g i) ∧ (∑i,lambda g i)=1 ∧ ∀e : Pair,
    (angle g e∈Set.Icc ((window e).1:ℝ) (window e).2) ∧
      ∀c : Certificate,(∑k,lambda g k*zeta c e k)=angle g e-anchor c e:=by
  have positive : 0<σ:=by unfold σ cap;push_cast;linarith only [Real.pi_lt_d6]
  have one : (∑k,lambda g k)=1:=Energy.Analytic.GapSimplex.coordinate_sum cap _ σ g positive rfl total
  refine ⟨Energy.Analytic.GapSimplex.coordinate_nonneg cap σ g positive (fun k=>(within k).2),one,?_⟩
  intro e
  have slab:=Exact.Interval.GapAngleBox.segment_bounds_of_box_sum circle (2*Energy.Analytic.GapSimplex.piLower) (2*Energy.Analytic.GapSimplex.piUpper)
    g e.val.1.val e.val.2.val (fun k=>by simpa [circle,Exact.Interval.GapAngleBox.toClosedBox,Exact.Root.ClosedBox.ofRat] using within k)
    (by rw [total];push_cast;linarith only [Energy.Analytic.GapSimplex.pi_bounds.1])
    (by rw [total];push_cast;linarith only [Energy.Analytic.GapSimplex.pi_bounds.2])
  refine ⟨slab,?_⟩
  intro c
  have ct (e : Pair) : (Finset.univ.filter (hits e)).card=delta e:=by
    have all : ∀e : Pair,(Finset.univ.filter (hits e)).card=delta e:=by decide +kernel
    exact all e
  have diff (k : I) : (if hits e k then g k else 0)=(if hits e k then (cap:ℝ) else 0)-
      lambda g k*(if hits e k then σ else 0):=by
    by_cases h:hits e k
    · simpa only [h,ite_true,mul_comm,lambda] using Energy.Analytic.GapSimplex.gap_reconstruct cap σ g positive k
    · simp [h]
  have rate : (∑k : I,if hits e k then (cap:ℝ) else 0)=(delta e:ℝ)*cap:=by
    rw [←Finset.sum_filter];simp [ct,nsmul_eq_mul]
  change (∑k,lambda g k*((delta e:ℝ)*cap-(anchor c e:ℝ)-(if hits e k then σ else 0)))=
    (∑k : I,if hits e k then g k else 0)-(anchor c e:ℝ)
  simp_rw [mul_sub,diff]
  simp only [Finset.sum_sub_distrib,←Finset.sum_mul,one,one_mul,rate]
  ring

theorem zeta_mem (c : Certificate) (e : Pair) (k : I) : Contains (displacement c e k) (zeta c e k):=by
  have enc : Contains slack σ:=by
    unfold Contains slack σ
    push_cast;constructor <;> linarith only [Energy.Analytic.GapSimplex.pi_bounds.1,Energy.Analytic.GapSimplex.pi_bounds.2]
  unfold displacement zeta
  by_cases t:hits e k
  · simp only [t,ite_true,sub_eq_add_neg]
    have hmem := addBounds_contains (pointBounds_contains ((delta e:ℚ)*cap-anchor c e)) (negBounds_contains enc)
    push_cast at hmem
    simpa only [sub_eq_add_neg] using hmem
  · simp only [t,ite_false,sub_zero]
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,Rat.cast_zero,add_zero] using
      addBounds_contains (pointBounds_contains ((delta e:ℚ)*cap-anchor c e)) (pointBounds_contains 0)
end
end DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleCircle
