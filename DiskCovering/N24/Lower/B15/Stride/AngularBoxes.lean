module

public import DiskCovering.N24.Lower.B15.Stride.AngularData
public import DiskCovering.N24.Lower.B15.Stride.Coefficients
public import DiskCovering.N24.Lower.B15.Stride.Polar
public import DiskCovering.Exact.Interval.RationalTrig50
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
meta import DiskCovering.N24.Lower.B15.Stride.AngularData
meta import DiskCovering.N24.Lower.B15.Stride.Coefficients
meta import DiskCovering.N24.Lower.B15.Stride.Polar

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.Angular
open DiskCovering.Exact.Interval DiskCovering.N24.Lower.B15.Stride.RadialCost
open scoped BigOperators
def unit : ℚ:=10^23
def part (i j : ℕ) := Data.words.getD (6*i+j) 0
def arg (i : ℕ) := (part i 0:ℚ)/(part i 1:ℚ)
def pairBox (i j : ℕ) : Bounds := ⟨(part i j:ℚ)/unit,(part i (j+1):ℚ)/unit⟩
def idx (u : ℚ) := ((List.range 123).find? (fun i=>arg i=u)).getD 0
def cosine (u : ℚ) : Bounds := if u=0 then pointBounds 1 else if u=1 then pointBounds (-1) else pairBox (idx u) 2
def sine (u : ℚ) : Bounds := if u=0 ∨ u=1 then pointBounds 0 else pairBox (idx u) 4
def bot (t : Template) := t.knots.getD 0 0
def top (t : Template) := t.knots.back?.getD 0
def origin (t : Template) := bot t+top t
def size (t : Template) := top t-bot t
def middle (t : Template) (i : ℕ) := 2*t.knots.getD i 0-origin t
def piBox : Bounds := ⟨314159265358979323846/10^20,314159265358979323847/10^20⟩
def derivativeBox (u : ℚ) (k : ℕ) := match k%4 with
  | 0=>cosine u | 1=>negBounds (sine u) | 2=>negBounds (cosine u) | _=>sine u
def coefBox (t : Template) (k : ℕ) :=
  scaleBounds (mulBounds (derivativeBox (origin t) k) (nonnegativePowBounds piBox k))
    (1/((k.factorial:ℚ)*(t.degree.choose k:ℚ)))
def remainder (t : Template) := (piBox.hi*size t)^(t.degree+1)/((t.degree+1).factorial:ℚ)
def elem (t : Template) (v : List ℕ) (k : ℕ) : ℚ :=
  ((List.sublistsLen k (v.map (middle t))).map List.prod).sum
def term (t : Template) (v : List ℕ) (k : ℕ) := (scaleBounds (coefBox t k) (elem t v k)).hi
def test (t : Template) (v : List ℕ) :=
  decide (((List.range (t.degree+1)).map (term t v)).sum+remainder t≤t.upper v)
private theorem midpoints : ∀ i : Fin 123,
    DiskCovering.Exact.Interval.RationalTrig50.checkCosPi (arg i.val) (pairBox i 2)=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkSinPi (arg i.val) (pairBox i 4)=true := by native_decide
theorem ranges : ∀ (c : Cell) (p : Pair),
    let t:=template c p
    t.degree≤6 ∧ 0≤size t ∧ idx (origin t)<123 ∧ arg (idx (origin t))=origin t ∧
      ∀ h : Fin (DiskCovering.N24.Lower.B15.Stride.Cells.m c),|middle t (classOf c p h.val)|≤size t := by native_decide
set_option maxRecDepth 16000 in
theorem accepted : allChecked test=true := by native_decide

noncomputable section
private theorem elem_esymm (t : Template) (v : List ℕ) (k : ℕ) :
    elem t v k=((v.map (middle t):List ℚ):Multiset ℚ).esymm k := by
  simp only [elem,Multiset.esymm,Multiset.powersetCard_coe,Multiset.map_coe,
    Multiset.sum_coe,List.map_map,Function.comp_def,Multiset.prod_coe]

private theorem pi_mem : Contains piBox Real.pi := by
  constructor <;> norm_num [piBox] <;> first | linarith only [Real.pi_gt_d20] | linarith only [Real.pi_lt_d20]

private theorem trig {u : ℚ} (lt : idx u<123) (eq : arg (idx u)=u) :
    Contains (cosine u) (Real.cos (Real.pi*(u:ℝ))) ∧ Contains (sine u) (Real.sin (Real.pi*(u:ℝ))) := by
  by_cases z:u=0
  · subst u;simp [cosine,sine,Contains,pointBounds]
  by_cases o:u=1
  · subst u;simp [cosine,sine,Contains,pointBounds]
  obtain ⟨c,s⟩:=midpoints ⟨_,lt⟩
  change DiskCovering.Exact.Interval.RationalTrig50.checkCosPi (arg (idx u)) (pairBox (idx u) 2)=true at c
  change DiskCovering.Exact.Interval.RationalTrig50.checkSinPi (arg (idx u)) (pairBox (idx u) 4)=true at s
  rw [eq] at c s
  exact ⟨by simpa [cosine,z,o] using DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound c,
    by simpa [sine,z,o] using DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound s⟩

private theorem derivative_mem {u : ℚ} (lt : idx u<123) (eq:arg (idx u)=u) (k : ℕ) (small : k≤6) :
    Contains (derivativeBox u k) (iteratedDeriv k Real.cos (Real.pi*(u:ℝ))) := by
  obtain ⟨co,si⟩:=trig lt eq
  interval_cases k <;> norm_num [derivativeBox,iteratedDeriv_succ,Real.deriv_cos,Real.deriv_sin,deriv_neg]
    <;> first | exact co | exact si | exact negBounds_contains co | exact negBounds_contains si

private theorem coef_mem (c : Cell) (p : Pair) (k : ℕ) (small : k≤(template c p).degree) :
    let t:=template c p
    Contains (coefBox t k) ((DiskCovering.N24.Lower.B15.Stride.Polar.coefficient (Real.pi*(origin t:ℝ)) k)/
      (t.degree.choose k:ℝ)*Real.pi^k) := by
  let t:=template c p
  obtain ⟨degree,_,lt,eq,_⟩:=ranges c p
  have q:=mulBounds_contains (derivative_mem lt eq k (small.trans degree))
    (nonnegativePowBounds_contains (by norm_num [piBox] : 0≤piBox.lo) pi_mem k)
  have S:=scaleBounds_contains q (1/((k.factorial:ℚ)*(t.degree.choose k:ℚ)))
  have n0 : (k.factorial:ℝ)≠0 := by positivity
  have c0 : (t.degree.choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos small).ne'
  change Contains (coefBox t k) (DiskCovering.N24.Lower.B15.Stride.Polar.coefficient (Real.pi * (origin t : ℝ)) k /
    (t.degree.choose k : ℝ) * Real.pi ^ k)
  unfold DiskCovering.N24.Lower.B15.Stride.Polar.coefficient
  convert S using 1
  · rfl
  · change _ = iteratedDeriv k Real.cos (Real.pi * (origin t : ℝ)) * Real.pi ^ k *
      ((1 / ((k.factorial : ℚ) * (t.degree.choose k : ℚ)) : ℚ) : ℝ)
    push_cast
    field_simp [n0,c0]

private theorem coe_range (n : ℕ) : ((List.finRange n:List (Fin n)):Multiset (Fin n))=Finset.univ.val := by
  rw [←List.toFinset_finRange n,List.toFinset_val]
  simp [List.dedup_eq_self.mpr (List.nodup_finRange n)]

private theorem elementary_cast {d m : ℕ} (v : Fin m→ℚ) (s : Fin d→Fin m) (k : ℕ) :
    let data:=((List.ofFn (fun i=>v (s i)):List ℚ):Multiset ℚ)
    DiskCovering.N24.Lower.B15.Stride.Polar.elementary k (fun j=>Real.pi*(v j:ℝ)) s=Real.pi^k*(data.esymm k:ℝ) := by
  let f:=fun i : Fin d=>v (s i)
  have values : ((List.ofFn f:List ℚ):Multiset ℚ)=Finset.univ.val.map f := by
    rw [←coe_range,Multiset.map_coe]
    apply congrArg (fun a : List ℚ=>(a:Multiset ℚ))
    simp only [List.finRange,List.map_ofFn]
    rfl
  change DiskCovering.N24.Lower.B15.Stride.Polar.elementary k (fun j => Real.pi * (v j : ℝ)) s =
    Real.pi ^ k * ((((List.ofFn f : List ℚ) : Multiset ℚ).esymm k) : ℝ)
  rw [values,Finset.esymm_map_val]
  push_cast
  unfold DiskCovering.N24.Lower.B15.Stride.Polar.elementary
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro S hS
  have card:=(Finset.mem_powersetCard.mp hS).2
  simp [DiskCovering.N24.Lower.B15.Stride.Polar.monomial,Finset.prod_mul_distrib,card,f]

private theorem cast_range (n : ℕ) (f : ℕ→ℚ) :
    ((((List.range n).map f).sum:ℚ):ℝ)=∑ k∈Finset.range n,(f k:ℝ) := by
  induction n with
  | zero=>simp
  | succ n ih=>simp [List.range_succ,Finset.sum_range_succ,ih]

theorem sample_bound (c : Cell) (p : Pair) (s : Fin (DiskCovering.N24.Lower.B15.Stride.Cells.degree c)→Fin (DiskCovering.N24.Lower.B15.Stride.Cells.m c)) :
    let t:=template c p
    let v:=fun i : Fin (DiskCovering.N24.Lower.B15.Stride.Cells.m c)=>Real.pi*(middle t (classOf c p i.val):ℝ)
    DiskCovering.N24.Lower.B15.Stride.Polar.polarized (Real.pi*(origin t:ℝ)) v s+(Real.pi*(size t:ℝ))^(DiskCovering.N24.Lower.B15.Stride.Cells.degree c+1)/
      ((DiskCovering.N24.Lower.B15.Stride.Cells.degree c+1).factorial:ℝ) ≤ (co c (List.ofFn (fun i=>(s i).val)) p:ℝ) := by
  let t:=template c p
  let beta:=List.ofFn (fun i=>(s i).val)
  let codes:=beta.map (classOf c p)
  let canon:=sorted codes
  have ds : t.degree=DiskCovering.N24.Lower.B15.Stride.Cells.degree c:=(of_decide_eq_true (all_bound c p)).2.1
  have bound:=applied accepted c p beta (by simp [beta]) (by intro j hj;obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hj;exact (s k).isLt)
  have cert:=of_decide_eq_true bound
  have perm:canon.Perm codes:=List.mergeSort_perm codes _
  have rankeq : t.upper canon=t.upper codes := by simp only [RadialCost.Template.upper,rank,sorted_perm_eq perm]
  have cmp : (((List.range (t.degree+1)).map (term t canon)).sum:ℝ)+(remainder t:ℝ)≤(t.upper codes:ℝ) := by
    rw [←rankeq];exact_mod_cast cert
  have coeff (k : ℕ) (hk : k≤t.degree) :
      DiskCovering.N24.Lower.B15.Stride.Polar.coefficient (Real.pi*(origin t:ℝ)) k/((DiskCovering.N24.Lower.B15.Stride.Cells.degree c).choose k:ℝ)*
       DiskCovering.N24.Lower.B15.Stride.Polar.elementary k (fun i : Fin (DiskCovering.N24.Lower.B15.Stride.Cells.m c)=>Real.pi*(middle t (classOf c p i.val):ℝ)) s
       ≤ (term t canon k:ℝ) := by
    have eq : elem t canon k=((List.ofFn (fun i=>middle t (classOf c p (s i).val)):List ℚ):Multiset ℚ).esymm k := by
      rw [elem_esymm]
      have h:=Multiset.coe_eq_coe.mpr (perm.map (middle t))
      rw [h]
      simp only [codes,beta,List.map_ofFn]
      rfl
    rw [elementary_cast,←eq,←mul_assoc,←ds]
    exact (scaleBounds_contains (coef_mem c p k hk) (elem t canon k)).2
  have sum := Finset.sum_le_sum (s:=Finset.range (t.degree+1)) (fun k hk=>coeff k (by have :=Finset.mem_range.mp hk;omega))
  have rem : (Real.pi*(size t:ℝ))^(DiskCovering.N24.Lower.B15.Stride.Cells.degree c+1)/((DiskCovering.N24.Lower.B15.Stride.Cells.degree c+1).factorial:ℝ)≤(remainder t:ℝ) := by
    have nn : (0:ℝ)≤size t:=by exact_mod_cast (ranges c p).2.1
    rw [←ds];unfold remainder;push_cast
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le nn)
      (mul_le_mul_of_nonneg_right pi_mem.2 nn) _) (by positivity)
  apply (add_le_add _ rem).trans cmp
  rw [cast_range]
  simpa only [DiskCovering.N24.Lower.B15.Stride.Polar.polarized,ds] using sum

end
end DiskCovering.N24.Lower.B15.Stride.Angular
