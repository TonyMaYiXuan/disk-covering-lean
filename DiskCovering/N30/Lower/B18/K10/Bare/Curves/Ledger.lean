module

public import DiskCovering.N30.Lower.B18.K10.Bare.Curves.Squares
public import DiskCovering.N30.Lower.B18.K10.Bare.Curves.Data

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveLedger
open Root (upperRadius upperRadiusQ)
open DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchurAngles Planar.Phases.B18Actual.PhaseBounds Four.B18Actual.FourPrice Four.B18Actual.FourCircle Four.B18Actual.FourAngle DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveLine
open scoped BigOperators

abbrev Flow:=Nat×Nat×Nat
def cost (fs : List Flow) (i j : Fin 18) : ℚ:=
  ((fs.map (fun (a,b,w)=>if a=i.val ∧ b=j.val then w else 0)).sum:ℚ)/1000000
def ref (g : List Nat) (i : Fin 18) : ℚ:=((g.take i.val).sum:ℚ)/1000000
def refTime (g : List Nat) (a : Chord) :=ref g (dst a.val)-ref g (src a.val)+wrap (src a.val) (dst a.val)
def tick (i : Int) : ℚ:=i/1000000
def arcLimit (M : Matrix) (i j : Fin 18) :=tick (val M i j)+(Lenses.B18Actual.LensWindows.seam i j:ℚ)
def weight (W : Chord→Nat) (a : Chord) : ℚ:=(W a:ℚ)/Planar.Phases.B18Actual.PhaseRods.unit

structure Plan where
  lines : Chord→Price
  flows : Fin 18→Fin 18→ℚ
  cash : ℚ
  coeff : Fin 18→ℚ
  threshold : ℚ

def plan (M : Matrix) (W : Chord→Nat) (g : List Nat) (beta flow : List Flow) : Plan:=
  let F:=Array.ofFn (fun a : Chord=>line (refTime g a) (tick (lower M a)) (tick (upper M a))
    (weight W a) (cost beta (src a.val) (dst a.val)))
  let p:=fun a : Chord=>F.getD a.val default
  let f:=cost flow
  let c:=(∑a,(p a).intercept)-(∑i : Fin 18,∑j : Fin 18,f i j*arcLimit M i j)
  let b:=fun i : Fin 18=>(∑a : Chord,(p a).slope*useGap a.val i)+
    ∑u : Fin 18,∑v : Fin 18,f u v*Lenses.B18Actual.LensWindows.use u v i
  let sorted:=(List.ofFn b).mergeSort (·≤·)
  ⟨p,f,c,b,sorted.getD 14 0⟩

def limit : ℚ:=69967/1000000
def approved (M : Matrix) (W : Chord→Nat) (g : List Nat) (beta flow : List Flow) :=
  let P:=plan M W g beta flow
  decide (∀a : Chord,accepts (refTime g a) (tick (lower M a)) (tick (upper M a))=true) &&
    Energy.Schur.Exact.HermitianSchur.check (DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveSquares.terms (fun a=>(P.lines a).square)) &&
    decide (upperRadiusQ^2<P.cash+P.threshold-limit*∑i,max (P.threshold-P.coeff i) 0)

noncomputable section
private theorem positive (l : List Flow) (i j : Fin 18):0≤cost l i j:=by
  unfold cost
  refine div_nonneg (List.sum_nonneg ?_) (by norm_num)
  intro x hx
  obtain ⟨⟨a,b,w⟩,_,rfl⟩ := List.mem_map.mp hx
  dsimp only
  split_ifs <;> positivity

private theorem arc_real (g : List Nat) (a : Chord) :
    (refTime g a:ℝ)=time (fun i=>(ref g i:ℝ)) a:=by simp [refTime,time,arc_gap]

private theorem approved_parts {M : Matrix} {W : Chord→Nat} {g : List Nat} {beta flow : List Flow}
    (h : approved M W g beta flow = true) :
    let P := plan M W g beta flow
    (∀ a : Chord, accepts (refTime g a) (tick (lower M a)) (tick (upper M a)) = true) ∧
    Energy.Schur.Exact.HermitianSchur.check (DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveSquares.terms (fun a => (P.lines a).square)) = true ∧
    upperRadiusQ^2 < P.cash + P.threshold - limit * ∑ i, max (P.threshold - P.coeff i) 0 := by
  unfold approved at h
  dsimp only
  generalize plan M W g beta flow = P at h ⊢
  obtain ⟨both, strict⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨lines, psd⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨of_decide_eq_true lines, psd, of_decide_eq_true strict⟩

theorem sound (M : Matrix) (W : Chord→Nat) (g : List Nat) (beta flow : List Flow)
    (accepted : approved M W g beta flow=true) (x : Fin 18→ℝ) (angles : valid x M)
    (lo : ∀i,0≤gaps x i) (hi : ∀i,gaps x i≤(limit:ℝ)) :
    upperRadius^2<∑a : Chord,(weight W a:ℝ)*energy 1 (time x a):=by
  let P:=plan M W g beta flow
  obtain ⟨acceptedLines,psd,strict⟩:=approved_parts accepted
  have paid (a : Chord):((P.lines a).intercept:ℝ)+((P.lines a).slope:ℝ)*time x a+
      ((P.lines a).square:ℝ)*(2*Real.pi*(time x a-time (fun i=>(ref g i:ℝ)) a))^2≤
      (weight W a:ℝ)*energy 1 (time x a):=by
    have domain:=Planar.Phases.B18Actual.PhaseBounds.window x M angles a
    obtain ⟨l,h⟩:=domain
    have closed:(tick (lower M a):ℝ)≤time x a ∧ time x a≤(tick (upper M a):ℝ):=by
      simp only [tick,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat]
      constructor <;> linarith only [l,h]
    have validLine:accepts (refTime g a) (tick (lower M a)) (tick (upper M a))=true:=
      acceptedLines a
    have individual:=DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveLine.lower validLine (show 0≤weight W a by unfold weight;positivity)
      (positive beta (src a.val) (dst a.val)) closed
    simpa only [P,plan,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,a.isLt,↓reduceDIte,Option.getD_some,arc_real] using individual
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>paid a)
  have curvature:=DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveSquares.phases (fun a=>(P.lines a).square) psd x (fun i=>(ref g i:ℝ))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at all
  have lin (a : Chord):((P.lines a).slope:ℝ)*time x a=
      ∑j : Fin 18,(((P.lines a).slope*useGap a.val j:ℚ):ℝ)*gaps x j:=by
    simp only [time,angle,Finset.mul_sum,Rat.cast_mul,mul_assoc]
  have slack (i j : Fin 18):(P.flows i j:ℝ)*(∑k,(Lenses.B18Actual.LensWindows.use i j k:ℝ)*gaps x k)≤
      ((P.flows i j*arcLimit M i j:ℚ):ℝ):=by
    rw [Lenses.B18Actual.LensWindows.arc]
    have rate:(0:ℝ)≤P.flows i j:=by exact_mod_cast positive flow i j
    have bound:=angles i j
    apply le_trans (mul_le_mul_of_nonneg_left (show x j-x i+Lenses.B18Actual.LensWindows.seam i j≤(arcLimit M i j:ℝ) by
      simp [arcLimit,tick];linarith only [bound]) rate)
    push_cast
    rfl
  have fees:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>slack i j))
  have sumRule : (P.cash:ℝ)+(∑k,(P.coeff k:ℝ)*gaps x k)≤
    (∑a : Chord,((P.lines a).intercept:ℝ)) + ∑a : Chord,((P.lines a).slope:ℝ)*time x a:=by
    simp_rw [lin]
    have hcash : P.cash = (∑ a : Chord, (P.lines a).intercept) - (∑ i : Fin 18, ∑ j : Fin 18, P.flows i j * arcLimit M i j) := rfl
    have hcoeff (k : Fin 18) : P.coeff k = (∑ a : Chord, (P.lines a).slope * useGap a.val k) + ∑ i : Fin 18, ∑ j : Fin 18, P.flows i j * Lenses.B18Actual.LensWindows.use i j k := rfl
    rw [hcash]
    simp_rw [hcoeff]
    push_cast
    simp only [add_mul,Finset.sum_mul,Finset.sum_add_distrib,mul_assoc]
    rw [Finset.sum_comm (f:=fun k a=>((P.lines a).slope:ℝ)*((useGap a.val k:ℝ)*gaps x k))]
    have commute (y : Fin 18→Fin 18→Fin 18→ℝ) :
        (∑k,∑i,∑j,y i j k)=(∑i,∑j,∑k,y i j k):=by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    rw [commute]
    simp only [Finset.mul_sum,Rat.cast_mul] at fees
    linarith only [fees]
  have threshold:=Energy.Simplex.CappedLinearBudget.threshold_upper (fun i=>-(P.coeff i:ℝ)) (gaps x)
    (limit:ℝ) (-(P.threshold:ℝ)) lo hi (total_gaps x)
  have fin:(upperRadiusQ:ℝ)^2<(P.cash:ℝ)+P.threshold-limit*∑i,max ((P.threshold:ℝ)-P.coeff i) 0:=by
    exact_mod_cast strict
  simp only [Energy.Simplex.CappedLinearBudget.linear,Energy.Simplex.CappedLinearBudget.thresholdUpper,neg_mul,Finset.sum_neg_distrib] at threshold
  simp_rw [show ∀i : Fin 18,-(P.coeff i:ℝ)- -(P.threshold:ℝ)=(P.threshold:ℝ)-P.coeff i by intro i;ring] at threshold
  change (upperRadiusQ:ℝ)^2<_
  linarith only [sumRule,all,curvature,threshold,fin]
end
end DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveLedger
