module

public import DiskCovering.N24.Lower.B15.Stride.PriceTerms

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.RadialCost
open DiskCovering.N24.Lower.B15.Stride.Cells
open scoped BigOperators

abbrev MatrixTable := Array (Array Int)
def get {n : ℕ} (A : MatrixTable) (i j : Fin n) := (A.getD i.val #[]).getD j.val 0
def materialize (c : Cell) (β : List ℕ) : MatrixTable :=
  let es:=edges c β
  Array.ofFn fun i : Port c=>Array.ofFn (gram es i)

theorem atMaterialized (c : Cell) (β : List ℕ) : get (n:=m c) (materialize c β)=gram (edges c β) := by
  funext i j;simp [get,materialize,Array.getD_eq_getD_getElem?,i.isLt,j.isLt]

def positive {n : ℕ} (A : Fin n→Fin n→Int) :=
  decide ((∀ i j,A i j=A j i) ∧ ∀ i,(∑ j,if i=j then 0 else |A i j|)≤A i i) ||
    DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt A

theorem gram_pos {n : ℕ} (A : Fin n→Fin n→Int) (ok : positive A=true) (v : Fin n→ℝ) :
    0≤quadraticQ A v := by
  rcases Bool.or_eq_true_iff.mp ok with dd|p
  · obtain ⟨sym,dom⟩:=of_decide_eq_true dd
    apply DiskCovering.Energy.Graph.RationalGramRemainder.real_dd_nonneg
    · intro i j;rw [sym i j]
    · intro i
      have d:=dom i
      exact_mod_cast d
  · exact DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt_sound _ p _

theorem symmetric {n : ℕ} (A : Fin n→Fin n→Int) (ok : positive A=true) : ∀ i j,A i j=A j i := by
  rcases Bool.or_eq_true_iff.mp ok with a|p
  · exact (of_decide_eq_true a).1
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp p).1

def seed (s : Array ℚ) (i : ℕ) := s.getD i 0
def derivative {n : ℕ} (A : Fin n→Fin n→Int) (s : Array ℚ) (i : Fin n) : ℚ :=
  2*(∑ j,(A i j:ℚ)*seed s j.val)/(matrixScale:ℚ)

structure Charge where
  slope : ℚ
  cut : ℚ
  pass : Bool
  radius : ℚ
  deriving Inhabited

def charge (h q : ℚ) : Charge :=
  if h < 0 then ⟨h,h*RadiusData.top-q*(78888/10^6),true,RadiusData.top⟩ else
    let p:=chosen h q
    ⟨h,h*px p-q*py p,decide (q*lowSlope p≤h ∧ (p.first=true ∨ h≤q*highSlope p)),px p⟩

theorem charge_eq (h q : ℚ) : (charge h q).slope=h ∧ (charge h q).cut=payment h q ∧
    (charge h q).pass=ticket h q := by by_cases z:h<0 <;> simp [charge,payment,ticket,z]

def costs (c : Cell) (A : MatrixTable) (s : Array ℚ) :=
  Array.ofFn (fun i : Port c=>charge (derivative (get A) s i) (price c i))

def seedBudget (n : ℕ) (credit : ℚ) (s : Array ℚ) (cs : Array Charge) :=
  let cost i := cs.getD i default
  decide ((∀ i : Fin n, (cost i.val).pass = true) ∧ 1 <
    (∑ i : Fin n, ((cost i.val).cut - (cost i.val).slope * seed s i.val / 2)) + credit)

def checkSeed (c : Cell) (β : List ℕ) (s : Array ℚ) (cs : Array Charge) :=
  seedBudget (m c) (credit c β) s cs

def stepSeed (c : Cell) (s : Array ℚ) (cs : Array Charge) :=
  Array.ofFn (fun i : Port c=>((⌊((seed s i.val+(cs.getD i.val default).radius)/2)*10^7⌋:Int):ℚ)/10^7)

def findSeed (c : Cell) (β : List ℕ) (A : MatrixTable) (fuel : ℕ) (s : Array ℚ) : Option (Array ℚ) :=
  match fuel with
  | 0=>none
  | k+1=>
    let cs:=costs c A s
    if checkSeed c β s cs then some s else findSeed c β A k (stepSeed c s cs)

@[noinline] def seedWith (c : Cell) (prices : Vector ℚ (m c)) (allowance : ℚ)
    (A : MatrixTable) (fuel : ℕ) (s : Array ℚ) : Option (Array ℚ) :=
  match fuel with
  | 0 => none
  | k + 1 =>
    let cs := Array.ofFn (fun i : Port c => charge (derivative (get A) s i) prices[i.val])
    if seedBudget (m c) allowance s cs then some s
    else seedWith c prices allowance A k (stepSeed c s cs)

theorem seedWith_eq (c : Cell) (β : List ℕ) (A : MatrixTable) (fuel : ℕ) (s : Array ℚ) :
    seedWith c (Vector.ofFn (price c)) (credit c β) A fuel s = findSeed c β A fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [seedWith, Vector.getElem_ofFn, findSeed, costs, checkSeed, ih]
    rfl

theorem seed_sound (c : Cell) (β : List ℕ) (A : MatrixTable) (k : ℕ) (s u : Array ℚ)
    (h : findSeed c β A k s=some u) : checkSeed c β u (costs c A u)=true := by
  induction k generalizing s with
  | zero => simp [findSeed] at h
  | succ k ih =>
    simp only [findSeed] at h
    split at h
    · rename_i yes;cases h;exact yes
    · exact ih _ h

def initial (c : Cell) := Array.replicate (m c) (33/10:ℚ)
def sampleTest (c : Cell) (β : List ℕ) :=
  let A:=materialize c β
  positive (get (n:=m c) A) && (findSeed c β A 23 (initial c)).isSome

noncomputable section

private theorem expand {n : ℕ} (A : Fin n→Fin n→Int) (v s : Fin n→ℝ)
    (sym : ∀ i j,A i j=A j i) :
    quadraticQ A (fun i=>v i-s i)=quadraticQ A v-
      2*∑ i,(∑ j,(A i j:ℝ)*s j)*v i+∑ i,(∑ j,(A i j:ℝ)*s j)*s i := by
  have swap : (∑ i,∑ j,(A i j:ℝ)*s i*v j)=(∑ i,∑ j,(A i j:ℝ)*s j*v i) := by
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;rw [sym j i]
  have pair (i j) : (A i j:ℝ)*(v i-s i)*(v j-s j)=
      (A i j:ℝ)*v i*v j-(A i j:ℝ)*s i*v j-(A i j:ℝ)*s j*v i+(A i j:ℝ)*s j*s i := by ring
  simp only [quadraticQ,pair,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_mul,swap]
  ring

theorem tangent (c : Cell) (β : List ℕ) (s : Array ℚ) (v : Port c→ℝ)
    (ok : positive (gram (edges c β))=true) :
    let h:=derivative (gram (edges c β)) s
    (∑ i,(h i:ℝ)*v i)-(∑ i,(h i:ℝ)*seed s i.val/2)≤quadratic c β v := by
  let A:=gram (edges c β)
  let σ (i : Port c):ℝ:=seed s i.val
  have ps:=gram_pos A ok (fun i=>v i-σ i)
  rw [expand A v σ (symmetric A ok),quadratic_gram] at ps
  let h (i : Port c):ℝ:=derivative A s i
  have bind (i : Port c) : (matrixScale:ℝ)*h i=2*∑ j,(A i j:ℝ)*σ j := by
    dsimp [h,derivative,σ];push_cast;field_simp [matrixScale,DiskCovering.N24.Lower.B15.Circle.massScale,cosUnit]
  have eq (u : Port c→ℝ) : (matrixScale:ℝ)*(∑ i,h i*u i)=2*∑ i,(∑ j,(A i j:ℝ)*σ j)*u i := by
    simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;rw [←mul_assoc,bind];ring
  have pos : (0:ℝ)<matrixScale:=by norm_num [matrixScale,DiskCovering.N24.Lower.B15.Circle.massScale,cosUnit]
  change (∑ i,h i*v i)-(∑ i,h i*σ i/2)≤_
  rw [←Finset.sum_div]
  apply (mul_le_mul_iff_right₀ pos).mp
  nlinarith only [ps,eq v,eq σ]

theorem checked_sample (c : Cell) (β : List ℕ) (ok : sampleTest c β=true) (r a : Port c→ℝ)
    (bins : ∀ i,∃ k : Bin,(floorR k:ℝ)≤r i ∧ a i≤(shareHi k:ℝ)) (top : ∀ i,r i≤(RadiusData.top:ℝ)) :
    1<quadratic c β r-(∑ i,(price c i:ℝ)*a i)+(credit c β:ℝ) := by
  let A:=materialize c β
  obtain ⟨pos,found⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨s,chosen⟩:=Option.isSome_iff_exists.mp found
  have fees:=seed_sound c β A 23 (initial c) s chosen
  obtain ⟨all,score⟩:=of_decide_eq_true fees
  let h:=derivative (gram (edges c β)) s
  have eval (i : Port c) : (costs c A s).getD i.val default=charge (h i) (price c i) := by
    simp [costs,A,h,atMaterialized,Array.getD_eq_getD_getElem?,i.isLt]
  have each (i : Port c) : (payment (h i) (price c i):ℝ)≤(h i:ℝ)*r i-(price c i:ℝ)*a i := by
    obtain ⟨k,lo,hi⟩:=bins i
    apply paid _ _ ((prices_nonneg c).2.2 i) _ k lo hi (top i)
    rw [←(charge_eq _ _).2.2,←eval];exact all i
  have paidSum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  have score' : 1 < (∑ i : Port c, (payment (h i) (price c i) - h i * seed s i.val / 2))+credit c β := by
    simpa only [eval,fun i=>(charge_eq (h i) (price c i)).1,fun i=>(charge_eq (h i) (price c i)).2.1] using score
  have real : (1:ℝ)<(∑ i : Port c, ((payment (h i) (price c i) : ℝ) - (h i : ℝ) * seed s i.val / 2))+(credit c β:ℝ) :=
    by exact_mod_cast score'
  have t:=tangent c β s r (atMaterialized c β ▸ pos)
  change (∑ i, (h i : ℝ) * r i) - (∑ i, (h i : ℝ) * seed s i.val / 2) ≤ quadratic c β r at t
  simp only [Finset.sum_sub_distrib] at real paidSum
  linarith only [real,paidSum,t]

end
end DiskCovering.N24.Lower.B15.Stride.RadialCost
