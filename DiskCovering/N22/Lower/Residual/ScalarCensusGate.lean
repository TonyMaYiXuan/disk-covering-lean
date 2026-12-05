module

public import DiskCovering.N22.Lower.Residual.D2D4Scalar
meta import DiskCovering.N22.Lower.Residual.D2D4Scalar
meta import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacity
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityAlgebra
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityMarkedPointCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityMarkedTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityProfile
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityRadial
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityRadialTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityTangent
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.N22.Lower.Residual.D2D4Lines
meta import DiskCovering.N22.Lower.Residual.IncidentOwnerBound
meta import DiskCovering.N22.Lower.Residual.MarkedLines
meta import DiskCovering.N22.Lower.Residual.MarkedPointCertificate
meta import DiskCovering.N22.Lower.Residual.MarkedRepeated
meta import DiskCovering.N22.Lower.Residual.ScalarBudget
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate

@[expose] public section

/-! Exact multiplicity and incident-owner scalar census.  The finite inputs
are complete positive compositions of k into K physical owner fibers,
together with the two actual incident-owner indices.  This checker does
not enumerate positions of edges and does not assume repeated edges are
consecutive.  The three remaining D4 radial roles are named explicitly. -/

namespace DiskCovering.N22.Residual.ScalarCensusGate

open scoped BigOperators
open CapacityKind

def gmark (p : ℚ) : ℚ := MarkedRepeated.zeroCap+p*(29267/1000000)

def d2price {K : ℕ} (m : Fin K → ℕ) (j : Fin K) : ℚ := if m j=2 then 4 else 3
def d2kind {K : ℕ} (m : Fin K → ℕ) (j i : Fin K) : CapacityKind :=
  if i=j then if m j=2 then .markedDouble else .markedRepeated
  else if m i=1 then .single else .repeated
def d2intercept {K : ℕ} (m : Fin K → ℕ) (j i : Fin K) : ℚ :=
  if m j=2 then
    if i=j then 58237819/200000000
    else if m i=1 then 444318949/1000000000 else 505542981/1000000000
  else
    if i=j then gmark 3
    else if m i=1 then 363876137/1000000000 else 42550771/100000000

def d2check (K : ℕ) : Bool := decide
  (∀ (m : Fin K → Fin 5) (j : Fin K),
    (∀ i,1≤(m i).val) → (∑ i,(m i).val)=9 → 2≤(m j).val →
    (∑ i,d2intercept (fun i => (m i).val) j i)-
      d2price (fun i => (m i).val) j*(1-((13-K : ℕ) : ℚ)*ScalarPointCertificate.rationalCap)<1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem d2six_checked : d2check 6 = true := by native_decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem d2seven_checked : d2check 7 = true := by native_decide

theorem d2line {K : ℕ} (m : Fin K → ℕ) (j i : Fin K) :
    CapacityLine (d2kind m j i) (d2price m j : ℝ) (d2intercept m j i : ℝ) := by
  by_cases hmj : m j=2
  · by_cases hij : i=j
    · simpa [d2kind,d2price,d2intercept,hmj,hij] using D2D4Lines.d2_p4_M
    · by_cases hmi : m i=1
      · simpa [d2kind,d2price,d2intercept,hmj,hij,hmi] using D2D4Lines.d2_p4_F
      · simpa [d2kind,d2price,d2intercept,hmj,hij,hmi] using D2D4Lines.d2_p4_G
  · by_cases hij : i=j
    · simpa [d2kind,d2price,d2intercept,gmark,hmj,hij] using MarkedRepeated.line 3 (by norm_num)
    · by_cases hmi : m i=1
      · simpa [d2kind,d2price,d2intercept,hmj,hij,hmi] using D2D4Lines.d2_p3_F
      · simpa [d2kind,d2price,d2intercept,hmj,hij,hmi] using D2D4Lines.d2_p3_G

theorem d2budget {K : ℕ} (hK : K=6 ∨ K=7) (m : Fin K → ℕ) (j : Fin K)
    (hpositive : ∀ i,1≤m i) (hsum : (∑ i,m i)=9) (hbound : ∀ i,m i<5)
    (hj : 2≤m j) :
    (∑ i,(d2intercept m j i : ℝ))-(d2price m j : ℝ)*
      (1-((13-K : ℕ) : ℝ)*arcCap)<1 := by
  let mf : Fin K → Fin 5 := fun i => ⟨m i,hbound i⟩
  have hcheck : d2check K=true := by
    rcases hK with rfl | rfl
    · exact d2six_checked
    · exact d2seven_checked
  unfold d2check at hcheck
  have hq := (of_decide_eq_true hcheck) mf j hpositive hsum hj
  have hr : (∑ i,(d2intercept m j i : ℝ))-(d2price m j : ℝ)*
      (1-((13-K : ℕ) : ℝ)*(ScalarPointCertificate.rationalCap : ℝ))<1 := by
    exact_mod_cast hq
  simpa [ScalarPointCertificate.rationalCap,arcCap] using hr

def d4radial {K : ℕ} (m : Fin K → ℕ) (l r : Fin K) : Prop :=
  (K=7 ∧ (l=r ∨ m l=2 ∨ m r=2)) ∨ (K=6 ∧ l≠r ∧ m l=2 ∧ m r=2)
instance {K : ℕ} (m : Fin K → ℕ) (l r : Fin K) : Decidable (d4radial m l r) := by
  unfold d4radial
  infer_instance

def d4price {K : ℕ} (l r : Fin K) : ℚ := if l=r then 1 else 3/2
def d4kind {K : ℕ} (m : Fin K → ℕ) (l r i : Fin K) : CapacityKind :=
  if m i=1 then if i=l ∨ i=r then .markedSingle else .single
  else if l=r ∧ i=l ∧ m i=2 then .markedDouble
  else if i=l ∨ i=r then .markedRepeated else .repeated

def d4row (same : Bool) : CapacityKind → ℚ
  | .single => if same then 105209779/500000000 else 246222733/1000000000
  | .repeated => if same then 274680831/1000000000 else 154685167/500000000
  | .markedSingle => if same then 0 else 70749869/500000000
  | .markedDouble => if same then 217728231/1000000000 else 0
  | .markedRepeated => gmark (if same then 1 else 3/2)

def d4intercept {K : ℕ} (m : Fin K → ℕ) (l r i : Fin K) : ℚ :=
  d4row (decide (l=r)) (d4kind m l r i)

def d4check (K : ℕ) : Bool := decide
  (∀ (m : Fin K → Fin 4) (l r : Fin K),
    (∀ i,1≤(m i).val) → (∑ i,(m i).val)=8 →
    (l=r → 2≤(m l).val) → ¬d4radial (fun i => (m i).val) l r →
    (∑ i,d4intercept (fun i => (m i).val) l r i)-
      d4price l r*(1-((14-K : ℕ) : ℚ)*ScalarPointCertificate.rationalCap)<1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem d4six_checked : d4check 6=true := by native_decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem d4seven_checked : d4check 7=true := by native_decide

theorem d4line {K : ℕ} (m : Fin K → ℕ) (l r i : Fin K)
    (hsame : l=r → 2≤m l) :
    CapacityLine (d4kind m l r i) (d4price l r : ℝ) (d4intercept m l r i : ℝ) := by
  by_cases hlr : l=r
  · have hml := hsame hlr
    by_cases hmi : m i=1
    · have hil : i≠l := by intro he; subst i; omega
      have hir : i≠r := by simpa [hlr] using hil
      simpa [d4kind,d4price,d4intercept,d4row,hlr,hmi,hil,hir] using D2D4Lines.d4_p1_F
    · by_cases hil : i=l
      · subst i
        subst l
        by_cases hmi2 : m r=2
        · simpa [d4kind,d4price,d4intercept,d4row,hmi,hmi2] using D2D4Lines.d4_p1_M
        · simpa [d4kind,d4price,d4intercept,d4row,gmark,hmi,hmi2] using
            MarkedRepeated.line 1 (by norm_num)
      · have hir : i≠r := by simpa [hlr] using hil
        simpa [d4kind,d4price,d4intercept,d4row,hlr,hmi,hil,hir] using D2D4Lines.d4_p1_G
  · by_cases hmi : m i=1
    · by_cases hin : i=l ∨ i=r
      · simpa [d4kind,d4price,d4intercept,d4row,hlr,hmi,hin] using D2D4Lines.d4_p15_J
      · simpa [d4kind,d4price,d4intercept,d4row,hlr,hmi,hin] using D2D4Lines.d4_p15_F
    · by_cases hin : i=l ∨ i=r
      · simpa [d4kind,d4price,d4intercept,d4row,gmark,hlr,hmi,hin] using
          MarkedRepeated.line (3/2) (by norm_num)
      · simpa [d4kind,d4price,d4intercept,d4row,hlr,hmi,hin] using D2D4Lines.d4_p15_G

theorem d4budget {K : ℕ} (hK : K=6 ∨ K=7) (m : Fin K → ℕ) (l r : Fin K)
    (hpositive : ∀ i,1≤m i) (hsum : (∑ i,m i)=8) (hbound : ∀ i,m i<4)
    (hsame : l=r → 2≤m l) (hscalar : ¬d4radial m l r) :
    (∑ i,(d4intercept m l r i : ℝ))-(d4price l r : ℝ)*
      (1-((14-K : ℕ) : ℝ)*arcCap)<1 := by
  let mf : Fin K → Fin 4 := fun i => ⟨m i,hbound i⟩
  have hcheck : d4check K=true := by
    rcases hK with rfl | rfl
    · exact d4six_checked
    · exact d4seven_checked
  unfold d4check at hcheck
  have hq := (of_decide_eq_true hcheck) mf l r hpositive hsum hsame hscalar
  have hr : (∑ i,(d4intercept m l r i : ℝ))-(d4price l r : ℝ)*
      (1-((14-K : ℕ) : ℝ)*(ScalarPointCertificate.rationalCap : ℝ))<1 := by
    exact_mod_cast hq
  simpa [ScalarPointCertificate.rationalCap,arcCap] using hr

end DiskCovering.N22.Residual.ScalarCensusGate
