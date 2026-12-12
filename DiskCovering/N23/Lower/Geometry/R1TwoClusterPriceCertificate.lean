module

public import DiskCovering.N23.Lower.Geometry.EarPriceCertificate

@[expose] public section

/-! Two prescribed E tangents for two actual groups of four charges.
The anchors are forced by the two resource thresholds at cluster span
13/25. This supplier requires the resources explicitly; an actual fan
consumer must establish the partition and both cardinalities.
-/
namespace DiskCovering.N23.Lower.Geometry.R1TwoClusterPriceCertificate
open Root (U gapCap)

open Energy.SupportCapacity
open scoped BigOperators

def etaQ : ℚ := 23/100
def clusterSpan : ℚ := 13/25
def totalResource : ℚ := 1-6*gapCap
def outsideResource : ℚ := 1-clusterSpan-2*gapCap
def innerAnchor : ℚ := (totalResource-outsideResource)/4
def outerAnchor : ℚ := outsideResource/4
def limit : ℚ := 9991/10000

structure Certificate where
  inner : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  outer : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate
  deriving DecidableEq, Repr

def slope (r : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate) : ℚ :=
  (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope r).lo

def intercept (r : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate) : ℚ :=
  r.value-r.eta*r.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError r).hi+
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope r).hi*r.anchor

def budget (d : Certificate) : ℚ :=
  4*intercept d.inner+4*intercept d.outer-slope d.inner*totalResource-
    (slope d.outer-slope d.inner)*outsideResource+2*etaQ

def Facts (d : Certificate) : Prop :=
  d.inner.kind=.E ∧ d.outer.kind=.E ∧
  d.inner.eta=etaQ ∧ d.outer.eta=etaQ ∧
  d.inner.anchor=innerAnchor ∧ d.outer.anchor=outerAnchor ∧
  0≤slope d.inner ∧ slope d.inner≤slope d.outer ∧ budget d≤limit

instance (d : Certificate) : Decidable (Facts d) := by
  unfold Facts
  infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.inner && DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.outer && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.inner=true ∧
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check d.outer=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1,h.1.2,of_decide_eq_true h.2⟩

noncomputable section

theorem row_line {r : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate}
    (h : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check r=true) {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope r.kind U r.eta a≤(intercept r : ℝ)-(slope r : ℝ)*a := by
  simpa only [intercept,slope,Rat.cast_add,Rat.cast_sub,Rat.cast_mul] using
    DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope h ha

theorem inner_line {d : Certificate} (h : check d=true)
    {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (etaQ : ℝ) a≤
      (intercept d.inner : ℝ)-(slope d.inner : ℝ)*a := by
  obtain ⟨hi,_,hki,_,hηi,_⟩:=check_parts h
  have hh:=row_line hi ha
  simpa only [hki,hηi] using hh

theorem outer_line {d : Certificate} (h : check d=true)
    {a : ℝ} (ha : a∈physicalDomain U) :
    pricedEnvelope .E U (etaQ : ℝ) a≤
      (intercept d.outer : ℝ)-(slope d.outer : ℝ)*a := by
  obtain ⟨_,ho,_,hko,_,hηo,_⟩:=check_parts h
  have hh:=row_line ho ha
  simpa only [hko,hηo] using hh

private theorem sum_line {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {a v : ι→ℝ} {I p : ℝ} (hv : ∀i∈s,v i≤I-p*a i) :
    (∑i∈s,v i)≤(s.card : ℝ)*I-p*(∑i∈s,a i) := by
  calc
    _≤∑i∈s,(I-p*a i) := Finset.sum_le_sum hv
    _=_ := by simp only [Finset.sum_sub_distrib,Finset.sum_const,
      nsmul_eq_mul,Finset.mul_sum]

/-- The inner slope prices the total selected resource. The difference
of the two slopes prices only the outside resource. Hence neither arc
resource is charged twice, and the sign gate on their difference is
essential. No disjointness premise is needed for this analytic theorem;
the actual geometric consumer retains its own genuine partition.
-/
theorem finset_envelope_bound {d : Certificate} (h : check d=true)
    {ι : Type*} [DecidableEq ι] (I O : Finset ι)
    (hI : I.card=4) (hO : O.card=4) {a : ι→ℝ}
    (ha : ∀i∈I∪O,a i∈physicalDomain U)
    (hresource : (totalResource : ℝ)≤(∑i∈I,a i)+(∑i∈O,a i))
    (hout : (outsideResource : ℝ)≤∑i∈O,a i) :
    (∑i∈I,pricedEnvelope .E U (etaQ : ℝ) (a i))+
      (∑i∈O,pricedEnvelope .E U (etaQ : ℝ) (a i))+2*(etaQ : ℝ)≤(limit : ℝ) := by
  have hin:=sum_line I (fun i hi=>inner_line h
    (ha i (Finset.mem_union.mpr (Or.inl hi))))
  have hou:=sum_line O (fun i ho=>outer_line h
    (ha i (Finset.mem_union.mpr (Or.inr ho))))
  rw [hI,Nat.cast_ofNat] at hin
  rw [hO,Nat.cast_ofNat] at hou
  obtain ⟨_,_,_,_,_,_,hs0,hso,hbudget⟩:=(check_parts h).2.2
  have hsR0 : (0 : ℝ)≤(slope d.inner : ℝ) := by exact_mod_cast hs0
  have hsRO : (slope d.inner : ℝ)≤(slope d.outer : ℝ) := by exact_mod_cast hso
  have ht:=mul_le_mul_of_nonneg_left hresource hsR0
  have ho:=mul_le_mul_of_nonneg_left hout (sub_nonneg.mpr hsRO)
  have hb : (budget d : ℝ)≤(limit : ℝ) := by exact_mod_cast hbudget
  simp only [budget,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] at hb
  nlinarith only [hin,hou,ht,ho,hb]

/-- Original phases can be retained through the same two actual groups.
Every E term is charged its own phase once; the only aggregate premise
is the original eight-face phase bound.
-/
theorem finset_capacity_bound {d : Certificate} (h : check d=true)
    {ι : Type*} [DecidableEq ι] (I O : Finset ι)
    (hI : I.card=4) (hO : O.card=4) {a u : ι→ℝ}
    (ha : ∀i∈I∪O,a i∈physicalDomain U)
    (hu : ∀i∈I∪O,u i∈Set.Icc (0 : ℝ) (1/2))
    (hresource : (totalResource : ℝ)≤(∑i∈I,a i)+(∑i∈O,a i))
    (hout : (outsideResource : ℝ)≤∑i∈O,a i)
    (hphase : (∑i∈I,u i)+(∑i∈O,u i)≤2) :
    (∑i∈I,E U (a i) (u i))+(∑i∈O,E U (a i) (u i))≤(limit : ℝ) := by
  have hη : (etaQ : ℝ)∈Set.Icc (0 : ℝ) (3/10) := by norm_num [etaQ]
  have hp : ∀i∈I∪O,E U (a i) (u i)-(etaQ : ℝ)*u i≤
      pricedEnvelope .E U (etaQ : ℝ) (a i) := by
    intro i hi
    exact DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E (ha i hi) hη (hu i hi)
  have hi:=Finset.sum_le_sum (fun i hi=>hp i (Finset.mem_union.mpr (Or.inl hi)))
  have ho:=Finset.sum_le_sum (fun i ho=>hp i (Finset.mem_union.mpr (Or.inr ho)))
  have hi' : (∑i∈I,E U (a i) (u i))-(etaQ : ℝ)*(∑i∈I,u i)≤
      ∑i∈I,pricedEnvelope .E U (etaQ : ℝ) (a i) := by
    simpa only [Finset.sum_sub_distrib,Finset.mul_sum] using hi
  have ho' : (∑i∈O,E U (a i) (u i))-(etaQ : ℝ)*(∑i∈O,u i)≤
      ∑i∈O,pricedEnvelope .E U (etaQ : ℝ) (a i) := by
    simpa only [Finset.sum_sub_distrib,Finset.mul_sum] using ho
  have hphase':=mul_le_mul_of_nonneg_left hphase hη.1
  have hb:=finset_envelope_bound h I O hI hO ha hresource hout
  nlinarith only [hi',ho',hphase',hb]

end
end DiskCovering.N23.Lower.Geometry.R1TwoClusterPriceCertificate
