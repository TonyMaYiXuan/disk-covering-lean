module

public import DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate
public import DiskCovering.N23.Lower.Geometry.R1TwoClusterPriceInput
meta import DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate
meta import DiskCovering.N23.Lower.Geometry.R1TwoClusterPriceInput

@[expose] public section

/-! Two prescribed coupled spans (`delta = 13/50` and `53/200`). The
`eta = 23/100` outside line at the first span is imported from
`R1TwoClusterPriceInput.outer`, paired with three `E`-point records and
two lens point intervals defined here. All finite acceptance is rational.
-/
namespace DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceInput
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length)

open Energy.SupportCapacity
open scoped BigOperators

def zero26 : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate where
  kind := .E
  eta := 0
  anchor := (247922857 / 5000000000)
  phase := (173709123987 / 500000000000)
  value := (152581752029 / 1000000000000)
  price := 0
  intercept := 1
  sinAnchor := ⟨(969658079867261 / 6250000000000000), (15514529277876177 / 100000000000000000)⟩
  cosAnchor := ⟨(49394583157685223 / 50000000000000000), (98789166315370447 / 100000000000000000)⟩
  sinPhase := ⟨(11091187812786103 / 12500000000000000), (3549180100091553 / 4000000000000000)⟩
  cosPhase := ⟨(46120227511324369 / 100000000000000000), (4612022751132437 / 10000000000000000)⟩
  sinValue := ⟨(73792364019457 / 160000000000000), (23060113756080313 / 50000000000000000)⟩
  cosValue := ⟨(88729502501854151 / 100000000000000000), (11091187812731769 / 12500000000000000)⟩
  root := ⟨(783906410384893 / 4000000000000000), (19597660259622327 / 100000000000000000)⟩
  profileRoot := ⟨(192387391151754447 / 100000000000000000), (96193695575877231 / 50000000000000000)⟩
  priceRoot := ⟨1, (100000000000000001 / 100000000000000000)⟩
  chordRoot := ⟨(197838276528771061 / 100000000000000000), (7913531061150843 / 4000000000000000)⟩

def zero265 : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate where
  kind := .E
  eta := 0
  anchor := (260422857 / 5000000000)
  phase := (174486444557 / 500000000000)
  value := (15102711089 / 100000000000)
  price := 0
  intercept := 1
  sinAnchor := ⟨(63632543337393 / 390625000000000), (16289931094372609 / 100000000000000000)⟩
  cosAnchor := ⟨(9866426984952857 / 10000000000000000), (98664269849528571 / 100000000000000000)⟩
  sinPhase := ⟨(88953696794467627 / 100000000000000000), (22238424198616907 / 25000000000000000)⟩
  cosPhase := ⟨(45686319906487541 / 100000000000000000), (22843159953243771 / 50000000000000000)⟩
  sinValue := ⟨(22843159953802683 / 50000000000000000), (45686319907605367 / 100000000000000000)⟩
  cosValue := ⟨(22238424198473379 / 25000000000000000), (88953696793893517 / 100000000000000000)⟩
  root := ⟨(9479016975750303 / 50000000000000000), (296219280492197 / 1562500000000000)⟩
  profileRoot := ⟨(48676330779242401 / 25000000000000000), (194705323116969619 / 100000000000000000)⟩
  priceRoot := ⟨1, (100000000000000001 / 100000000000000000)⟩
  chordRoot := ⟨(199993506586292591 / 100000000000000000), (39998701317258521 / 20000000000000000)⟩

def outside265 : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate where
  kind := .E
  eta := (23 / 100)
  anchor := (772922857 / 10000000000)
  phase := (237673442211 / 1000000000000)
  value := (55280382423 / 500000000000)
  price := 0
  intercept := 1
  sinAnchor := ⟨(12022085097071321 / 50000000000000000), (24044170194142643 / 100000000000000000)⟩
  cosAnchor := ⟨(6066647382820339 / 6250000000000000), (3882654325005017 / 4000000000000000)⟩
  sinPhase := ⟨(33960038295068181 / 50000000000000000), (67920076590136363 / 100000000000000000)⟩
  cosPhase := ⟨(18348813306297921 / 25000000000000000), (14679050645038337 / 20000000000000000)⟩
  sinValue := ⟨(34039493842327653 / 100000000000000000), (17019746921163827 / 50000000000000000)⟩
  cosValue := ⟨(94028255641366323 / 100000000000000000), (23507063910341581 / 25000000000000000)⟩
  root := ⟨(3414922621405931 / 50000000000000000), (3414922621405933 / 50000000000000000)⟩
  profileRoot := ⟨(241096830580034469 / 100000000000000000), (60274207645008623 / 25000000000000000)⟩
  priceRoot := ⟨(10735476532151457 / 10000000000000000), (53677382660757287 / 50000000000000000)⟩
  chordRoot := ⟨(252020921575427651 / 100000000000000000), (252020921575427673 / 100000000000000000)⟩

def at26 : DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.Point where
  delta := (13 / 50)
  zero := zero26
  outside := DiskCovering.N23.Lower.Geometry.R1TwoClusterPriceInput.outer
  zeroLower := (76290876011 / 500000000000)
  sinLower := ⟨(46120227510209361 / 100000000000000000), (23060113755104681 / 50000000000000000)⟩
  cosLower := ⟨(22182375625717097 / 25000000000000000), (88729502502868389 / 100000000000000000)⟩
  sinDelta := ⟨(2278026960691911 / 3125000000000000), (72896862742141153 / 100000000000000000)⟩
  cosDelta := ⟨(68454710592868867 / 100000000000000000), (17113677648217217 / 25000000000000000)⟩
  lensRoot := ⟨(17577473073350123 / 100000000000000000), (1098592067084383 / 6250000000000000)⟩

def at265 : DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.Point where
  delta := (53 / 200)
  zero := zero265
  outside := outside265
  zeroLower := (151027110883 / 1000000000000)
  sinLower := ⟨(11421579976412293 / 25000000000000000), (45686319905649173 / 100000000000000000)⟩
  cosLower := ⟨(8895369679489821 / 10000000000000000), (88953696794898211 / 100000000000000000)⟩
  sinDelta := ⟨(73963109497860969 / 100000000000000000), (7396310949786097 / 10000000000000000)⟩
  cosDelta := ⟨(67301251350977333 / 100000000000000000), (33650625675488667 / 50000000000000000)⟩
  lensRoot := ⟨(6172086168758987 / 50000000000000000), (12344172337517981 / 100000000000000000)⟩

def certificate : DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.Certificate where
  at26 := at26
  at265 := at265
  lossSin := ⟨(39629864993484883 / 50000000000000000), (79259729986969767 / 100000000000000000)⟩

theorem checked : DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.check certificate=true := by native_decide

theorem rejects_wrong_span : DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.check
    { certificate with at265:={ at265 with delta:=13/50 } }=false := by native_decide

theorem rejects_wrong_zero_price : DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.check
    { certificate with at26:={ at26 with zero:={ zero26 with eta:=1/8 } } }=false := by native_decide

noncomputable section

def beta : ℝ := (DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.betaQ : ℝ)
def epsilon : ℝ := (DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.epsilonQ : ℝ)

theorem beta_eq : beta=183043/100000 := by norm_num [beta,DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.betaQ]
theorem epsilon_eq : epsilon=207/2500 := by norm_num [epsilon,DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.epsilonQ]
theorem epsilon_nonneg : 0≤epsilon := by rw [epsilon_eq];norm_num
theorem beta_le_two : beta≤2 := by rw [beta_eq];norm_num
theorem beta_sub_epsilon_ge : (3/2 : ℝ)≤beta-epsilon := by rw [beta_eq,epsilon_eq];norm_num

theorem beta_radius_gate :
    0<beta*U ∧ 2*(beta*U)^2<1 ∧ 0<1+(beta*U)^2-(3*U)^2 ∧
      2*(beta*U)^2<(1+(beta*U)^2-(3*U)^2)^2 :=
  DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.beta_radius_gate checked

theorem radius_gt_beta {p : DiskCovering.Point} {δ : ℝ}
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤(3*U)^2)
    (hlow : 1/4≤δ) (hhalf : δ≤1/2) : U*beta<length p :=
  DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.radius_gt_beta checked hquad hlow hhalf

theorem loss_base : (beta-epsilon)*Real.pi/6≤Real.arcsin (Real.sqrt 3*beta/4) :=
  DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.loss_base checked

/-- Only the two original cluster spans and four actual outside arcs
are required here. The actual fan consumer binds both endpoint pairs,
the outside set, and the original eight-face phase budget.
-/
theorem finset_bound {δ₁ δ₂ : ℝ}
    (hδ₁ : δ₁∈DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.domain)
    (hδ₂ : δ₂∈DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.domain)
    {ι : Type*} [DecidableEq ι] (O : Finset ι) (hO : O.card=4) {a : ι→ℝ}
    (ha : ∀i∈O,a i∈physicalDomain U)
    (hout : 1-δ₁-δ₂-2*(gapCap : ℝ)≤∑i∈O,a i) :
    2*DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.g δ₁+2*DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.g δ₂+
      (∑i∈O,pricedEnvelope .E U (23/100) (a i))+2*(23/100 : ℝ)≤999999/1000000 := by
  have hh:=DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.finset_bound checked hδ₁ hδ₂ O hO ha hout
  simpa only [DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.etaQ,DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceCertificate.limit,
    Rat.cast_div,Rat.cast_ofNat] using hh

end
end DiskCovering.N23.Lower.Geometry.R1LargeClusterPriceInput
