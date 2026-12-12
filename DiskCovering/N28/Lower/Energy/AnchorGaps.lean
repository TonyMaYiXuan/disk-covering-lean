module

public import DiskCovering.Energy.Analytic.CircleAnchorArea
public import Mathlib.Analysis.Real.Pi.Bounds
public import DiskCovering.Energy.Analytic.TrigonometricQuartic
public import DiskCovering.N28.Root.ComparisonRadius

@[expose] public section

namespace DiskCovering.N28.Lower.Energy.Area.AnchorGaps
open Root (upperRadiusQ)

open scoped BigOperators

abbrev nominal : ℚ := upperRadiusQ

def lower : ℚ := 3036372 / 1000000
noncomputable def gapCap : ℝ := 2 * Real.pi * (1812 / 25000)

theorem footprint_le_gapCap : 2 * Real.arcsin (nominal : ℝ) ≤ gapCap := by
  let x := Real.pi * (1812 / 25000)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hl : 2277024/10000000 ≤ x := by dsimp [x]; linarith [Real.pi_gt_d6]
  have hu : x ≤ 227703/1000000 := by dsimp [x]; linarith [Real.pi_lt_d6]
  have hc := pow_le_pow_left₀ hx hu 3
  have hs := Real.sin_ge_sub_cube hx
  have hU : (nominal : ℝ) ≤ Real.sin x := by
    norm_num [nominal, upperRadiusQ]
    linarith only [hl,hc,hs]
  have hh := Real.arcsin_le_arcsin hU
  rw [Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ x)
    (by dsimp [x]; linarith [Real.pi_pos] : x ≤ Real.pi/2)] at hh
  have hd : gapCap = 2*x := by dsimp [x,gapCap]; ring
  linarith

private noncomputable def sineLo (x : ℝ) := x-x^3/6+x^5/120-x^7/5040-x^8/40320

private theorem sineLo_le {x : ℝ} (hx : 0 ≤ x) : sineLo x ≤ Real.sin x := by
  have h := DiskCovering.Energy.Analytic.TrigonometricQuartic.seventh_error (Real.pi/2) (-x)
  have ha : Real.cos (Real.pi/2+ -x) = Real.sin x := by rw [Real.cos_add]; simp
  have hp : DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh (Real.pi/2) (-x) =
      x-x^3/6+x^5/120-x^7/5040 := by
    simp only [DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh,Real.cos_pi_div_two,
      Real.sin_pi_div_two,zero_mul,one_mul]
    ring
  rw [ha,hp,abs_neg,abs_of_nonneg hx] at h
  dsimp [sineLo]
  linarith only [(abs_le.mp h).1]

theorem sine_sum {n : Nat} (g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ gapCap) (hs : ∑ i, g i = 2*Real.pi) :
    (lower : ℝ) ≤ (1/2) * ∑ i, Real.sin (g i) := by
  let c := gapCap
  let rem := 2*Real.pi - 13*c
  let c₀ : ℝ := 455405271/1000000000
  let r₀ : ℝ := 362916783/1000000000
  have hlo : (13:ℝ)*c ≤ 2*Real.pi := by dsimp [c,gapCap]; linarith [Real.pi_pos]
  have hhi : 2*Real.pi ≤ 14*c := by dsimp [c,gapCap]; linarith [Real.pi_pos]
  have harea := DiskCovering.Energy.Analytic.CircleAnchorArea.sineArea_lower_two_pi_concave g 13
    (by dsimp [c,gapCap]; positivity : 0 ≤ c)
    (by dsimp [c,gapCap]; linarith [Real.pi_pos] : c ≤ Real.pi) hg hs
    (by norm_num; exact hlo) (by norm_num; exact hhi)
  change ((13:ℝ)*Real.sin c + Real.sin rem)/2 ≤ _ at harea
  have hc : c₀ ≤ c := by dsimp [c₀,c,gapCap]; linarith [Real.pi_gt_d20]
  have hr : r₀ ≤ rem := by dsimp [r₀,rem,c,gapCap]; linarith [Real.pi_gt_d20]
  have sc := Real.monotoneOn_sin
    (show c₀ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by dsimp [c₀]; constructor <;> linarith [Real.pi_gt_three])
    (show c ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by dsimp [c,gapCap]; constructor <;> linarith [Real.pi_pos]) hc
  have sr := Real.monotoneOn_sin
    (show r₀ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by dsimp [r₀]; constructor <;> linarith [Real.pi_gt_three])
    (show rem ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by dsimp [rem,c,gapCap]; constructor <;> linarith [Real.pi_pos]) hr
  have bound : (lower : ℝ) ≤ (13*sineLo c₀+sineLo r₀)/2 := by norm_num [c₀,r₀,lower,sineLo]
  have hs1 := sineLo_le (show 0 ≤ c₀ by norm_num [c₀])
  have hs2 := sineLo_le (show 0 ≤ r₀ by norm_num [r₀])
  linarith only [bound,hs1,hs2,sc,sr,harea]

private noncomputable def correction (x : ℝ) :=
  19/100000 - (567/100000)*x + x^2/20 - x^3/12 - x^4/240 + x^5/240 +
    x^6/7200 - x^7/10080 - (6/(10*40320))*x^8

private theorem correction0 (x : ℝ) (hl : (0/1 : ℝ) ≤ x) (hu : x ≤ (45541/800000 : ℝ)) : 0 ≤ correction x := by
  have ha : 0 ≤ x-(0/1 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ (45541/800000 : ℝ)-x := sub_nonneg.mpr hu
  have he : correction x =
    (31876710400000000000000000000000000000000000/18502077757024711651239801850664913121 : ℝ)*(x-(0/1 : ℝ))^0*((45541/800000 : ℝ)-x)^8 +
    (200861554835456000000000000000000000000000000/18502077757024711651239801850664913121 : ℝ)*(x-(0/1 : ℝ))^1*((45541/800000 : ℝ)-x)^7 +
    (540667098444595200000000000000000000000000000/18502077757024711651239801850664913121 : ℝ)*(x-(0/1 : ℝ))^2*((45541/800000 : ℝ)-x)^6 +
    (2425279718556023111680000000000000000000000000/55506233271074134953719405551994739363 : ℝ)*(x-(0/1 : ℝ))^3*((45541/800000 : ℝ)-x)^5 +
    (730903737768968929369154560000000000000000000/18502077757024711651239801850664913121 : ℝ)*(x-(0/1 : ℝ))^4*((45541/800000 : ℝ)-x)^4 +
    (407632972505936065436573405228800000000000000/18502077757024711651239801850664913121 : ℝ)*(x-(0/1 : ℝ))^5*((45541/800000 : ℝ)-x)^3 +
    (1235524535034307118515325920494981792800000000/166518699813222404861158216655984218089 : ℝ)*(x-(0/1 : ℝ))^6*((45541/800000 : ℝ)-x)^2 +
    (1646162725445651469090967138824464572788095000/1165630898692556834028107516591889526623 : ℝ)*(x-(0/1 : ℝ))^7*((45541/800000 : ℝ)-x)^1 +
    (52026615366329336573817698702561674294434362293/414446541757353540987771561454894053910400 : ℝ)*(x-(0/1 : ℝ))^8*((45541/800000 : ℝ)-x)^0 := by
    unfold correction
    ring
  rw [he]
  positivity

private theorem correction1 (x : ℝ) (hl : (45541/800000 : ℝ) ≤ x) (hu : x ≤ (45541/400000 : ℝ)) : 0 ≤ correction x := by
  have ha : 0 ≤ x-(45541/800000 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ (45541/400000 : ℝ)-x := sub_nonneg.mpr hu
  have he : correction x =
    (52026615366329336573817698702561674294434362293/414446541757353540987771561454894053910400 : ℝ)*(x-(45541/800000 : ℝ))^0*((45541/400000 : ℝ)-x)^8 +
    (139006993207833735346165860558162154092290260637/233126179738511366805621503318377905324600 : ℝ)*(x-(45541/800000 : ℝ))^1*((45541/400000 : ℝ)-x)^7 +
    (56879355125564865231037616892265598094671260637/33303739962644480972231643331196843617800 : ℝ)*(x-(45541/800000 : ℝ))^2*((45541/400000 : ℝ)-x)^6 +
    (4269087380276243263612947219156155628561362293/925103887851235582561990092533245656050 : ℝ)*(x-(45541/800000 : ℝ))^3*((45541/400000 : ℝ)-x)^5 +
    (31762122269340885610592373245621561779433260637/3330373996264448097223164333119684361780 : ℝ)*(x-(45541/800000 : ℝ))^4*((45541/400000 : ℝ)-x)^4 +
    (51285762378871344767405541917908162923628521274/4162967495330560121528955416399605452225 : ℝ)*(x-(45541/800000 : ℝ))^5*((45541/400000 : ℝ)-x)^3 +
    (4288516486179311564607366257653991045376724586/462551943925617791280995046266622828025 : ℝ)*(x-(45541/800000 : ℝ))^6*((45541/400000 : ℝ)-x)^2 +
    (108895550777385713224134045553025572052610085096/29140772467313920850702687914797238165575 : ℝ)*(x-(45541/800000 : ℝ))^7*((45541/400000 : ℝ)-x)^1 +
    (18225348444888697652669330420099583737914521274/29140772467313920850702687914797238165575 : ℝ)*(x-(45541/800000 : ℝ))^8*((45541/400000 : ℝ)-x)^0 := by
    unfold correction
    ring
  rw [he]
  positivity

private theorem correction2 (x : ℝ) (hl : (45541/400000 : ℝ) ≤ x) (hu : x ≤ (45541/200000 : ℝ)) : 0 ≤ correction x := by
  have ha : 0 ≤ x-(45541/400000 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ (45541/200000 : ℝ)-x := sub_nonneg.mpr hu
  have he : correction x =
    (9112674222444348826334665210049791868957260637/3730018875816181868889944053094046485193600 : ℝ)*(x-(45541/400000 : ℝ))^0*((45541/200000 : ℝ)-x)^8 +
    (6863039410079916162993619968010589550147760637/233126179738511366805621503318377905324600 : ℝ)*(x-(45541/400000 : ℝ))^1*((45541/200000 : ℝ)-x)^7 +
    (1636727425563896379970383407093492290446086879/11101246654214826990743881110398947872600 : ℝ)*(x-(45541/400000 : ℝ))^2*((45541/200000 : ℝ)-x)^6 +
    (3320219579143385270309889925739453832528760637/8325934990661120243057910832799210904450 : ℝ)*(x-(45541/400000 : ℝ))^3*((45541/200000 : ℝ)-x)^5 +
    (2137108166310665850815461837267520433719260637/3330373996264448097223164333119684361780 : ℝ)*(x-(45541/400000 : ℝ))^4*((45541/200000 : ℝ)-x)^4 +
    (880017692189690918304318341163117783273173758/1387655831776853373842985138799868484075 : ℝ)*(x-(45541/400000 : ℝ))^5*((45541/200000 : ℝ)-x)^3 +
    (1575222836104373923329074610101845112200521274/4162967495330560121528955416399605452225 : ℝ)*(x-(45541/400000 : ℝ))^6*((45541/200000 : ℝ)-x)^2 +
    (3649787862227781970193842984530064618326085096/29140772467313920850702687914797238165575 : ℝ)*(x-(45541/400000 : ℝ))^7*((45541/200000 : ℝ)-x)^1 +
    (171649761207489547682089781113788825654173758/9713590822437973616900895971599079388525 : ℝ)*(x-(45541/400000 : ℝ))^8*((45541/200000 : ℝ)-x)^0 := by
    unfold correction
    ring
  rw [he]
  positivity

private theorem correction3 (x : ℝ) (hl : (45541/200000 : ℝ) ≤ x) (hu : x ≤ (45541/100000 : ℝ)) : 0 ≤ correction x := by
  have ha : 0 ≤ x-(45541/200000 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ (45541/100000 : ℝ)-x := sub_nonneg.mpr hu
  have he : correction x =
    (85824880603744773841044890556894412827086879/1243339625272060622963314684364682161731200 : ℝ)*(x-(45541/200000 : ℝ))^0*((45541/100000 : ℝ)-x)^8 +
    (158100221327615109147586820972895819076510637/233126179738511366805621503318377905324600 : ℝ)*(x-(45541/200000 : ℝ))^1*((45541/100000 : ℝ)-x)^7 +
    (91885574420614844431841777922380809671760637/33303739962644480972231643331196843617800 : ℝ)*(x-(45541/200000 : ℝ))^2*((45541/100000 : ℝ)-x)^6 +
    (16760729919571200385198929001379403422336879/2775311663553706747685970277599736968150 : ℝ)*(x-(45541/200000 : ℝ))^3*((45541/100000 : ℝ)-x)^5 +
    (25694758021828043561235892703168020862260637/3330373996264448097223164333119684361780 : ℝ)*(x-(45541/200000 : ℝ))^4*((45541/100000 : ℝ)-x)^4 +
    (24057798677955378707659879008940482915021274/4162967495330560121528955416399605452225 : ℝ)*(x-(45541/200000 : ℝ))^5*((45541/100000 : ℝ)-x)^3 +
    (3276568262340781800757714595363248035173758/1387655831776853373842985138799868484075 : ℝ)*(x-(45541/200000 : ℝ))^6*((45541/100000 : ℝ)-x)^2 +
    (11934025762340057868801874831135301184085096/29140772467313920850702687914797238165575 : ℝ)*(x-(45541/200000 : ℝ))^7*((45541/100000 : ℝ)-x)^1 +
    (40343438494698088704342744022726486521274/29140772467313920850702687914797238165575 : ℝ)*(x-(45541/200000 : ℝ))^8*((45541/100000 : ℝ)-x)^0 := by
    unfold correction
    ring
  rw [he]
  positivity

theorem winding_step {x : ℝ} (hx : 0 ≤ x) (hcap : x ≤ gapCap) :
    (50567/100000)*x - 19/100000 ≤ Real.sin x/2 + (1-Real.cos x)/10 := by
  have hhi : x ≤ 45541/100000 := by
    dsimp [gapCap] at hcap
    linarith [Real.pi_lt_d6]
  have hc : 0 ≤ correction x := by
    by_cases hp : x ≤ 45541/800000
    · exact correction0 x (by simpa using hx) hp
    by_cases hq : x ≤ 45541/400000
    · exact correction1 x (le_of_not_ge hp) hq
    by_cases ht : x ≤ 45541/200000
    · exact correction2 x (le_of_not_ge hq) ht
    exact correction3 x (le_of_not_ge ht) hhi
  have cs := DiskCovering.Energy.Analytic.TrigonometricQuartic.seventh_error 0 x
  simp only [zero_add,DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh,Real.cos_zero,
    Real.sin_zero,one_mul,zero_mul,sub_zero,abs_of_nonneg hx] at cs
  have sn := DiskCovering.Energy.Analytic.TrigonometricQuartic.seventh_error (Real.pi/2) (-x)
  have hsin : Real.cos (Real.pi/2 + -x) = Real.sin x := by
    rw [Real.cos_add]
    simp
  have poly : DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh (Real.pi/2) (-x) =
      x-x^3/6+x^5/120-x^7/5040 := by
    simp only [DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh,Real.cos_pi_div_two,
      Real.sin_pi_div_two,zero_mul,one_mul]
    ring
  rw [hsin,poly,abs_neg,abs_of_nonneg hx] at sn
  dsimp [correction] at hc
  linarith only [hc,(abs_le.mp sn).1,(abs_le.mp cs).2]

/-- The term 19/100000 is paid once per original boundary gap. -/
def windingFloor (n : Nat) : ℚ := (317721-(n:ℚ)*19)/100000

theorem winding_sum {n : Nat} (g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 2*Real.arcsin (nominal : ℝ))
    (hs : ∑ i, g i = 2*Real.pi) : (windingFloor n : ℝ) ≤
    ∑ i, (Real.sin (g i)/2+(1-Real.cos (g i))/10) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    winding_step (hg i).1 ((hg i).2.trans footprint_le_gapCap))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hs] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at h
  unfold windingFloor
  push_cast
  linarith only [h,Real.pi_gt_d6]

end DiskCovering.N28.Lower.Energy.Area.AnchorGaps
