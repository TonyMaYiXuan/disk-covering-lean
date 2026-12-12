module

public import DiskCovering.N28.Lower.Energy.Network

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.Exterior
open Geometry.Basic (cross length)
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.AnchorGaps (nominal gapCap footprint_le_gapCap)
open scoped BigOperators

private noncomputable def correction (x : ℝ) :=
  189/1000000 - (567/100000)*x + x^2/20 - x^3/12 - x^4/240 + x^5/240 +
    x^6/7200 - x^7/10080 - (6/(10*40320))*x^8

private theorem correction0 (x : ℝ) (hl : (0/1 : ℝ) ≤ x) (hu : x ≤ (45541/800000 : ℝ)) : 0 ≤ correction x := by
  have ha : 0 ≤ x-(0/1 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ (45541/800000 : ℝ)-x := sub_nonneg.mpr hu
  have he : correction x =
    (31708938240000000000000000000000000000000000/18502077757024711651239801850664913121 : ℝ)*(x-(0/1 : ℝ))^0*((45541/800000 : ℝ)-x)^8 +
    (199519377555456000000000000000000000000000000/18502077757024711651239801850664913121 : ℝ)*(x-(0/1 : ℝ))^1*((45541/800000 : ℝ)-x)^7 +
    (535969477964595200000000000000000000000000000/18502077757024711651239801850664913121 : ℝ)*(x-(0/1 : ℝ))^2*((45541/800000 : ℝ)-x)^6 +
    (2397093995676023111680000000000000000000000000/55506233271074134953719405551994739363 : ℝ)*(x-(0/1 : ℝ))^3*((45541/800000 : ℝ)-x)^5 +
    (719159686568968929369154560000000000000000000/18502077757024711651239801850664913121 : ℝ)*(x-(0/1 : ℝ))^4*((45541/800000 : ℝ)-x)^4 +
    (398237731545936065436573405228800000000000000/18502077757024711651239801850664913121 : ℝ)*(x-(0/1 : ℝ))^5*((45541/800000 : ℝ)-x)^3 +
    (1193245950714307118515325920494981792800000000/166518699813222404861158216655984218089 : ℝ)*(x-(0/1 : ℝ))^6*((45541/800000 : ℝ)-x)^2 +
    (1561605556805651469090967138824464572788095000/1165630898692556834028107516591889526623 : ℝ)*(x-(0/1 : ℝ))^7*((45541/800000 : ℝ)-x)^1 +
    (48268518982329336573817698702561674294434362293/414446541757353540987771561454894053910400 : ℝ)*(x-(0/1 : ℝ))^8*((45541/800000 : ℝ)-x)^0 := by
    unfold correction
    ring
  rw [he]
  positivity

private theorem correction1 (x : ℝ) (hl : (45541/800000 : ℝ) ≤ x) (hu : x ≤ (45541/400000 : ℝ)) : 0 ≤ correction x := by
  have ha : 0 ≤ x-(45541/800000 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ (45541/400000 : ℝ)-x := sub_nonneg.mpr hu
  have he : correction x =
    (48268518982329336573817698702561674294434362293/414446541757353540987771561454894053910400 : ℝ)*(x-(45541/800000 : ℝ))^0*((45541/400000 : ℝ)-x)^8 +
    (122095559479833735346165860558162154092290260637/233126179738511366805621503318377905324600 : ℝ)*(x-(45541/800000 : ℝ))^1*((45541/400000 : ℝ)-x)^7 +
    (48423638261564865231037616892265598094671260637/33303739962644480972231643331196843617800 : ℝ)*(x-(45541/800000 : ℝ))^2*((45541/400000 : ℝ)-x)^6 +
    (3799325332276243263612947219156155628561362293/925103887851235582561990092533245656050 : ℝ)*(x-(45541/800000 : ℝ))^3*((45541/400000 : ℝ)-x)^5 +
    (29648193053340885610592373245621561779433260637/3330373996264448097223164333119684361780 : ℝ)*(x-(45541/800000 : ℝ))^4*((45541/400000 : ℝ)-x)^4 +
    (49171833162871344767405541917908162923628521274/4162967495330560121528955416399605452225 : ℝ)*(x-(45541/800000 : ℝ))^5*((45541/400000 : ℝ)-x)^3 +
    (4171075974179311564607366257653991045376724586/462551943925617791280995046266622828025 : ℝ)*(x-(45541/800000 : ℝ))^6*((45541/400000 : ℝ)-x)^2 +
    (106781621561385713224134045553025572052610085096/29140772467313920850702687914797238165575 : ℝ)*(x-(45541/800000 : ℝ))^7*((45541/400000 : ℝ)-x)^1 +
    (17961107292888697652669330420099583737914521274/29140772467313920850702687914797238165575 : ℝ)*(x-(45541/800000 : ℝ))^8*((45541/400000 : ℝ)-x)^0 := by
    unfold correction
    ring
  rw [he]
  positivity

private theorem correction2 (x : ℝ) (hl : (45541/400000 : ℝ) ≤ x) (hu : x ≤ (45541/200000 : ℝ)) : 0 ≤ correction x := by
  have ha : 0 ≤ x-(45541/400000 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ (45541/200000 : ℝ)-x := sub_nonneg.mpr hu
  have he : correction x =
    (8980553646444348826334665210049791868957260637/3730018875816181868889944053094046485193600 : ℝ)*(x-(45541/400000 : ℝ))^0*((45541/200000 : ℝ)-x)^8 +
    (6796979122079916162993619968010589550147760637/233126179738511366805621503318377905324600 : ℝ)*(x-(45541/400000 : ℝ))^1*((45541/200000 : ℝ)-x)^7 +
    (1625717377563896379970383407093492290446086879/11101246654214826990743881110398947872600 : ℝ)*(x-(45541/400000 : ℝ))^2*((45541/200000 : ℝ)-x)^6 +
    (3303704507143385270309889925739453832528760637/8325934990661120243057910832799210904450 : ℝ)*(x-(45541/400000 : ℝ))^3*((45541/200000 : ℝ)-x)^5 +
    (2128850630310665850815461837267520433719260637/3330373996264448097223164333119684361780 : ℝ)*(x-(45541/400000 : ℝ))^4*((45541/200000 : ℝ)-x)^4 +
    (877265180189690918304318341163117783273173758/1387655831776853373842985138799868484075 : ℝ)*(x-(45541/400000 : ℝ))^5*((45541/200000 : ℝ)-x)^3 +
    (1571094068104373923329074610101845112200521274/4162967495330560121528955416399605452225 : ℝ)*(x-(45541/400000 : ℝ))^6*((45541/200000 : ℝ)-x)^2 +
    (3641530326227781970193842984530064618326085096/29140772467313920850702687914797238165575 : ℝ)*(x-(45541/400000 : ℝ))^7*((45541/200000 : ℝ)-x)^1 +
    (171305697207489547682089781113788825654173758/9713590822437973616900895971599079388525 : ℝ)*(x-(45541/400000 : ℝ))^8*((45541/200000 : ℝ)-x)^0 := by
    unfold correction
    ring
  rw [he]
  positivity

private theorem correction3 (x : ℝ) (hl : (45541/200000 : ℝ) ≤ x) (hu : x ≤ (45541/100000 : ℝ)) : 0 ≤ correction x := by
  have ha : 0 ≤ x-(45541/200000 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ (45541/100000 : ℝ)-x := sub_nonneg.mpr hu
  have he : correction x =
    (85652848603744773841044890556894412827086879/1243339625272060622963314684364682161731200 : ℝ)*(x-(45541/200000 : ℝ))^0*((45541/100000 : ℝ)-x)^8 +
    (157842173327615109147586820972895819076510637/233126179738511366805621503318377905324600 : ℝ)*(x-(45541/200000 : ℝ))^1*((45541/100000 : ℝ)-x)^7 +
    (91756550420614844431841777922380809671760637/33303739962644480972231643331196843617800 : ℝ)*(x-(45541/200000 : ℝ))^2*((45541/100000 : ℝ)-x)^6 +
    (16739225919571200385198929001379403422336879/2775311663553706747685970277599736968150 : ℝ)*(x-(45541/200000 : ℝ))^3*((45541/100000 : ℝ)-x)^5 +
    (25662502021828043561235892703168020862260637/3330373996264448097223164333119684361780 : ℝ)*(x-(45541/200000 : ℝ))^4*((45541/100000 : ℝ)-x)^4 +
    (24025542677955378707659879008940482915021274/4162967495330560121528955416399605452225 : ℝ)*(x-(45541/200000 : ℝ))^5*((45541/100000 : ℝ)-x)^3 +
    (3271192262340781800757714595363248035173758/1387655831776853373842985138799868484075 : ℝ)*(x-(45541/200000 : ℝ))^6*((45541/100000 : ℝ)-x)^2 +
    (11901769762340057868801874831135301184085096/29140772467313920850702687914797238165575 : ℝ)*(x-(45541/200000 : ℝ))^7*((45541/100000 : ℝ)-x)^1 +
    (36311438494698088704342744022726486521274/29140772467313920850702687914797238165575 : ℝ)*(x-(45541/200000 : ℝ))^8*((45541/100000 : ℝ)-x)^0 := by
    unfold correction
    ring
  rw [he]
  positivity

theorem winding_step {x : ℝ} (hx : 0 ≤ x) (hcap : x ≤ gapCap) :
    (50567/100000)*x - 189/1000000 ≤ Real.sin x/2 + (1-Real.cos x)/10 := by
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

/-- The sharpened step is paid once per original boundary gap. -/
def windingFloor (n : Nat) : ℚ := (3177217-(n:ℚ)*189)/1000000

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

noncomputable section
theorem winding (arcs : List Arc) (z : Site→Point) (h : OrderedWinding arcs z) :
    (windingFloor arcs.length:ℝ)≤area arcs z+chordSum arcs z/20 := by
  obtain ⟨g,hg,hs,he⟩:=h
  have hw:=winding_sum g hg hs
  let f:=fun a : Arc=>(a.sign:ℝ)*cross (z a.i) (z a.j)
  let d:=fun a : Arc=>sqDist (z a.i) (z a.j)
  change _≤(arcs.map f).sum/2+(arcs.map d).sum/20
  rw [←List.ofFn_getElem_eq_map arcs f,←List.ofFn_getElem_eq_map arcs d,List.sum_ofFn,List.sum_ofFn]
  have hf (i:Fin arcs.length) : f arcs[i.val]=Real.sin (g i):=(he i).1
  have hd (i:Fin arcs.length) : d arcs[i.val]=2*(1-Real.cos (g i)):=(he i).2
  simp_rw [hf,hd]
  rw [←Finset.mul_sum]
  rw [Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_div] at hw
  linarith

end
end DiskCovering.N28.Lower.B16.LowDegree.Exterior
