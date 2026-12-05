module

public import DiskCovering.N27.Lower.Candidate.RootNetwork
public import DiskCovering.N27.Lower.Candidate.MinorantData
public import DiskCovering.N27.Upper.Binding
public import DiskCovering.N27.Upper.Ranges.Block001
public import DiskCovering.N27.Upper.Ranges.Block002

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
namespace DiskCovering.N27.Candidate.RootAngles
open scoped BigOperators

structure AcosCertificate where
  angle : Interval.Bounds
  lowerCosine : Interval.Bounds
  upperCosine : Interval.Bounds

def AcosCertificate.Valid (c : AcosCertificate) (x : Interval.Bounds) : Prop :=
  0 ≤ c.angle.lo ∧ c.angle.lo ≤ c.angle.hi ∧
  c.angle.hi ≤ ScalarTrigInterval.piBounds.lo ∧
  x.hi ≤ c.lowerCosine.lo ∧ c.upperCosine.hi ≤ x.lo ∧
  RationalTrig.checkCosRadian c.angle.lo c.lowerCosine.lo c.lowerCosine.hi = true ∧
  RationalTrig.checkCosRadian c.angle.hi c.upperCosine.lo c.upperCosine.hi = true

instance (c : AcosCertificate) (x : Interval.Bounds) : Decidable (c.Valid x) := by
  unfold AcosCertificate.Valid
  infer_instance


/-- Monotonicity turns the two checked cosine values into bounds for the
actual inverse function. Neither an approximate angle nor a gap sum is
asserted to be exact. -/
theorem arccos_enclosed {c : AcosCertificate} {b : Interval.Bounds}
    (hc : c.Valid b) {x : ℝ} (hx : Interval.Contains b x) :
    Interval.Contains c.angle (Real.arccos x) := by
  rcases hc with ⟨h0,horder,hpi,hlo,hhi,hcl,hch⟩
  have h0R : (0 : ℝ) ≤ c.angle.lo := by exact_mod_cast h0
  have horderR : (c.angle.lo : ℝ) ≤ c.angle.hi := by exact_mod_cast horder
  have hpiR : (c.angle.hi : ℝ) ≤ Real.pi :=
    (by exact_mod_cast hpi : (c.angle.hi : ℝ) ≤ ScalarTrigInterval.piBounds.lo).trans
      ScalarTrigInterval.pi_contains.1
  have hclR := RationalTrig.cosRadianBounds_sound c.angle.lo
    c.lowerCosine.lo c.lowerCosine.hi hcl
  have hchR := RationalTrig.cosRadianBounds_sound c.angle.hi
    c.upperCosine.lo c.upperCosine.hi hch
  have hleft : x ≤ Real.cos (c.angle.lo : ℝ) :=
    hx.2.trans ((by exact_mod_cast hlo : (b.hi : ℝ) ≤ c.lowerCosine.lo).trans hclR.1)
  have hright : Real.cos (c.angle.hi : ℝ) ≤ x :=
    hchR.2.trans ((by exact_mod_cast hhi : (c.upperCosine.hi : ℝ) ≤ b.lo).trans hx.1)
  have hL := Real.antitone_arccos hleft
  have hR := Real.antitone_arccos hright
  rw [Real.arccos_cos h0R (horderR.trans hpiR)] at hL
  rw [Real.arccos_cos (h0R.trans horderR) hpiR] at hR
  exact ⟨hL,hR⟩

def xBounds : Anchor → Interval.Bounds := ![Upper.Circuit.b235, Upper.Circuit.b242, Upper.Circuit.b250, Upper.Circuit.b258, Upper.Circuit.b266, Upper.Circuit.b273, Upper.Circuit.b278, Upper.Circuit.b282, Upper.Circuit.b282, Upper.Circuit.b278, Upper.Circuit.b287, Upper.Circuit.b266, Upper.Circuit.b258, Upper.Circuit.b250, Upper.Circuit.b242]

def certificate : Anchor → AcosCertificate := ![⟨⟨0,0⟩,⟨1,1⟩,⟨1,1⟩⟩, ⟨⟨(959858742843794502687/2500000000000000000000),(3839434971375178030749/10000000000000000000000)⟩,⟨(37087787786280282628403/40000000000000000000000),(231798673664251766428019/250000000000000000000000)⟩,⟨(463597347328503532480439/500000000000000000000000),(927194694657007064962879/1000000000000000000000000)⟩⟩, ⟨⟨(8446365583359327672729/10000000000000000000000),(844636558335932769273/1000000000000000000000)⟩,⟨(332001541255255007459921/500000000000000000000000),(664003082510510014921843/1000000000000000000000000)⟩,⟨(664003082510510013424307/1000000000000000000000000),(166000770627627503356577/250000000000000000000000)⟩⟩, ⟨⟨(2499517088114525446071/2000000000000000000000),(3124396360143156812589/2500000000000000000000)⟩,⟨(78887872794287934879297/250000000000000000000000),(315551491177151739519189/1000000000000000000000000)⟩,⟨(78887872794287934404819/250000000000000000000000),(315551491177151737621277/1000000000000000000000000)⟩⟩, ⟨⟨(3420903210511355378467/2000000000000000000000),(1069032253284798557021/625000000000000000000)⟩,⟨(-4350054924295758126703/31250000000000000000000),(-27840351515492852010499/200000000000000000000000)⟩,⟨(-139201757577464262035123/1000000000000000000000000),(-69600878788732131016561/500000000000000000000000)⟩⟩, ⟨⟨(5235987755982988728271/2500000000000000000000),(4188790204786390986617/2000000000000000000000)⟩,⟨(-9999999999999999982699/20000000000000000000000),(-499999999999999999132949/1000000000000000000000000)⟩,⟨(-500000000000000000867087/1000000000000000000000000),(-250000000000000000432543/500000000000000000000000)⟩⟩, ⟨⟨(3097923249413391616729/1250000000000000000000),(24783385995307132953833/10000000000000000000000)⟩,⟨(-787992937079542803677907/1000000000000000000000000),(-393996468539771401837953/500000000000000000000000)⟩,⟨(-787992937079542804909337/1000000000000000000000000),(-98499117134942850613417/125000000000000000000000)⟩⟩, ⟨⟨(29390316607291282595813/10000000000000000000000),(14695158303645641307907/5000000000000000000000)⟩,⟨(-979554573687661752542181/1000000000000000000000000),(-48977728684383087627009/50000000000000000000000)⟩,⟨(-489777286843830876472279/500000000000000000000000),(-979554573687661752942557/1000000000000000000000000)⟩⟩, ⟨⟨(29390316607291282595813/10000000000000000000000),(14695158303645641307907/5000000000000000000000)⟩,⟨(-979554573687661752542181/1000000000000000000000000),(-48977728684383087627009/50000000000000000000000)⟩,⟨(-489777286843830876472279/500000000000000000000000),(-979554573687661752942557/1000000000000000000000000)⟩⟩, ⟨⟨(3097923249413391616729/1250000000000000000000),(24783385995307132953833/10000000000000000000000)⟩,⟨(-787992937079542803677907/1000000000000000000000000),(-393996468539771401837953/500000000000000000000000)⟩,⟨(-787992937079542804909337/1000000000000000000000000),(-98499117134942850613417/125000000000000000000000)⟩⟩, ⟨⟨(5235987755982988728271/2500000000000000000000),(4188790204786390986617/2000000000000000000000)⟩,⟨(-9999999999999999982699/20000000000000000000000),(-499999999999999999132949/1000000000000000000000000)⟩,⟨(-500000000000000000867087/1000000000000000000000000),(-250000000000000000432543/500000000000000000000000)⟩⟩, ⟨⟨(3420903210511355378467/2000000000000000000000),(1069032253284798557021/625000000000000000000)⟩,⟨(-4350054924295758126703/31250000000000000000000),(-27840351515492852010499/200000000000000000000000)⟩,⟨(-139201757577464262035123/1000000000000000000000000),(-69600878788732131016561/500000000000000000000000)⟩⟩, ⟨⟨(2499517088114525446071/2000000000000000000000),(3124396360143156812589/2500000000000000000000)⟩,⟨(78887872794287934879297/250000000000000000000000),(315551491177151739519189/1000000000000000000000000)⟩,⟨(78887872794287934404819/250000000000000000000000),(315551491177151737621277/1000000000000000000000000)⟩⟩, ⟨⟨(8446365583359327672729/10000000000000000000000),(844636558335932769273/1000000000000000000000)⟩,⟨(332001541255255007459921/500000000000000000000000),(664003082510510014921843/1000000000000000000000000)⟩,⟨(664003082510510013424307/1000000000000000000000000),(166000770627627503356577/250000000000000000000000)⟩⟩, ⟨⟨(959858742843794502687/2500000000000000000000),(3839434971375178030749/10000000000000000000000)⟩,⟨(37087787786280282628403/40000000000000000000000),(231798673664251766428019/250000000000000000000000)⟩,⟨(463597347328503532480439/500000000000000000000000),(927194694657007064962879/1000000000000000000000000)⟩⟩]

theorem certificate_valid (i : Anchor) (hi : i ≠ 0) : (certificate i).Valid (xBounds i) := by
  fin_cases i
  · exact False.elim (hi rfl)
  all_goals decide +kernel

theorem anchor_x_enclosed (z : Root.Vector) (hz : Root.IsRoot z) (i : Anchor) :
    Interval.Contains (xBounds i) ((rootRealization z).anchors i).1 := by
  fin_cases i

  · change Interval.Contains Upper.Circuit.b235 (Upper.weightedAnchors z 0).1
    rw [← Upper.Circuit.anchor0_x]
    exact Upper.Circuit.range235 z hz.mem
  · change Interval.Contains Upper.Circuit.b242 (Upper.weightedAnchors z 1).1
    rw [← Upper.Circuit.anchor1_x]
    exact Upper.Circuit.range242 z hz.mem
  · change Interval.Contains Upper.Circuit.b250 (Upper.weightedAnchors z 2).1
    rw [← Upper.Circuit.anchor2_x]
    exact Upper.Circuit.range250 z hz.mem
  · change Interval.Contains Upper.Circuit.b258 (Upper.weightedAnchors z 3).1
    rw [← Upper.Circuit.anchor3_x]
    exact Upper.Circuit.range258 z hz.mem
  · change Interval.Contains Upper.Circuit.b266 (Upper.weightedAnchors z 4).1
    rw [← Upper.Circuit.anchor4_x]
    exact Upper.Circuit.range266 z hz.mem
  · change Interval.Contains Upper.Circuit.b273 (Upper.weightedAnchors z 5).1
    rw [← Upper.Circuit.anchor5_x]
    exact Upper.Circuit.range273 z hz.mem
  · change Interval.Contains Upper.Circuit.b278 (Upper.weightedAnchors z 6).1
    rw [← Upper.Circuit.anchor6_x]
    exact Upper.Circuit.range278 z hz.mem
  · change Interval.Contains Upper.Circuit.b282 (Upper.weightedAnchors z 7).1
    rw [← Upper.Circuit.anchor7_x]
    exact Upper.Circuit.range282 z hz.mem
  · change Interval.Contains Upper.Circuit.b282 (Upper.weightedAnchors z 8).1
    rw [← Upper.Circuit.anchor8_x]
    exact Upper.Circuit.range282 z hz.mem
  · change Interval.Contains Upper.Circuit.b278 (Upper.weightedAnchors z 9).1
    rw [← Upper.Circuit.anchor9_x]
    exact Upper.Circuit.range278 z hz.mem
  · change Interval.Contains Upper.Circuit.b287 (Upper.weightedAnchors z 10).1
    rw [← Upper.Circuit.anchor10_x]
    exact Upper.Circuit.range287 z hz.mem
  · change Interval.Contains Upper.Circuit.b266 (Upper.weightedAnchors z 11).1
    rw [← Upper.Circuit.anchor11_x]
    exact Upper.Circuit.range266 z hz.mem
  · change Interval.Contains Upper.Circuit.b258 (Upper.weightedAnchors z 12).1
    rw [← Upper.Circuit.anchor12_x]
    exact Upper.Circuit.range258 z hz.mem
  · change Interval.Contains Upper.Circuit.b250 (Upper.weightedAnchors z 13).1
    rw [← Upper.Circuit.anchor13_x]
    exact Upper.Circuit.range250 z hz.mem
  · change Interval.Contains Upper.Circuit.b242 (Upper.weightedAnchors z 14).1
    rw [← Upper.Circuit.anchor14_x]
    exact Upper.Circuit.range242 z hz.mem

theorem anchor_y_sign (z : Root.Vector) (hz : Root.IsRoot z) (i : Anchor) :
    if i.val ≤ 7 then 0 ≤ ((rootRealization z).anchors i).2
    else ((rootRealization z).anchors i).2 ≤ 0 := by
  fin_cases i
  · norm_num [rootRealization,Upper.anchorsAt,Upper.weightedAnchors,
      Upper.anchorSeed,Upper.act,Configuration.toPlane]

  · have hb := Upper.Circuit.range246 z hz.mem
    have hn : (0 : ℝ) ≤ (Upper.Circuit.b246.lo : ℝ) := by norm_num [Upper.Circuit.b246]
    change 0 ≤ Real.sqrt 3*(Upper.weightedAnchors z 1).2
    rw [← Upper.Circuit.anchor1_y]
    exact mul_nonneg (Real.sqrt_nonneg 3) (hn.trans hb.1)
  · have hb := Upper.Circuit.range254 z hz.mem
    have hn : (0 : ℝ) ≤ (Upper.Circuit.b254.lo : ℝ) := by norm_num [Upper.Circuit.b254]
    change 0 ≤ Real.sqrt 3*(Upper.weightedAnchors z 2).2
    rw [← Upper.Circuit.anchor2_y]
    exact mul_nonneg (Real.sqrt_nonneg 3) (hn.trans hb.1)
  · have hb := Upper.Circuit.range262 z hz.mem
    have hn : (0 : ℝ) ≤ (Upper.Circuit.b262.lo : ℝ) := by norm_num [Upper.Circuit.b262]
    change 0 ≤ Real.sqrt 3*(Upper.weightedAnchors z 3).2
    rw [← Upper.Circuit.anchor3_y]
    exact mul_nonneg (Real.sqrt_nonneg 3) (hn.trans hb.1)
  · have hb := Upper.Circuit.range270 z hz.mem
    have hn : (0 : ℝ) ≤ (Upper.Circuit.b270.lo : ℝ) := by norm_num [Upper.Circuit.b270]
    change 0 ≤ Real.sqrt 3*(Upper.weightedAnchors z 4).2
    rw [← Upper.Circuit.anchor4_y]
    exact mul_nonneg (Real.sqrt_nonneg 3) (hn.trans hb.1)
  · have hb := Upper.Circuit.range276 z hz.mem
    have hn : (0 : ℝ) ≤ (Upper.Circuit.b276.lo : ℝ) := by norm_num [Upper.Circuit.b276]
    change 0 ≤ Real.sqrt 3*(Upper.weightedAnchors z 5).2
    rw [← Upper.Circuit.anchor5_y]
    exact mul_nonneg (Real.sqrt_nonneg 3) (hn.trans hb.1)
  · have hb := Upper.Circuit.range280 z hz.mem
    have hn : (0 : ℝ) ≤ (Upper.Circuit.b280.lo : ℝ) := by norm_num [Upper.Circuit.b280]
    change 0 ≤ Real.sqrt 3*(Upper.weightedAnchors z 6).2
    rw [← Upper.Circuit.anchor6_y]
    exact mul_nonneg (Real.sqrt_nonneg 3) (hn.trans hb.1)
  · have hb := Upper.Circuit.range284 z hz.mem
    have hn : (0 : ℝ) ≤ (Upper.Circuit.b284.lo : ℝ) := by norm_num [Upper.Circuit.b284]
    change 0 ≤ Real.sqrt 3*(Upper.weightedAnchors z 7).2
    rw [← Upper.Circuit.anchor7_y]
    exact mul_nonneg (Real.sqrt_nonneg 3) (hn.trans hb.1)
  · have hb := Upper.Circuit.range285 z hz.mem
    have hn : (Upper.Circuit.b285.hi : ℝ) ≤ 0 := by norm_num [Upper.Circuit.b285]
    change Real.sqrt 3*(Upper.weightedAnchors z 8).2 ≤ 0
    rw [← Upper.Circuit.anchor8_y]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) (hb.2.trans hn)
  · have hb := Upper.Circuit.range286 z hz.mem
    have hn : (Upper.Circuit.b286.hi : ℝ) ≤ 0 := by norm_num [Upper.Circuit.b286]
    change Real.sqrt 3*(Upper.weightedAnchors z 9).2 ≤ 0
    rw [← Upper.Circuit.anchor9_y]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) (hb.2.trans hn)
  · have hb := Upper.Circuit.range288 z hz.mem
    have hn : (Upper.Circuit.b288.hi : ℝ) ≤ 0 := by norm_num [Upper.Circuit.b288]
    change Real.sqrt 3*(Upper.weightedAnchors z 10).2 ≤ 0
    rw [← Upper.Circuit.anchor10_y]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) (hb.2.trans hn)
  · have hb := Upper.Circuit.range289 z hz.mem
    have hn : (Upper.Circuit.b289.hi : ℝ) ≤ 0 := by norm_num [Upper.Circuit.b289]
    change Real.sqrt 3*(Upper.weightedAnchors z 11).2 ≤ 0
    rw [← Upper.Circuit.anchor11_y]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) (hb.2.trans hn)
  · have hb := Upper.Circuit.range290 z hz.mem
    have hn : (Upper.Circuit.b290.hi : ℝ) ≤ 0 := by norm_num [Upper.Circuit.b290]
    change Real.sqrt 3*(Upper.weightedAnchors z 12).2 ≤ 0
    rw [← Upper.Circuit.anchor12_y]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) (hb.2.trans hn)
  · have hb := Upper.Circuit.range292 z hz.mem
    have hn : (Upper.Circuit.b292.hi : ℝ) ≤ 0 := by norm_num [Upper.Circuit.b292]
    change Real.sqrt 3*(Upper.weightedAnchors z 13).2 ≤ 0
    rw [← Upper.Circuit.anchor13_y]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) (hb.2.trans hn)
  · have hb := Upper.Circuit.range294 z hz.mem
    have hn : (Upper.Circuit.b294.hi : ℝ) ≤ 0 := by norm_num [Upper.Circuit.b294]
    change Real.sqrt 3*(Upper.weightedAnchors z 14).2 ≤ 0
    rw [← Upper.Circuit.anchor14_y]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) (hb.2.trans hn)

noncomputable def anglesAt (z : Root.Vector) (i : Anchor) : ℝ :=
  if i.val ≤ 7 then Real.arccos ((rootRealization z).anchors i).1
  else 2*Real.pi-Real.arccos ((rootRealization z).anchors i).1

theorem anglesAt_zero (z : Root.Vector) : anglesAt z 0 = 0 := by
  norm_num [anglesAt,rootRealization,Upper.anchorsAt,Upper.weightedAnchors,
    Upper.anchorSeed,Upper.act,Configuration.toPlane]

theorem anchors_eq_circle (z : Root.Vector) (hz : Root.IsRoot z) (i : Anchor) :
    (rootRealization z).anchors i = (Real.cos (anglesAt z i),Real.sin (anglesAt z i)) := by
  have hn := Upper.anchors_unit hz i
  change sqNorm ((rootRealization z).anchors i) = 1 at hn
  have hsq : (((rootRealization z).anchors i).1)^2 +
      (((rootRealization z).anchors i).2)^2 = 1 := by simpa [sqNorm,pow_two] using hn
  have hx0 : (-1 : ℝ) ≤ ((rootRealization z).anchors i).1 := by
    nlinarith [sq_nonneg (((rootRealization z).anchors i).2),
      sq_nonneg (((rootRealization z).anchors i).1+1)]
  have hx1 : ((rootRealization z).anchors i).1 ≤ 1 := by
    nlinarith [sq_nonneg (((rootRealization z).anchors i).2),
      sq_nonneg (((rootRealization z).anchors i).1-1)]
  have hs : 1-(((rootRealization z).anchors i).1)^2 =
      (((rootRealization z).anchors i).2)^2 := by linarith
  have hy := anchor_y_sign z hz i
  by_cases hi : i.val ≤ 7
  · simp only [hi,ite_true] at hy
    apply Prod.ext
    · simp only [anglesAt,hi,ite_true,Real.cos_arccos hx0 hx1]
    · simp only [anglesAt,hi,ite_true,Real.sin_arccos,hs,Real.sqrt_sq_eq_abs,abs_of_nonneg hy]
  · simp only [hi,ite_false] at hy
    apply Prod.ext
    · simp only [anglesAt,hi,ite_false,Real.cos_two_pi_sub,Real.cos_arccos hx0 hx1]
    · simp only [anglesAt,hi,ite_false,Real.sin_two_pi_sub,Real.sin_arccos,hs,
        Real.sqrt_sq_eq_abs,abs_of_nonpos hy,neg_neg]

def angleBounds (i : Anchor) : Interval.Bounds :=
  if i = 0 then ⟨0,0⟩
  else if i.val ≤ 7 then (certificate i).angle
  else ⟨2*ScalarTrigInterval.piBounds.lo-(certificate i).angle.hi,
        2*ScalarTrigInterval.piBounds.hi-(certificate i).angle.lo⟩

theorem anglesAt_enclosed (z : Root.Vector) (hz : Root.IsRoot z) (i : Anchor) :
    Interval.Contains (angleBounds i) (anglesAt z i) := by
  by_cases hi0 : i = 0
  · subst i
    simp [angleBounds,anglesAt_zero,Interval.Contains]
  have hc := arccos_enclosed (certificate_valid i hi0) (anchor_x_enclosed z hz i)
  by_cases hi : i.val ≤ 7
  · simpa only [angleBounds,hi0,hi,ite_false,ite_true,anglesAt] using hc
  · have hp := ScalarTrigInterval.pi_contains
    simp only [angleBounds,hi0,hi,ite_false,anglesAt,Interval.Contains,
      Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
    constructor <;> linarith [hc.1,hc.2,hp.1,hp.2]

theorem alpha_bounds_check (e : Fin 105) :
    (MinorantData.pairs e).alphaLo ≤ (angleBounds (MinorantData.pairs e).right).lo-
      (angleBounds (MinorantData.pairs e).left).hi ∧
    (angleBounds (MinorantData.pairs e).right).hi-
      (angleBounds (MinorantData.pairs e).left).lo ≤ (MinorantData.pairs e).alphaHi := by
  fin_cases e <;> decide +kernel

theorem pair_alpha_enclosedAt (z : Root.Vector) (hz : Root.IsRoot z) (e : Fin 105) :
    ((MinorantData.pairs e).alphaLo : ℝ) ≤
      FullAngle.pairAngles MinorantData.pairs (anglesAt z) e ∧
    FullAngle.pairAngles MinorantData.pairs (anglesAt z) e ≤
      ((MinorantData.pairs e).alphaHi : ℝ) := by
  have hl := anglesAt_enclosed z hz (MinorantData.pairs e).left
  have hr := anglesAt_enclosed z hz (MinorantData.pairs e).right
  have hb := alpha_bounds_check e
  have hb0 : ((MinorantData.pairs e).alphaLo : ℝ) ≤
      ((angleBounds (MinorantData.pairs e).right).lo : ℝ)-
      ((angleBounds (MinorantData.pairs e).left).hi : ℝ) := by exact_mod_cast hb.1
  have hb1 : ((angleBounds (MinorantData.pairs e).right).hi : ℝ)-
      ((angleBounds (MinorantData.pairs e).left).lo : ℝ) ≤
      ((MinorantData.pairs e).alphaHi : ℝ) := by exact_mod_cast hb.2
  dsimp only [FullAngle.pairAngles]
  constructor <;> linarith [hl.1,hl.2,hr.1,hr.2]

noncomputable def gapsAt (z : Root.Vector) (i : Anchor) : ℝ :=
  anglesAt z (nextOwner i)-anglesAt z i+if i = 14 then 2*Real.pi else 0

def gapBounds (i : Anchor) : Interval.Bounds :=
  ⟨(angleBounds (nextOwner i)).lo-(angleBounds i).hi+
      if i = 14 then 2*ScalarTrigInterval.piBounds.lo else 0,
   (angleBounds (nextOwner i)).hi-(angleBounds i).lo+
      if i = 14 then 2*ScalarTrigInterval.piBounds.hi else 0⟩

theorem gapsAt_enclosed (z : Root.Vector) (hz : Root.IsRoot z) (i : Anchor) :
    Interval.Contains (gapBounds i) (gapsAt z i) := by
  have h0 := anglesAt_enclosed z hz i
  have h1 := anglesAt_enclosed z hz (nextOwner i)
  have hp := ScalarTrigInterval.pi_contains
  by_cases hi : i = 14
  · simp only [hi] at h0 h1
    simp only [gapBounds,gapsAt,hi,ite_true,Interval.Contains,
      Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,hp.1,hp.2]
  · simp only [gapBounds,gapsAt,hi,ite_false,add_zero,Interval.Contains,
      Rat.cast_sub]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]

theorem gapBounds_valid (i : Anchor) : 0 ≤ (gapBounds i).lo ∧
    (gapBounds i).hi ≤ FullAngle.gapCap := by
  fin_cases i <;> decide +kernel

theorem gapsAt_sum (z : Root.Vector) : ∑ i, gapsAt z i = 2*Real.pi := by
  have h1 : ∀ i : Anchor, gapsAt z i =
      (anglesAt z (nextOwner i) - anglesAt z i) + if i = 14 then 2 * Real.pi else 0 := fun _ => rfl
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hbij : ∑ i : Anchor, anglesAt z (nextOwner i) = ∑ i : Anchor, anglesAt z i := by
    refine Fintype.sum_equiv ⟨nextOwner, fun i => ⟨(i.val + 14) % 15, by omega⟩, ?_, ?_⟩ _ _ (fun _ => rfl)
    · intro i; ext; dsimp [nextOwner]; omega
    · intro i; ext; dsimp [nextOwner]; omega
  rw [hbij, sub_self, zero_add]

theorem gapsAt_fullDomain (z : Root.Vector) (hz : Root.IsRoot z) :
    FullAngle.FullDomain (gapsAt z) := by
  refine ⟨?_,gapsAt_sum z⟩
  intro i
  have hi := gapsAt_enclosed z hz i
  have hb := gapBounds_valid i
  have hb0 : (0 : ℝ) ≤ (gapBounds i).lo := by exact_mod_cast hb.1
  have hb1 : ((gapBounds i).hi : ℝ) ≤ FullAngle.gapCap := by exact_mod_cast hb.2
  exact ⟨hb0.trans hi.1,hi.2.trans hb1⟩

theorem angles_of_gapsAt (z : Root.Vector) : FullAngle.angles (gapsAt z) = anglesAt z := by
  ext i
  change (∑ k : Anchor, if 0 ≤ k.val ∧ k.val < i.val then gapsAt z k else 0) = anglesAt z i
  have hval : ∀ n (hn : n < 15),
      (∑ k : Anchor, if 0 ≤ k.val ∧ k.val < n then gapsAt z k else 0) = anglesAt z ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [anglesAt_zero]
    | succ m ih =>
      intro hm
      have hm' : m < 15 := by omega
      have hsplit : ∀ k : Anchor,
          (if 0 ≤ k.val ∧ k.val < m + 1 then gapsAt z k else 0) =
          (if 0 ≤ k.val ∧ k.val < m then gapsAt z k else 0) +
          (if k = ⟨m, hm'⟩ then gapsAt z k else 0) := by
        intro k
        by_cases hkm : k.val = m
        · have hk : k = ⟨m, hm'⟩ := Fin.ext hkm
          subst hk
          simp
        · have hk : k ≠ ⟨m, hm'⟩ := fun h => hkm (congrArg Fin.val h)
          by_cases hlt : k.val < m
          · have hlt1 : k.val < m + 1 := by omega
            simp [hk, hlt, hlt1]
          · have hlt1 : ¬ k.val < m + 1 := by omega
            simp [hk, hlt, hlt1]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [ih hm']
      have hne : (⟨m, hm'⟩ : Anchor) ≠ 14 := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hnext : nextOwner ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := by
        ext; dsimp [nextOwner]; omega
      simp [gapsAt, hne, hnext]
  exact hval i.val i.isLt

noncomputable def thetaStar : Anchor → ℝ := anglesAt Root.exactRoot

theorem thetaStar_zero : thetaStar 0 = 0 := anglesAt_zero Root.exactRoot

theorem root_anchors (i : Anchor) :
    (rootRealization Root.exactRoot).anchors i =
      (Real.cos (thetaStar i),Real.sin (thetaStar i)) :=
  anchors_eq_circle Root.exactRoot Root.exactRoot_isRoot i

theorem pair_alpha_enclosed (e : Fin 105) :
    ((MinorantData.pairs e).alphaLo : ℝ) ≤
      FullAngle.pairAngles MinorantData.pairs thetaStar e ∧
    FullAngle.pairAngles MinorantData.pairs thetaStar e ≤
      ((MinorantData.pairs e).alphaHi : ℝ) :=
  pair_alpha_enclosedAt Root.exactRoot Root.exactRoot_isRoot e

noncomputable def rootGaps : Anchor → ℝ := gapsAt Root.exactRoot

theorem rootGaps_fullDomain : FullAngle.FullDomain rootGaps :=
  gapsAt_fullDomain Root.exactRoot Root.exactRoot_isRoot

theorem angles_rootGaps : FullAngle.angles rootGaps = thetaStar :=
  angles_of_gapsAt Root.exactRoot

end DiskCovering.N27.Candidate.RootAngles
