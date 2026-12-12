module

public import DiskCovering.N29.Lower.B17.K11.Chart
public import DiskCovering.Geometry.Circle.HarmonicCapEnvelope
meta import DiskCovering.N29.Lower.B17.K11.Chart

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open Exact.Interval Geometry.Circle.HarmonicCircleMass DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open scoped BigOperators Classical

def amplitude : ℚ := m 1+m 2
def linearPart : ℚ := (-2*m 1-(5/2)*m 2)/amplitude
def quadraticPart : ℚ := (m 1+(3/2)*m 2)/amplitude
def invRange (S : Bounds) : Bounds := ⟨S.hi⁻¹,S.lo⁻¹⟩
def radicalIn (S : Bounds) : Bounds := ⟨1-S.hi^2/4,1-S.lo^2/4⟩
def radical (S : Bounds) : Bounds := ⟨lowerRoot (radicalIn S).lo,lowerRoot (radicalIn S).hi+1/rootScale⟩
def tSquared (B : Bounds) := mulBounds B B
def yLow (T S : Bounds) := tSquared (subBounds T S)
def momentBr (T S Y : Bounds) : Bounds :=
  let z := scaleBounds (mulBounds (subBounds (subBounds (tSquared T) (tSquared S)) Y) (invRange S)) (1/2)
  addBounds (scaleBounds z linearPart) (scaleBounds (mulBounds S (subBounds (tSquared z) (scaleBounds Y (1/2)))) quadraticPart)
def endpointMax (T S Y : Bounds) : ℚ :=
  amplitude*(proposeAngle (S.lo/2)+(mulBounds (radical S) (momentBr T S Y)).hi)
def momentLeaf (T S : Bounds) (cap : ℚ) : Bool :=
  decide (0<S.lo ∧ S.hi≤2 ∧ CheckSqrt (radicalIn S) (radical S) ∧
    endpointMax T S (yLow T S)≤cap ∧ endpointMax T S (pointBounds (eccentricity^2))≤cap) &&
  Exact.Interval.InverseTrigUpper.acosCheck (S.lo/2) (proposeAngle (S.lo/2))
def momentRun (T : Bounds) (cap : ℚ) (S : Bounds) : ℕ → Bool
  | 0 => momentLeaf T S cap
  | k+1 => momentLeaf T S cap || (momentRun T cap (Geometry.Circle.HarmonicCapTree.leftHalf S) k && momentRun T cap (Geometry.Circle.HarmonicCapTree.rightHalf S) k)

noncomputable section
theorem combine (t s y : ℝ) : markPay t s y=(amplitude:ℝ)*capMass linearPart quadraticPart t s y := by
  have sum : (amplitude:ℝ) = (m 1:ℝ)+(m 2:ℝ) := by
    unfold amplitude
    rw [Rat.cast_add]
  have nonzero : (amplitude:ℝ) ≠ 0 := by
    change ((((279412533:ℚ)/10^8)+((170031312:ℚ)/10^8):ℚ):ℝ) ≠ 0
    norm_num
  have linear : (amplitude:ℝ)*(linearPart:ℝ) = -2*(m 1:ℝ)-(5/2)*(m 2:ℝ) := by
    unfold linearPart
    rw [Rat.cast_div,mul_div_cancel₀ _ nonzero]
    push_cast
    norm_num
  have quadratic : (amplitude:ℝ)*(quadraticPart:ℝ) = (m 1:ℝ)+(3/2)*(m 2:ℝ) := by
    unfold quadraticPart
    rw [Rat.cast_div,mul_div_cancel₀ _ nonzero]
    push_cast
    norm_num
  unfold markPay capMass
  generalize Real.arccos (s/2) = a
  generalize Real.sqrt (1-s^2/4) = b
  generalize (t^2-s^2-y)/(2*s) = z
  linear_combination -a*sum-b*z*linear-b*s*(z^2-y/2)*quadratic

theorem bracket_cover {T S Y : Bounds} {t s y : ℝ} (pos : 0<S.lo)
    (ht : Contains T t) (hs : Contains S s) (hy : Contains Y y) :
    let z := (t^2-s^2-y)/(2*s)
    Contains (momentBr T S Y) ((linearPart:ℝ)*z+(quadraticPart:ℝ)*s*(z^2-y/2)) := by
  have inv := Exact.Interval.inv (c:=invRange S) ⟨Or.inl pos,le_rfl,le_rfl⟩ hs
  have zz := scaleBounds_contains (mulBounds_contains (subBounds_contains (subBounds_contains
    (mulBounds_contains ht ht) (mulBounds_contains hs hs)) hy) inv) (1/2)
  have zz' : Contains (scaleBounds (mulBounds (subBounds (subBounds (tSquared T) (tSquared S)) Y) (invRange S)) (1/2)) ((t^2-s^2-y)/(2*s)) := by
    have eq : (t^2-s^2-y)/(2*s) = (t*t-s*s-y)*s⁻¹*((1/2:ℚ):ℝ) := by
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev,pow_two]
      ring
    rw [eq]
    exact zz
  have row := addBounds_contains (scaleBounds_contains zz' linearPart) (scaleBounds_contains (mulBounds_contains hs
    (subBounds_contains (mulBounds_contains zz' zz') (scaleBounds_contains hy (1/2)))) quadraticPart)
  dsimp only
  convert row using 1
  · rfl
  · push_cast
    ring

theorem moment_sound {T S : Bounds} {cap : ℚ} {t s y : ℝ} (k : ℕ) (ok : momentRun T cap S k=true)
    (ht : Contains T t) (hs : Contains S s) (low : (t-s)^2≤y) (high : y≤(eccentricity:ℝ)^2) :
    markPay t s y≤(cap:ℝ) := by
  have amp : 0<(amplitude:ℝ) := by
    change 0 < ((((279412533:ℚ)/10^8)+((170031312:ℚ)/10^8):ℚ):ℝ)
    norm_num
  have leaf {B : Bounds} (ck : momentLeaf T B cap=true) (hs : Contains B s) : markPay t s y≤(cap:ℝ) := by
    obtain ⟨raw,test⟩ := Bool.and_eq_true_iff.mp ck
    obtain ⟨bp,_,root,lower,upper⟩ := of_decide_eq_true raw
    have sl : 0<(B.lo:ℝ) := by exact_mod_cast bp
    have sp := sl.trans_le hs.1
    have sq := Exact.Interval.sqrt root (x:=1-s^2/4) (by
      constructor <;> dsimp [radicalIn] <;> push_cast <;> nlinarith only [pow_le_pow_left₀ sl.le hs.1 2,pow_le_pow_left₀ sp.le hs.2 2])
    have ac := Exact.Interval.InverseTrigUpper.acos_sound test (x:=s/2) (by push_cast;linarith only [hs.1])
    have endAt {Y : Bounds} {v : ℝ} (bound : endpointMax T B Y≤cap) (hv : Contains Y v) :
        capMass linearPart quadraticPart t s v≤(cap:ℝ)/(amplitude:ℝ) := by
      have br := bracket_cover bp ht hs hv
      have prod := (mulBounds_contains sq br).2
      have top : (amplitude:ℝ)*((proposeAngle (B.lo/2):ℝ)+(mulBounds (radical B) (momentBr T B Y)).hi)≤(cap:ℝ) := by
        have castBound := Rat.cast_le (K:=ℝ).mpr bound
        unfold endpointMax at castBound
        push_cast at castBound
        exact castBound
      apply (le_div_iff₀ amp).mpr
      calc
        _=(amplitude:ℝ)*capMass linearPart quadraticPart t s v := mul_comm _ _
        _≤_ := (mul_le_mul_of_nonneg_left (add_le_add ac prod) amp.le).trans top
    have lowBound := endAt lower (show Contains (yLow T B) ((t-s)^2) by
      simpa only [yLow,tSquared,pow_two] using
        (mulBounds_contains (subBounds_contains ht hs) (subBounds_contains ht hs)))
    have highBound := endAt upper (show Contains (pointBounds (eccentricity^2)) ((eccentricity:ℝ)^2) by
      rw [←Rat.cast_pow]
      exact pointBounds_contains (eccentricity^2))
    have total := Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints
      (by
        change 0 ≤ (((((279412533:ℚ)/10^8)+(3/2)*((170031312:ℚ)/10^8))/
          (((279412533:ℚ)/10^8)+((170031312:ℚ)/10^8)):ℚ):ℝ)
        norm_num) sp ⟨low,high⟩ lowBound highBound
    rw [combine,mul_comm (amplitude:ℝ) _];exact (le_div_iff₀ amp).mp total
  induction k generalizing S with
  | zero => exact leaf ok hs
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ok with stop|both
    · exact leaf stop hs
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
    rcases Geometry.Circle.HarmonicCapTree.midpoint_cases hs with l|r
    · exact ih left l
    · exact ih right r
end
def markedProbe : FaceBox := ⟨⟨3699/1000,3701/1000⟩,⟨2099/1000,2101/1000⟩,
  ⟨2099/1000,2101/1000⟩,⟨179/1000,181/1000⟩,⟨-181/1000,-179/1000⟩⟩
def shellCap (B : Bounds) := w 0*bound B 0+w 1*bound B 1
def shellCheck (p q : Bool) (B : FaceBox) (cap low : ℚ) (depth : ℕ) : Bool :=
  decide ((∀ i : Fin 2,(angleRow B.old (R (i.castAdd 1))).check B.old (R (i.castAdd 1))=true) ∧
    low≤cost 1+(potBox q B.new B.hold B.angleNew).lo-(potBox p B.old B.hold B.angleOld).hi-
      shellCap B.old-(if p then cap else 0)) &&
    (if p then momentRun B.old cap ⟨B.old.lo-eccentricity,2⟩ depth else true)

theorem marked_probe_run : shellCheck true true markedProbe (11/10) (7/10) 5=true := by native_decide

noncomputable section
def shellLocal (p q : Bool) (h v w u z t y : ℝ) : ℝ :=
  (cost 1:ℝ)+pot q w h z-pot p v h u-shellPay v-(if p then markPay v t y else 0)

theorem shell_sound {p q : Bool} {B : FaceBox} {cap low : ℚ} {depth : ℕ}
    (ck : shellCheck p q B cap low depth=true) {h v w u z t y : ℝ}
    (hv : Contains B.old v) (hw : Contains B.new w) (hh : Contains B.hold h)
    (hu : Contains B.angleOld u) (hz : Contains B.angleNew z)
    (physical : p=true → (B.old.lo:ℝ)-(eccentricity:ℝ)≤t ∧ t≤2 ∧ (v-t)^2≤y ∧ y≤(eccentricity:ℝ)^2) :
    (low:ℝ)≤shellLocal p q h v w u z t y := by
  obtain ⟨rr,run⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨rows,raw⟩ := of_decide_eq_true rr
  have e0 := mul_le_mul_of_nonneg_left ((angleRow B.old (R 0)).sound (rows 0) hv)
    (show 0≤(SeventeenEleven.w 0:ℝ) by exact_mod_cast (price_checks.1 0).1)
  have e1 := mul_le_mul_of_nonneg_left ((angleRow B.old (R 1)).sound (rows 1) hv)
    (show 0≤(SeventeenEleven.w 1:ℝ) by exact_mod_cast (price_checks.1 1).1)
  have pay : shellPay v≤(shellCap B.old:ℝ) := by
    unfold shellPay shellCap bound; push_cast; exact add_le_add e0 e1
  have old := (pot_cover p hv hh hu).2
  have new := (pot_cover q hw hh hz).1
  have mark : (if p then markPay v t y else 0)≤((if p then cap else 0:ℚ):ℝ) := by
    cases p with
    | false => simp
    | true =>
      obtain ⟨a,b,c,d⟩ := physical rfl
      apply moment_sound depth run hv (show Contains ⟨B.old.lo-eccentricity,2⟩ t by
        constructor
        · change ((B.old.lo-eccentricity:ℚ):ℝ)≤t
          push_cast
          simpa only [eccentricity,Rat.cast_sub,Rat.cast_ofNat] using a
        · exact_mod_cast b) c d
  have money : (low:ℝ)≤(cost 1:ℝ)+(potBox q B.new B.hold B.angleNew).lo-
      (potBox p B.old B.hold B.angleOld).hi-(shellCap B.old:ℝ)-((if p then cap else 0:ℚ):ℝ) := by exact_mod_cast raw
  unfold shellLocal
  linarith only [old,new,pay,mark,money]
end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
