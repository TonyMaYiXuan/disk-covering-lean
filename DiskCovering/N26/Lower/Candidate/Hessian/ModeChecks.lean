module

public import DiskCovering.N26.Lower.Candidate.Hessian.FrequencyIndex
public import DiskCovering.N26.Lower.Candidate.Hessian.Universal
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N26.Lower.Candidate.Hessian.FrequencyIndex
meta import DiskCovering.N26.Lower.Candidate.Hessian.Universal
meta import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open scoped BigOperators
open DiskCovering.Exact.Interval Energy.Harmonic.HarmonicFourier

abbrev Active := Fin 7380
def bucket (j : Active) : Bucket := j.castSucc
def record (j : Active) := modeArray.getD j.val default
def amp (j : Active) : ℚ := packedCoefficient (bucket j)
def alpha (j : Active) : Anchor → Int := pocket (record j)
def symbol (j : Active) (i : Anchor) : Fin 3 :=
  if (record j).positive.testBit i.val then 2
  else if (record j).negative.testBit i.val then 0 else 1
def value (c : Fin 3) : Int := (c.val:Int)-1
def digit (c : Fin 3) : Nat := if c=2 then 5 else if c=0 then 1 else 0
def tails (j : Active) (i : Anchor) : Int := ∑ k, if i<k then alpha j k else 0
def middle2 (j : Active) : Int :=
  let ts := (List.finRange 16).map (tails j)
  ts.foldl min 0 + ts.foldl max 0
def score (j : Active) : Int := ∑ i, (i.val:Int)*alpha j i
def centerRat (j : Active) : ℚ :=
  (37705402307/500000000000 : ℚ)*score j -
    (16*(37705402307/500000000000 : ℚ)-1)*(middle2 j)/2

def trigBox (s : Bool) (u : ℚ) : Bounds :=
  let q := Int.fract u
  let pair := if s then DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds q else DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds q
  ⟨pair.1,pair.2⟩

def coeffBox (s : Bool) (j : Active) : Bounds :=
  scaleBounds (trigBox s (centerRat j)) (if s then amp j else -(amp j))

def nearCheck (x : Int) (b : Bounds) : Bool :=
  decide ((x-1:ℚ)/10^11≤b.lo ∧ b.hi≤(x+1:ℚ)/10^11)

def tailsOK (j : Active) : Bool :=
  decide ((record j).width=1 ∨ (record j).width=2) &&
  decide (∀ i, 2*tails j i=middle2 j-(record j).width*value (symbol j i)) &&
  decide (∀ i : Anchor, ¬((record j).positive.testBit i.val=true ∧ (record j).negative.testBit i.val=true))

def amplitudeCheck (j : Active) : Bool :=
  let m := record j
  nearCheck m.cosine (coeffBox false j) && nearCheck m.sine (coeffBox true j) &&
    decide (|amp j| * (absUpper (trigBox false (centerRat j))*tailBound false m.width +
      absUpper (trigBox true (centerRat j))*tailBound true m.width) ≤ (m.error+1:ℚ)/10^11)

def rawCell (r k : Nat) (s : Bool) : Int :=
  let data := actual.tables.getD (25*r+k) (0,0)
  if s then data.2 else data.1

def Mx (r : Nat) (s : Bool) : Nat := ((List.range 25).map fun k => (rawCell r k s).natAbs).foldl max 0
def cost (j : Active) : Nat :=
  let m := record j
  Mx m.width false+Mx m.width true+2+m.cosine.natAbs+m.sine.natAbs+10^7

def tableKey (v : Fin 4 → Fin 3) : Nat := ∑ i, digit (v i)
def polarRat (s : Bool) (r : Nat) (v : Fin 4 → Fin 3) : ℚ :=
  ∑ k : Fin 5, monoCoeff s r k / (Nat.choose 4 k.val : ℚ) *
    ∑ a ∈ (Finset.univ : Finset (Fin 4)).powersetCard k.val,
      ∏ i ∈ a, (value (v i):ℚ)

def polarCheck (s : Bool) (r : Nat) (v : Fin 4 → Fin 3) : Bool :=
  decide (|(rawCell r (tableKey v) s:ℚ)/10^7-polarRat s r v|≤1/10^7 ∧
    (rawCell r (tableKey v) s).natAbs≤Mx r s)

/-- Tables store 65×9 possible integer centers, including unused centers.
    The numerical job reads those compact arrays once for the entire family. -/
def cachedCenter (i : Fin 65) (k : Fin 9) : ℚ :=
  (37705402307/500000000000 : ℚ)*((i.val:ℚ)-32) -
    (16*(37705402307/500000000000 : ℚ)-1)*((k.val:ℚ)-4)/2

def cCache (s : Bool) := DiskCovering.Exact.Certificate.FiniteTable.materialize (fun i k => trigBox s (cachedCenter i k))
def tailsCache (s : Bool) := Vector.ofFn fun i : Fin 2 => tailBound s (i.val+1)

def ci (j : Active) : Fin 65 := ⟨(score j+32).toNat%65,Nat.mod_lt _ (by decide)⟩
def ck (j : Active) : Fin 9 := ⟨(middle2 j+4).toNat%9,Nat.mod_lt _ (by decide)⟩
def ri (j : Active) : Fin 2 := ⟨((record j).width-1)%2,Nat.mod_lt _ (by decide)⟩

private theorem center_index : ∀ j : Active, cachedCenter (ci j) (ck j)=centerRat j ∧
    (ri j).val+1=(record j).width := by native_decide

def amplitudeBatch : Bool :=
  let c := cCache false
  let s := cCache true
  let tc := tailsCache false
  let ts := tailsCache true
  (List.finRange 7380).all fun j =>
    let row := record j
    let a := amp j
    let bc := c.get (ci j) (ck j)
    let bs := s.get (ci j) (ck j)
    nearCheck row.cosine (scaleBounds bc (-a)) && nearCheck row.sine (scaleBounds bs a) &&
      decide (|a| * (absUpper bc*tc.get (ri j)+absUpper bs*ts.get (ri j))≤(row.error+1:ℚ)/10^11)

private theorem amplitude_accepted : amplitudeBatch=true := by native_decide
private theorem tail_nonneg_checked : ∀ b : Bool, ∀ r : Fin 2,
    0 ≤ tailBound b (r.val+1) := by native_decide
private theorem mode_tail_checks : ∀ j, tailsOK j=true := by native_decide
private theorem mode_amplitude_checks (j : Active) : amplitudeCheck j=true := by
  have hh := List.all_eq_true.mp amplitude_accepted j (by simp)
  simpa only [amplitudeCheck,coeffBox,cCache,DiskCovering.Exact.Certificate.FiniteTable.materialize_get,tailsCache,
    DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,(center_index j).1,(center_index j).2,Bool.false_eq_true,ite_false,ite_true] using hh
private theorem universal_table_checks : ∀ s : Bool, ∀ r : Fin 2, ∀ v : Fin 4 → Fin 3,
    polarCheck s (r.val+1) v=true := by native_decide

theorem safety_paid : (∑ j, (cost j:Int)*(∑ i : Fin 15, (alpha j i.succ)^2)) + 10^12 ≤
    actual.safety := by native_decide

noncomputable section

private theorem trig_box_sound (s : Bool) (u : ℚ) :
    Contains (trigBox s u) (trig s (2*Real.pi*(u:ℝ))) := by
  let q := Int.fract u
  have hq : 0≤q ∧ q≤1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have eq : 2*Real.pi*(u:ℝ) = 2*Real.pi*(q:ℝ)+(⌊u⌋:ℝ)*(2*Real.pi) := by
    unfold q Int.fract
    push_cast
    ring
  rw [eq]
  cases s
  · simpa [trigBox,trig,q,Contains,Real.cos_add_int_mul_two_pi] using DiskCovering.Exact.Interval.RationalTrig.cosTurn_enclosed q hq
  · simpa [trigBox,trig,q,Contains,Real.sin_add_int_mul_two_pi] using DiskCovering.Exact.Interval.RationalTrig.sinTurn_enclosed q hq

theorem phase_eq (j : Active) (x : Anchor → ℝ) (hs : ∑ i, x i=1) :
    integerPhase (alpha j) (cappedAngles gapCap surplus x) =
      2*Real.pi*(centerRat j:ℝ) + (Real.pi*surplus*(record j).width)*
        (∑ i, x i*(value (symbol j i):ℝ)) := by
  have ht := mode_tail_checks j
  simp only [tailsOK,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hreal (i) : tail (fun k => (alpha j k:ℝ)) i =
      (middle2 j:ℝ)/2-((record j).width:ℝ)/2*(value (symbol j i):ℝ) := by
    have hh : (2:ℝ)*(tails j i:ℝ)=(middle2 j:ℝ)-(record j).width*(value (symbol j i):ℝ) := by
      exact_mod_cast ht.1.2 i
    change (∑ k, if i<k then (alpha j k:ℝ) else 0)=_
    unfold tails at hh
    push_cast at hh
    linarith
  have hp := phase_reduction (fun k => (alpha j k:ℝ)) x (fun i => (value (symbol j i):ℝ))
    gapCap surplus ((middle2 j:ℝ)/2) (record j).width hs hreal
  change Energy.Analytic.CosinePolynomial.phase _ _=_
  rw [hp]
  unfold centerRat score surplus gapCap
  push_cast
  ring

private theorem near_sound (v : Int) (b : Bounds) {x : ℝ} (hc : nearCheck v b=true) (hb : Contains b x) :
    |(v:ℝ)/10^11-x|≤1/10^11 := by
  unfold nearCheck at hc
  have h := of_decide_eq_true hc
  have l : ((v:ℝ)-1)/10^11 ≤ (b.lo:ℝ) := by exact_mod_cast h.1
  have u : (b.hi:ℝ) ≤ ((v:ℝ)+1)/10^11 := by exact_mod_cast h.2
  exact _root_.abs_le.mpr ⟨by linarith [hb.2],by linarith [hb.1]⟩

theorem mode_round (j : Active) :
    let m := record j
    let C := (amp j:ℝ)
    let θ := 2*Real.pi*(centerRat j:ℝ)
    |(m.cosine:ℝ)/10^11-(-C*Real.cos θ)|≤1/10^11 ∧
    |(m.sine:ℝ)/10^11-C*Real.sin θ|≤1/10^11 ∧
    |C| * (|Real.cos θ| * (tailBound false m.width:ℝ)+|Real.sin θ| * (tailBound true m.width:ℝ)) ≤
      (m.error+1:ℝ)/10^11 := by
  dsimp only
  have hg := mode_amplitude_checks j
  simp only [amplitudeCheck,Bool.and_eq_true,decide_eq_true_eq] at hg
  have hc := trig_box_sound false (centerRat j)
  have hs := trig_box_sound true (centerRat j)
  have hscale (s : Bool) : Contains (coeffBox s j)
      ((if s then (amp j:ℝ) else -(amp j:ℝ))*trig s (2*Real.pi*(centerRat j:ℝ))) := by
    unfold coeffBox
    have h := scaleBounds_contains (trig_box_sound s (centerRat j)) (if s then amp j else -(amp j))
    cases s <;> simpa [mul_comm] using h
  refine ⟨near_sound _ _ hg.1.1 (hscale false),near_sound _ _ hg.1.2 (hscale true),?_⟩
  have amplitude := (Rat.cast_le (K := ℝ)).mpr hg.2
  push_cast at amplitude
  refine le_trans ?_ amplitude
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have pos (s : Bool) : 0 ≤ (tailBound s (record j).width:ℝ) := by
    have qq : 0 ≤ tailBound s (record j).width := by
      rw [←(center_index j).2]
      exact tail_nonneg_checked s (ri j)
    exact_mod_cast qq
  exact add_le_add (mul_le_mul_of_nonneg_right (absUpper_sound hc) (pos false))
    (mul_le_mul_of_nonneg_right (absUpper_sound hs) (pos true))

end
end DiskCovering.N26.Lower.Candidate.Hessian

namespace DiskCovering.N26.Lower.Candidate.Hessian
open scoped BigOperators
open Energy.Simplex.QuarticSimplex

theorem width_ok (j : Active) : (record j).width=1 ∨ (record j).width=2 := by
  have ht := mode_tail_checks j
  simp only [tailsOK,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact ht.1.1

private theorem raw_key (m : Active) (t : Fin 4 → Anchor) :
    ([(t 0).val,(t 1).val,(t 2).val,(t 3).val].foldl (fun count i => count+
      (if (record m).positive.testBit i then 5 else 0)+(if (record m).negative.testBit i then 1 else 0)) 0) =
    tableKey (symbol m ∘ t) := by
  have ht := mode_tail_checks m
  simp only [tailsOK,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hd (i : Anchor) : digit (symbol m i) =
      (if (record m).positive.testBit i.val then 5 else 0) +
      (if (record m).negative.testBit i.val then 1 else 0) := by
    have got := ht.2 i
    cases hp : (record m).positive.testBit i.val <;> cases hn : (record m).negative.testBit i.val <;>
      simp [digit,symbol,hp,hn] at got ⊢
  simp [List.foldl,tableKey,Fin.sum_univ_succ,hd,Function.comp_apply]
  omega

theorem scale_for_tuple (j : Active) (t : Fin 4 → Anchor) :
    scaleFor actual (record j) [(t 0).val,(t 1).val,(t 2).val,(t 3).val] =
      (record j).cosine*rawCell (record j).width (tableKey (symbol j ∘ t)) false +
      (record j).sine*rawCell (record j).width (tableKey (symbol j ∘ t)) true -
      (record j).error*10000000 := by
  unfold scaleFor
  rw [raw_key j t]
  simp [rawCell]

noncomputable section

def directionSymbol (j : Active) (i : Anchor) : ℝ := value (symbol j i)

theorem polar_value (b : Bool) (j : Active) (t : Fin 4 → Anchor) :
    (polarRat b (record j).width (symbol j ∘ t):ℝ)=
      polar (directionSymbol j) (fun k => (monoCoeff b (record j).width k:ℝ)) t := by
  unfold polarRat polar Energy.Simplex.QuarticSimplex.monomial directionSymbol
  push_cast
  rfl

private theorem natAbs_real (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  calc
    _ = ((n.natAbs : ℤ) : ℝ) := (Int.cast_natCast n.natAbs).symm
    _ = _ := by rw [Int.natCast_natAbs,Int.cast_abs]

private theorem polar_bounds (b : Bool) (j : Active) (t : Fin 4 → Anchor) :
    let V := symbol j ∘ t
    let r := (record j).width
    |(rawCell r (tableKey V) b:ℝ)/10^7 -
      polar (directionSymbol j) (fun k => (monoCoeff b r k:ℝ)) t|≤1/10^7 ∧
    |(rawCell r (tableKey V) b:ℝ)|≤(Mx r b:ℝ) := by
  let f := symbol j ∘ t
  let r := (record j).width
  have w : r=1 ∨ r=2 := width_ok j
  have g : polarCheck b r f=true := by
    rcases w with hw|hw <;> rw [hw]
    · exact universal_table_checks b 0 f
    · exact universal_table_checks b 1 f
  unfold polarCheck at g
  have hi := of_decide_eq_true g
  dsimp only
  rw [←polar_value b j t]
  constructor
  · have h := (Rat.cast_le (K := ℝ)).mpr hi.1
    push_cast at h
    exact h
  · have h : ((rawCell r (tableKey f) b).natAbs : ℝ) ≤ (Mx r b : ℝ) := by
      exact_mod_cast hi.2
    rw [natAbs_real] at h
    exact h

def coarse (j : Active) (t : Fin 4 → Anchor) : ℝ :=
  (scaleFor actual (record j) [(t 0).val,(t 1).val,(t 2).val,(t 3).val]:ℝ)/10^18

/-- The scalar actual table, averaged over the quartic polarization,
    bounds its true signed Fourier cosine at every simplex point. -/
theorem one_mode (j : Active) (x : Anchor → ℝ) (hx : ∀ i, 0≤x i) (hs : ∑ i, x i=1) :
    average x (coarse j) - (cost j:ℝ)/10^18 ≤
      -(amp j:ℝ)*Real.cos (Energy.Harmonic.HarmonicFourier.integerPhase (alpha j) (cappedAngles gapCap surplus x)) := by
  let m := record j
  let C := (amp j:ℝ)
  let μ := 2*Real.pi*(centerRat j:ℝ)
  let y := ∑ i, x i*directionSymbol j i
  let q := fun b : Bool => fun k : Fin 5 => (monoCoeff b m.width k:ℝ)
  let P := fun b : Bool => ∑ k : Fin 5, q b k*y^k.val
  let E := (m.error:ℝ)/10^11
  let L := ((Mx m.width false:ℝ)+(Mx m.width true:ℝ)+2+|(m.cosine:ℝ)|+|(m.sine:ℝ)|)/10^18
  have z (i : Anchor) : |directionSymbol j i|≤1 := by
    unfold directionSymbol value
    generalize symbol j i=c
    fin_cases c <;> norm_num
  have hY : |y|≤1 := phase_coordinate_bound x _ hx hs z
  obtain ⟨hr,hi,he⟩ := mode_round j
  have round (t : Fin 4 → Anchor) :
      coarse j t-L ≤ (-C*Real.cos μ)*polar (directionSymbol j) (q false) t +
        (C*Real.sin μ)*polar (directionSymbol j) (q true) t - E := by
    let k := tableKey (symbol j ∘ t)
    obtain ⟨pc,mc⟩ := polar_bounds false j t
    obtain ⟨ps,ms⟩ := polar_bounds true j t
    have hh := rounding_lower m.cosine m.sine (rawCell m.width k false) (rawCell m.width k true)
      (Mx m.width false) (Mx m.width true) (-C*Real.cos μ) (C*Real.sin μ)
      (polar (directionSymbol j) (q false) t) (polar (directionSymbol j) (q true) t)
      hr hi pc ps mc ms
    unfold coarse
    rw [scale_for_tuple]
    push_cast
    change _-L≤_
    dsimp [L,E,k,m] at hh ⊢
    linarith
  have averaged := average_mono x hx _ _ round
  simp only [average_sub,average_add,average_smul,average_const x hs,polar_representation x _ hs] at averaged
  change average x (coarse j)-L ≤ _ at averaged
  have hc := universal_error false m.width (width_ok j) y hY
  have ht := universal_error true m.width (width_ok j) y hY
  have rem := phase_remainder C μ ((Real.pi*surplus*m.width)*y) (P false) (P true)
    (tailBound false m.width) (tailBound true m.width) hc ht
  have eqc : (cost j:ℝ)/10^18=L+1/10^11 := by
    dsimp [cost,L,m]
    push_cast
    rw [natAbs_real,natAbs_real]
    ring
  rw [eqc,phase_eq j x hs]
  dsimp [q,P,C,μ,E,y,m,directionSymbol] at he averaged rem ⊢
  linarith

end
end DiskCovering.N26.Lower.Candidate.Hessian
