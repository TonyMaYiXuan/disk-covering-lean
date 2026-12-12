module

public import DiskCovering.N27.Lower.Classification.OneDeepFamilyActual
meta import DiskCovering.N27.Lower.Classification.OneDeepFamilyActual
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Part00
meta import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Part00
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Neighbor.Row00
meta import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Neighbor.Row00
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Neighbor.Row01
meta import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Neighbor.Row01

@[expose] public section


/-! The original neighbor price and the complete no-star nonneighbor
price on the same radial domain.  Only the star summand differs.  The
two actual interval forests retain every radial endpoint and every
possible physical eccentricity; these are not sample-point bounds. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepNeighborPrices
open DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepPriceChecker DiskCovering.N27.Lower.Classification.OneDeepFamily DiskCovering.Exact.Interval

def original : Fin 2 → Row :=
  ![DiskCovering.N27.Lower.Classification.OneDeepRows.rows 0,(OneDeepFamilyData.Fifteen.families 0).offer 0]

def stripped (i : Fin 2) : Family := OneDeepFamilyData.Neighbor.families i
def neighborLimit (i : Fin 2) : ℚ := (original i).singleLimit
def nonneighborLimit (i : Fin 2) : ℚ := (stripped i).limits 0
def auxiliaryLimit (i : Fin 2) : ℚ := (stripped i).auxiliaryLimit

theorem stripped_certificate (i : Fin 2) :
    ∃ c : DiskCovering.N27.Lower.Classification.OneDeepFamily.Certificate,c.check (stripped i)=true := by
  fin_cases i
  · exact OneDeepFamilyData.Neighbor.Row00.exists_certificate
  · exact OneDeepFamilyData.Neighbor.Row01.exists_certificate

def metadataCheck : Bool := decide (∀ i : Fin 2,
  (original i).analyticCheck=true ∧
  (original i).low=0 ∧ (original i).high=eccentricity ∧
  (original i).mixSingle=0 ∧
  (stripped i).base.low=0 ∧ (stripped i).base.high=eccentricity ∧
  (stripped i).active 0=true ∧ (stripped i).mixes 0=0 ∧
  (stripped i).base.star=0 ∧
  (stripped i).base.radial=(original i).radial ∧
  (stripped i).base.outer=(original i).outer ∧
  (stripped i).base.outerLimit=(original i).outerLimit ∧
  0≤(original i).outerLimit ∧ 0≤auxiliaryLimit i ∧
  nonneighborLimit i<neighborLimit i)

theorem metadata_check : metadataCheck=true := by native_decide

theorem original_analytic (i : Fin 2) : (original i).analyticCheck=true :=
  ((of_decide_eq_true metadata_check) i).1

theorem original_band (i : Fin 2) : (original i).low=0 ∧ (original i).high=eccentricity :=
  ⟨((of_decide_eq_true metadata_check) i).2.1,((of_decide_eq_true metadata_check) i).2.2.1⟩

theorem original_mix (i : Fin 2) : (original i).mixSingle=0 :=
  ((of_decide_eq_true metadata_check) i).2.2.2.1

theorem stripped_band (i : Fin 2) :
    (stripped i).base.low=0 ∧ (stripped i).base.high=eccentricity :=
  ⟨((of_decide_eq_true metadata_check) i).2.2.2.2.1,
    ((of_decide_eq_true metadata_check) i).2.2.2.2.2.1⟩

theorem stripped_fields (i : Fin 2) :
    (stripped i).active 0=true ∧ (stripped i).mixes 0=0 ∧
    (stripped i).base.star=0 ∧
    (stripped i).base.radial=(original i).radial ∧
    (stripped i).base.outer=(original i).outer ∧
    (stripped i).base.outerLimit=(original i).outerLimit := by
  fin_cases i <;> decide +kernel

theorem nonnegative (i : Fin 2) :
    (0 : ℝ)≤(original i).outerLimit ∧ (0 : ℝ)≤auxiliaryLimit i := by
  have h : 0≤(original i).outerLimit ∧ 0≤auxiliaryLimit i := by
    fin_cases i <;> decide +kernel
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem saving_pos (i : Fin 2) : (nonneighborLimit i : ℝ)<neighborLimit i := by
  have h : nonneighborLimit i<neighborLimit i := by
    fin_cases i <;> decide +kernel
  exact_mod_cast h

theorem original_joint (i : Fin 2) {o t s v : ℝ}
    (ho : Contains ownerBox o) (ht : (shellLower : ℝ)≤t)
    (hv : 0≤v ∧ v≤(eccentricity : ℝ)) (hs : 0<s)
    (htriangle : |t-s|≤v) (hrods : o≤t+2) :
    jointValue (original i) 1 o t s v<(neighborLimit i : ℝ) := by
  fin_cases i
  · have hb : ((original 0).low : ℝ) ≤ v ∧ v ≤ ((original 0).high : ℝ) := by
      rwa [(original_band 0).1, (original_band 0).2, Rat.cast_zero]
    have h := DiskCovering.N27.Lower.Classification.OneDeepForests.joint 0 (m := 1) (Or.inl rfl) ho ht hb hs htriangle hrods
    rw [limit, ite_eq_left (rfl : (1 : Nat) = 1)] at h
    exact h
  · obtain ⟨c,hc⟩ := OneDeepFamilyData.Fifteen.Row00.exists_certificate
    have hb : ((original 1).low : ℝ) ≤ v ∧ v ≤ ((original 1).high : ℝ) := by
      rwa [(original_band 1).1, (original_band 1).2, Rat.cast_zero]
    exact c.joint hc 0 (by rfl) ho ht hb hs htriangle hrods

theorem original_value (i : Fin 2) (o t s v : ℝ) :
    jointValue (original i) 1 o t s v=
      DiskCovering.N27.Lower.Classification.OneDeepMass.endpoint o t+radialValue (original i).radial t+
        ((original i).star : ℝ)*DiskCovering.Geometry.Circle.HarmonicCircleMass.capMass
          (original i).linear (original i).quadratic t s (v^2)+ownerValue (original i) o := by
  unfold jointValue mix
  rw [ite_eq_left (rfl : (1 : Nat) = 1), original_mix]
  simp only [Rat.cast_zero, sub_zero, one_mul, zero_mul, add_zero, Nat.cast_one, div_one]

theorem stripped_value (i : Fin 2) (o t s v : ℝ) :
    jointValue ((stripped i).offer 0) 1 o t s v=
      DiskCovering.N27.Lower.Classification.OneDeepMass.endpoint o t+radialValue (original i).radial t+ownerValue (original i) o := by
  have h := stripped_fields i
  unfold jointValue
  rw [mix_offer, h.2.1]
  simp only [h.2.2.1, OneDeepFamily.Family.offer, Rat.cast_zero, sub_zero, one_mul, zero_mul,
    add_zero, Nat.cast_one, div_one, h.2.2.2.1, ownerValue, h.2.2.2.2.1]

theorem no_star_joint (i : Fin 2) {o t s v : ℝ}
    (ho : Contains ownerBox o) (ht : (shellLower : ℝ)≤t)
    (hv : 0≤v ∧ v≤(eccentricity : ℝ)) (hs : 0<s)
    (htriangle : |t-s|≤v) (hrods : o≤t+2) :
    DiskCovering.N27.Lower.Classification.OneDeepMass.endpoint o t+radialValue (original i).radial t+ownerValue (original i) o<
      (nonneighborLimit i : ℝ) := by
  obtain ⟨c,hc⟩ := stripped_certificate i
  have h := c.joint hc 0 (stripped_fields i).1 ho ht
    (by rw [(stripped_band i).1,(stripped_band i).2]; simpa using hv) hs htriangle hrods
  rw [show DiskCovering.N27.Lower.Classification.OneDeepFamily.multiplicity (0 : Fin 4) = 1 from rfl, stripped_value] at h
  exact h

theorem outer_price (i : Fin 2) {o : ℝ} (ho : Contains ownerBox o) :
    ownerValue (original i) o<((original i).outerLimit : ℝ) := by
  obtain ⟨c,hc⟩ := stripped_certificate i
  have h := c.outer_price hc ho
  simpa only [ownerValue,(stripped_fields i).2.2.2.1,
    (stripped_fields i).2.2.2.2.1,(stripped_fields i).2.2.2.2.2] using h

theorem auxiliary_price (i : Fin 2) {t : ℝ} (ht : 0<t) :
    radialValue (original i).radial t≤(auxiliaryLimit i : ℝ) := by
  obtain ⟨c,hc⟩ := stripped_certificate i
  have h := c.auxiliary_price hc ht
  simpa only [auxiliaryLimit,(stripped_fields i).2.2.2.1] using h

def total (i : Fin 2) (B k degree a : ℕ) : ℚ :=
  degree*neighborLimit i+((k : ℚ)-degree)*nonneighborLimit i+
    ((B : ℚ)-k)*(original i).outerLimit+a*auxiliaryLimit i

def budgetCheck : Bool := decide
  ((∀ d : Fin 10,d.val≤7 → total 0 16 9 d.val 0<piLower*(original 0).totalMass) ∧
   (∀ d : Fin 10,d.val≤6 → total 0 16 9 d.val 1<piLower*(original 0).totalMass) ∧
   (∀ d : Fin 11,d.val≤8 → total 1 15 10 d.val 1<piLower*(original 1).totalMass))

theorem budget_check : budgetCheck=true := by native_decide

end DiskCovering.N27.Lower.Classification.OneDeepNeighborPrices
