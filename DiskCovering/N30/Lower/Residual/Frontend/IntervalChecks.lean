module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
public import DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier
public import DiskCovering.N30.Lower.Geometry.DeepGraphClassification

@[expose] public section

/-!
Computable `FixedIv` / `Int` K1 frontend checkers, kernel-verified certificates
(`decide +kernel`) at the certified `30`-disk scale `U_30 = 218039432 / 10^9`,
and the Milestone 3 Master Reduction theorem (`no_strict_cover_of_k3_k4_k5`)
reducing `NoStrictCover 30 radius` cleanly to the five Milestone 4 combinatorial
residual regimes (with all `21` candidate leaves already closed by
`Frontend.CandidateExit`).

Certified pure-kernel frontend suites included:
- `OB1` / `OB3` origin-block winding exclusions (`checkOB1U30_ok`, `checkOB3WindingU30_ok`),
- `deep_star_deg_cap` global deficit & degree caps (`checkDeepStarBudgetU30_ok`),
- `ooo_pure_angle_cap` `14` angle-impossible rows, `10` `p = 0` area rows, and
  complete frontier coverage (`checkOOOAngleFrontier_ok`, `checkOOOP0AreaRows_ok`,
  `checkOOOFrontierComplete_ok`),
- `three_edge_cap` all `35` `s ≤ 2` (`s ≤ 1` on `B = 15`) rows across `B = 15..19`
  (`checkThreeEdgeDomainU30_ok`, `checkThreeEdgeCapAll35_ok`),
- `short_sep_two_leaf` (`C_12..C_15`, `B = 16` two-leaf pairs, `B = 17` §5.1),
  `three_span16`, `gap2` Branch 3, and `open_chain` `Lemma 2A` `s ≥ 2` margins.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks

open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.Proof (NoStrictCover)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 ResidualTarget ResidualExcluded no_strict_cover_of_residual)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge (scaledPolarGap)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 C1 capCharge)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
  (MatchesCandidateLeaf candidate_leaf_excluded)
open DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier
  (D1RingLeafCert D1RingRealization checkD1SlabPartition d1_slab_partition_excluded)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification
  (a0Iv a0Iv_contains sqrt3Iv sqrt3Iv_contains starDeficit starDeficitLo
   starDeficitLo_sound ob3CoreWindingRHS ob3_winding_exclusion
   ooo_angle_cap_impossible open_chain_s_ge_two_exclusion)

/-! ### Section 1: Kernel-Fast Post-Checked Square Root & Witnessed `arcsin` -/

/-- Structural-recursion integer Heron square-root heuristic (untrusted;
`fastSqrt` verifies exact `l² ≤ a.lo * S` and `a.hi * S ≤ h²`). -/
def heronAux : Nat → Int → Int → Int
  | 0, _, g => g
  | k + 1, n, g =>
      if g ≤ 0 then 1
      else heronAux k n ((g + n / g) / 2)

/-- Pure-kernel post-checked square root on `FixedIv` (zero `Nat.sqrt`). -/
def fastSqrt (a : FixedIv) : Option FixedIv :=
  if a.lo < 0 || a.hi < a.lo then none
  else
    let ls := a.lo * S
    let hs := a.hi * S
    let gl := if a.lo == 0 then 0 else heronAux 26 ls (max 1 ((a.lo + S) / 2))
    let gh := if a.hi == 0 then 0 else heronAux 26 hs (max 1 ((a.hi + S) / 2))
    let l := if gl * gl ≤ ls then gl else if (gl - 1) * (gl - 1) ≤ ls then gl - 1 else max 0 (gl - 4)
    let h := if hs ≤ gh * gh then gh else if hs ≤ (gh + 1) * (gh + 1) then gh + 1 else gh + 4
    if 0 ≤ l && l ≤ h && l * l ≤ ls && hs ≤ h * h then
      some ⟨l, h⟩
    else none

/-- Witness-verified `arcsin` interval using `FixedIv.certAsinLo` and `certAsinHi`. -/
def certAsinIv (yIv : FixedIv) (lo hi : Int) : Option FixedIv :=
  if -S ≤ yIv.lo && yIv.lo ≤ yIv.hi && yIv.hi ≤ S && lo ≤ hi &&
     FixedIv.certAsinLo yIv.lo lo && FixedIv.certAsinHi yIv.hi hi then
    some ⟨lo, hi⟩
  else none

theorem fastSqrt_contains {a r : FixedIv} {x : ℝ}
    (h : fastSqrt a = some r) (hx : a.Contains x) :
    r.Contains (Real.sqrt x) ∧ 0 ≤ x := by
  unfold fastSqrt at h
  by_cases hbad : (a.lo < 0 || a.hi < a.lo) = true
  · simp [hbad] at h
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
  set ls := a.lo * S
  set hs := a.hi * S
  set gl := if a.lo == 0 then 0 else heronAux 26 ls (max 1 ((a.lo + S) / 2))
  set gh := if a.hi == 0 then 0 else heronAux 26 hs (max 1 ((a.hi + S) / 2))
  set l := if gl * gl ≤ ls then gl else if (gl - 1) * (gl - 1) ≤ ls then gl - 1 else max 0 (gl - 4)
  set h' := if hs ≤ gh * gh then gh else if hs ≤ (gh + 1) * (gh + 1) then gh + 1 else gh + 4
  by_cases hok : (0 ≤ l && l ≤ h' && l * l ≤ ls && hs ≤ h' * h') = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hnot : ¬ (a.lo < 0 ∨ a.hi < a.lo) := by simpa [Bool.or_eq_true] using hbad
    have halo0 : 0 ≤ a.lo := not_lt.mp (fun hc => hnot (Or.inl hc))
    have hx0 : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast halo0) S_pos_real.le) hx.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hl0, _⟩, hls⟩, hhs⟩
    have hl0R : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl0
    have hh0R : (0 : ℝ) ≤ (h' : ℝ) := by exact_mod_cast (hl0.trans (by omega : l ≤ h'))
    have hlsR : (l : ℝ) ^ 2 ≤ (a.lo : ℝ) * (S : ℝ) := by
      have : (l * l : Int) ≤ a.lo * S := hls
      have hcast : ((l * l : Int) : ℝ) ≤ ((a.lo * S : Int) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hhsR : (a.hi : ℝ) * (S : ℝ) ≤ (h' : ℝ) ^ 2 := by
      have : a.hi * S ≤ h' * h' := hhs
      have hcast : ((a.hi * S : Int) : ℝ) ≤ ((h' * h' : Int) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hxm := (FixedIv.contains_iff_mul a x).mp hx
    have hS2 : ((S : ℝ) * Real.sqrt x) ^ 2 = (S : ℝ) * ((S : ℝ) * x) := by
      rw [mul_pow, Real.sq_sqrt hx0]; ring
    have hlo_sq : (l : ℝ) ^ 2 ≤ ((S : ℝ) * Real.sqrt x) ^ 2 := by
      rw [hS2]; nlinarith [S_pos_real, hxm.1]
    have hhi_sq : ((S : ℝ) * Real.sqrt x) ^ 2 ≤ (h' : ℝ) ^ 2 := by
      rw [hS2]; nlinarith [S_pos_real, hxm.2]
    have hnn : 0 ≤ (S : ℝ) * Real.sqrt x := mul_nonneg S_pos_real.le (Real.sqrt_nonneg x)
    refine ⟨(FixedIv.contains_iff_mul _ _).mpr ⟨by nlinarith, by nlinarith⟩, hx0⟩
  · simp [hok] at h

theorem certAsinIv_contains {yIv r : FixedIv} {lo hi : Int} {x : ℝ}
    (h : certAsinIv yIv lo hi = some r) (hx : yIv.Contains x) :
    r.Contains (Real.arcsin x) := by
  unfold certAsinIv at h
  by_cases hok : (-S ≤ yIv.lo && yIv.lo ≤ yIv.hi && yIv.hi ≤ S && lo ≤ hi &&
      FixedIv.certAsinLo yIv.lo lo && FixedIv.certAsinHi yIv.hi hi) = true
  · simp only [hok, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨hmS, _⟩, hpS⟩, _⟩, hlo⟩, hhi⟩
    have hxDom : x ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 : (-1 : ℝ) ≤ (yIv.lo : ℝ) / (S : ℝ) := by
        rw [le_div_iff₀ S_pos_real]
        have : ((-S : Int) : ℝ) ≤ (yIv.lo : ℝ) := by exact_mod_cast hmS
        push_cast at this; linarith
      have h2 : (yIv.hi : ℝ) / (S : ℝ) ≤ 1 := by
        rw [div_le_iff₀ S_pos_real]
        have : (yIv.hi : ℝ) ≤ (S : ℝ) := by exact_mod_cast hpS
        linarith
      exact ⟨h1.trans hx.1, hx.2.trans h2⟩
    exact ⟨FixedIv.certAsinLo_sound hlo hxDom hx.1,
           FixedIv.certAsinHi_sound hhi hxDom hx.2⟩
  · simp [hok] at h

/-! ### Section 2: Certified `U_30` Scale Constants (`FixedIv`) -/

def u30Num : Int := 218039432
def u30Den : Int := 1000000000
def q30Num : Int := 1000000000
def q30Den : Int := 218039432

def u30Iv : FixedIv := FixedIv.ofFrac u30Num u30Den
def q30Iv : FixedIv := FixedIv.ofFrac q30Num q30Den
def m30Iv : FixedIv := FixedIv.sub q30Iv FixedIv.one
def c1Iv : FixedIv := FixedIv.ofFrac 4301 2000

def alpha30Iv : FixedIv := ⟨4054688718309130660, 4054688718309130860⟩
def halfBeta30Iv : FixedIv := ⟨5212731155707101690, 5212731155707101900⟩
def beta30Iv : FixedIv := FixedIv.scaleInt 2 halfBeta30Iv
def ob3AIv : FixedIv := ⟨7323265216520908500, 7323265216520908700⟩
def ob3BIv : FixedIv := ⟨12581639101591688230, 12581639101591688450⟩
def ob3CIv : FixedIv := ⟨16307395821358148940, 16307395821358149160⟩
def asin2MIv : FixedIv := ⟨10912736246301227540, 10912736246301227760⟩

def checkU30TranscendentalWitnesses : Bool :=
  (certAsinIv u30Iv alpha30Iv.lo alpha30Iv.hi == some alpha30Iv) &&
  (match FixedIv.inv m30Iv with
   | some invM => certAsinIv invM halfBeta30Iv.lo halfBeta30Iv.hi == some halfBeta30Iv
   | none => false) &&
  (match FixedIv.inv (FixedIv.sub q30Iv (FixedIv.ofInt 2)) with
   | some invQ2 => certAsinIv invQ2 ob3AIv.lo ob3AIv.hi == some ob3AIv
   | none => false) &&
  (match FixedIv.inv (FixedIv.sub q30Iv (FixedIv.ofInt 3)) with
   | some invQ3 => certAsinIv invQ3 ob3BIv.lo ob3BIv.hi == some ob3BIv
   | none => false) &&
  (match FixedIv.div (FixedIv.ofInt 2) (FixedIv.sub q30Iv (FixedIv.ofInt 2)) with
   | some twoQ2 => certAsinIv twoQ2 ob3CIv.lo ob3CIv.hi == some ob3CIv
   | none => false) &&
  (match FixedIv.div (FixedIv.ofInt 2) m30Iv with
   | some twoM => certAsinIv twoM asin2MIv.lo asin2MIv.hi == some asin2MIv
   | none => false)

theorem checkU30TranscendentalWitnesses_ok : checkU30TranscendentalWitnesses = true := by
  decide +kernel

theorem u30Iv_contains : u30Iv.Contains upperRadius := by
  have h := FixedIv.ofFrac_contains (num := u30Num) (den := u30Den) (by decide)
  change u30Iv.Contains ((u30Num : ℝ) / (u30Den : ℝ)) at h
  have heq : upperRadius = ((u30Num : ℝ) / (u30Den : ℝ)) := by
    unfold upperRadius upperRadiusQ u30Num u30Den
    norm_num
  rw [heq]
  exact h

theorem q30Iv_contains : q30Iv.Contains Q0 := by
  have h := FixedIv.ofFrac_contains (num := q30Num) (den := q30Den) (by decide)
  change q30Iv.Contains ((q30Num : ℝ) / (q30Den : ℝ)) at h
  have heq : Q0 = ((q30Num : ℝ) / (q30Den : ℝ)) := by
    unfold Q0 upperRadius upperRadiusQ q30Num q30Den
    norm_num
  rw [heq]
  exact h

theorem m30Iv_contains : m30Iv.Contains M0 :=
  FixedIv.sub_contains q30Iv_contains FixedIv.one_contains

theorem c1Iv_contains : c1Iv.Contains C1 := by
  have h := FixedIv.ofFrac_contains (num := 4301) (den := 2000) (by decide)
  change c1Iv.Contains ((4301 : ℝ) / (2000 : ℝ)) at h
  have heq : C1 = ((4301 : ℝ) / (2000 : ℝ)) := by
    unfold C1
    norm_num
  rw [heq]
  exact h

theorem alpha30Iv_contains : alpha30Iv.Contains (Real.arcsin upperRadius) := by
  have hw := checkU30TranscendentalWitnesses_ok
  unfold checkU30TranscendentalWitnesses at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  exact certAsinIv_contains hw.1.1.1.1.1 u30Iv_contains

theorem beta30Iv_contains : beta30Iv.Contains (2 * Real.arcsin (1 / M0)) := by
  have hw := checkU30TranscendentalWitnesses_ok
  unfold checkU30TranscendentalWitnesses at hw
  simp only [Bool.and_eq_true] at hw
  have hb := hw.1.1.1.1.2
  cases hinv : FixedIv.inv m30Iv with
  | none => simp [hinv] at hb
  | some invM =>
    simp only [hinv, beq_iff_eq] at hb
    have hinvC := (FixedIv.inv_contains hinv m30Iv_contains).1
    rw [← one_div] at hinvC
    have hhalf := certAsinIv_contains hb hinvC
    unfold beta30Iv
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hhalf

theorem ob3AIv_contains : ob3AIv.Contains (Real.arcsin (1 / (Q0 - 2))) := by
  have hw := checkU30TranscendentalWitnesses_ok
  unfold checkU30TranscendentalWitnesses at hw
  simp only [Bool.and_eq_true] at hw
  have ha := hw.1.1.1.2
  cases hinv : FixedIv.inv (FixedIv.sub q30Iv (FixedIv.ofInt 2)) with
  | none => simp [hinv] at ha
  | some invQ2 =>
    simp only [hinv, beq_iff_eq] at ha
    have hq2 : (FixedIv.sub q30Iv (FixedIv.ofInt 2)).Contains (Q0 - 2) := by
      simpa only [Int.cast_ofNat] using FixedIv.sub_contains q30Iv_contains (FixedIv.ofInt_contains 2)
    have hinvC := (FixedIv.inv_contains hinv hq2).1
    rw [← one_div] at hinvC
    exact certAsinIv_contains ha hinvC

theorem ob3BIv_contains : ob3BIv.Contains (Real.arcsin (1 / (Q0 - 3))) := by
  have hw := checkU30TranscendentalWitnesses_ok
  unfold checkU30TranscendentalWitnesses at hw
  simp only [Bool.and_eq_true] at hw
  have hb := hw.1.1.2
  cases hinv : FixedIv.inv (FixedIv.sub q30Iv (FixedIv.ofInt 3)) with
  | none => simp [hinv] at hb
  | some invQ3 =>
    simp only [hinv, beq_iff_eq] at hb
    have hq3 : (FixedIv.sub q30Iv (FixedIv.ofInt 3)).Contains (Q0 - 3) := by
      simpa only [Int.cast_ofNat] using FixedIv.sub_contains q30Iv_contains (FixedIv.ofInt_contains 3)
    have hinvC := (FixedIv.inv_contains hinv hq3).1
    rw [← one_div] at hinvC
    exact certAsinIv_contains hb hinvC

theorem ob3CIv_contains : ob3CIv.Contains (Real.arcsin (2 / (Q0 - 2))) := by
  have hw := checkU30TranscendentalWitnesses_ok
  unfold checkU30TranscendentalWitnesses at hw
  simp only [Bool.and_eq_true] at hw
  have hc := hw.1.2
  cases hdiv : FixedIv.div (FixedIv.ofInt 2) (FixedIv.sub q30Iv (FixedIv.ofInt 2)) with
  | none => simp [hdiv] at hc
  | some twoQ2 =>
    simp only [hdiv, beq_iff_eq] at hc
    have hq2 : (FixedIv.sub q30Iv (FixedIv.ofInt 2)).Contains (Q0 - 2) := by
      simpa only [Int.cast_ofNat] using FixedIv.sub_contains q30Iv_contains (FixedIv.ofInt_contains 2)
    have h2 : (FixedIv.ofInt 2).Contains (2 : ℝ) := by
      simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2
    have hdivC := (FixedIv.div_contains hdiv h2 hq2).1
    exact certAsinIv_contains hc hdivC

/-! ### Section 3: Kernel-Verified `OB1` & `OB3` Winding Certificates -/

/-- `OB1` domain prerequisites at `U_30`: `Q0 > 9/2 > 4`, `M0^2 > 12`, `4 α_0 < π/2`,
`β_0 < 4 α_0`, `2 α_0 < 11/25`. -/
def checkOB1U30 : Bool :=
  (FixedIv.sub q30Iv (FixedIv.ofFrac 9 2)).lo > 0 &&
  (FixedIv.sub (FixedIv.sq m30Iv) (FixedIv.ofInt 12)).lo > 0 &&
  (FixedIv.sub FixedIv.halfPi (FixedIv.scaleInt 4 alpha30Iv)).lo > 0 &&
  (FixedIv.sub (FixedIv.scaleInt 4 alpha30Iv) beta30Iv).lo > 0 &&
  (FixedIv.sub (FixedIv.ofFrac 11 25) (FixedIv.scaleInt 2 alpha30Iv)).lo > 0

theorem checkOB1U30_ok : checkOB1U30 = true := by
  decide +kernel

/-- Outward `FixedIv` enclosure of `ob3CoreWindingRHS Q0 k h j`. -/
def ob3WindingIv (k h j : Nat) : FixedIv :=
  if h == 0 then FixedIv.scaleInt (k : Int) ob3AIv
  else if h == k then FixedIv.scaleInt (k : Int) ob3BIv
  else
    FixedIv.add
      (FixedIv.add (FixedIv.scaleInt ((k - h - j : Nat) : Int) ob3AIv)
        (FixedIv.scaleInt ((h - j : Nat) : Int) ob3BIv))
      (FixedIv.scaleInt (j : Int) ob3CIv)

theorem ob3WindingIv_contains (k h j : Nat) :
    (ob3WindingIv k h j).Contains (ob3CoreWindingRHS Q0 k h j) := by
  unfold ob3WindingIv ob3CoreWindingRHS
  by_cases h0 : h = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (k : Int) ob3AIv_contains
  · have h0b : (h == 0) = false := beq_false_of_ne h0
    simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hk : h = k
    · simp only [hk, beq_self_eq_true, ↓reduceIte]
      simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (k : Int) ob3BIv_contains
    · have hkb : (h == k) = false := beq_false_of_ne hk
      simp only [hk, hkb, Bool.false_eq_true, ↓reduceIte]
      have h1 := FixedIv.scaleInt_contains ((k - h - j : Nat) : Int) ob3AIv_contains
      have h2 := FixedIv.scaleInt_contains ((h - j : Nat) : Int) ob3BIv_contains
      have h3 := FixedIv.scaleInt_contains (j : Int) ob3CIv_contains
      simpa only [Int.cast_natCast] using FixedIv.add_contains (FixedIv.add_contains h1 h2) h3

/-- Check that a given `(k, h, j)` core-winding tuple is strictly `< π`. -/
def checkOB3TupleExcluded (k h j : Nat) : Bool :=
  (ob3WindingIv k h j).hi < piLo

/-- Certified list of `OB3` pure-winding excluded tuples at `U_30`:
all `k = 3`, all `k = 4`, all `k = 5` with `h ≤ 4`, all `k = 6` with `h ≤ 3`,
and `(k = 6, h = 4, j = 2)`. -/
def ob3ExcludedTuples : List (Nat × Nat × Nat) :=
  [(3, 0, 0), (3, 1, 1), (3, 2, 1), (3, 3, 0),
   (4, 0, 0), (4, 1, 1), (4, 2, 1), (4, 2, 2), (4, 3, 1), (4, 4, 0),
   (5, 0, 0), (5, 1, 1), (5, 2, 1), (5, 2, 2), (5, 3, 1), (5, 3, 2), (5, 4, 1),
   (6, 0, 0), (6, 1, 1), (6, 2, 1), (6, 2, 2), (6, 3, 1), (6, 3, 2), (6, 3, 3),
   (6, 4, 2)]

def checkOB3WindingU30 : Bool :=
  ob3ExcludedTuples.all fun (k, h, j) => checkOB3TupleExcluded k h j

theorem checkOB3WindingU30_ok : checkOB3WindingU30 = true := by
  decide +kernel

theorem ob3_winding_u30_lt_pi {k h j : Nat}
    (hmem : (k, h, j) ∈ ob3ExcludedTuples) :
    ob3CoreWindingRHS Q0 k h j < Real.pi := by
  have hchk := List.all_eq_true.mp checkOB3WindingU30_ok (k, h, j) hmem
  dsimp only [checkOB3TupleExcluded] at hchk
  have hlt : (ob3WindingIv k h j).hi < piLo := of_decide_eq_true hchk
  have h1 := (ob3WindingIv_contains k h j).2
  have h2 : ((ob3WindingIv k h j).hi : ℝ) / (S : ℝ) < (piLo : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
  exact lt_of_le_of_lt h1 (h2.trans_le FixedIv.pi_contains.1)

/-! ### Section 4: `deep_star_deg_cap`, `ooo_pure_angle_cap`, `three_edge_cap` (`35` Rows) -/

/-- Outward `FixedIv` evaluation of `(f_Q(δ/2), lp(δ/2), h_Q(δ), h'_Q(δ))`
using pure-kernel `fastSqrt`. -/
def ownerFnIv (qIv deltaIv : FixedIv) : Option (FixedIv × FixedIv × FixedIv × FixedIv) :=
  let half := FixedIv.divPosInt deltaIv 2
  let ch := FixedIv.cos half
  let sh := FixedIv.sin half
  let qsh := FixedIv.mul qIv sh
  let rad := FixedIv.sub FixedIv.one (FixedIv.sq qsh)
  if rad.lo ≤ 0 then none
  else
    match fastSqrt rad with
    | none => none
    | some den =>
      match FixedIv.div qsh den with
      | none => none
      | some lp =>
        let f := FixedIv.sub (FixedIv.mul qIv ch) den
        let c2 := FixedIv.cos deltaIv
        let s2 := FixedIv.sin deltaIv
        let f2 := FixedIv.sq f
        let h := FixedIv.divPosInt (FixedIv.mul f2 s2) 2
        let hp := FixedIv.divPosInt (FixedIv.mul f2 (FixedIv.add (FixedIv.mul lp s2) c2)) 2
        some (f, lp, h, hp)

/-- Outward `FixedIv` evaluation of `(cap(z), cap'(z))` for `z ∈ (0, 4)`. -/
def capValDerIv (zIv : FixedIv) : Option (FixedIv × FixedIv) :=
  let rad := FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)
  if zIv.lo ≤ 0 || rad.lo ≤ 0 then none
  else
    match fastSqrt zIv, fastSqrt rad with
    | some rt, some r =>
      match FixedIv.div FixedIv.one (FixedIv.scaleInt 4 rt),
            FixedIv.div (FixedIv.sub (FixedIv.ofInt 2) zIv) (FixedIv.scaleInt 4 r) with
      | some t1, some t2 =>
        let val := FixedIv.add (FixedIv.divPosInt rt 2) (FixedIv.divPosInt r 4)
        let der := FixedIv.add t1 t2
        some (val, der)
      | _, _ => none
    | _, _ => none

/-- Certified `deep_star_deg_cap` budget rows at `U_30` (`(B, e, dUpperNum, dUpperDen, exclDeg)`). -/
def deepStarRowsU30 : List (Nat × Nat × Int × Int × Nat) :=
  [(15, 0, 61, 25, 9),
   (16, 0, 98, 25, 10),
   (16, 1, 5, 4, 8),
   (17, 0, 92, 25, 10),
   (17, 1, 277, 100, 9),
   (17, 2, 73, 50, 8),
   (18, 0, 281, 100, 9),
   (18, 1, 47, 20, 9)]

/-- Check that every `deep_star_deg_cap` `D_upper` row strictly beats both
`2 * starDeficit exclDeg` and the `Lemma 2B` adjacent `deg = 4` deficit
`10 A_0 - 4 C_1`, and that the `B = 15, e = 0` bare budget holds. -/
def checkDeepStarBudgetU30 : Bool :=
  let dAdj44Lo := (FixedIv.sub (FixedIv.scaleInt 10 a0Iv) (FixedIv.scaleInt 4 c1Iv)).lo
  let bareOk :=
    match ownerFnIv q30Iv (FixedIv.divPosInt FixedIv.twoPi 15) with
    | some (_, _, h15, _) =>
      let lhs := FixedIv.add (FixedIv.scaleInt 15 h15) (FixedIv.ofFrac 61 25)
      let rhs := FixedIv.scaleInt 43 a0Iv
      rhs.hi < lhs.lo
    | none => false
  bareOk &&
  deepStarRowsU30.all fun (_, _, duN, duD, exDeg) =>
    let du := FixedIv.ofFrac duN duD
    du.hi < 2 * starDeficitLo exDeg &&
    du.hi < dAdj44Lo

theorem checkDeepStarBudgetU30_ok : checkDeepStarBudgetU30 = true := by
  decide +kernel

/-- All `14` pure angle-impossible `OOO` outer-cap frontier rows `(B, n_cut, k_sum)`
across `B ∈ {15, 16, 17, 18}`. -/
def oooAngleFrontierRows : List (Nat × Nat × Nat) :=
  [(15, 1, 1),
   (16, 1, 2), (16, 2, 3), (16, 3, 3),
   (17, 1, 3), (17, 2, 4), (17, 3, 4), (17, 4, 4),
   (18, 1, 4), (18, 2, 5), (18, 3, 5), (18, 4, 5), (18, 5, 6), (18, 6, 6)]

def checkOOOAngleRow (B nCut kSum : Nat) : Bool :=
  kSum + nCut ≤ B &&
  let nOrd := B - kSum - nCut
  let maxAng := FixedIv.add
    (FixedIv.scaleInt (nOrd : Int) (FixedIv.scaleInt 2 alpha30Iv))
    (FixedIv.scaleInt (nCut : Int) beta30Iv)
  maxAng.hi < FixedIv.twoPi.lo

def checkOOOAngleFrontier : Bool :=
  oooAngleFrontierRows.all fun (B, nc, ks) => checkOOOAngleRow B nc ks

theorem checkOOOAngleFrontier_ok : checkOOOAngleFrontier = true := by
  decide +kernel

/-- Soundness of the `14` pure-angle `OOO` frontier rows directly on
`D: RadialStrictVoronoiCover 30 radius`. -/
theorem ooo_angle_frontier_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {B nCut kSum : Nat}
    (hRow : (B, nCut, kSum) ∈ oooAngleFrontierRows)
    (hsumLe : (∑ k : Fin D.B, scaledPolarGap D k) ≤
      ((B - kSum - nCut : Nat) : ℝ) * (2 * Real.arcsin upperRadius) +
        (nCut : ℝ) * (2 * Real.arcsin (1 / M0))) : False := by
  have hchk := List.all_eq_true.mp checkOOOAngleFrontier_ok (B, nCut, kSum) hRow
  dsimp only [checkOOOAngleRow] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have h2a : (FixedIv.scaleInt 2 alpha30Iv).Contains (2 * Real.arcsin upperRadius) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 alpha30Iv_contains
  have hord : (FixedIv.scaleInt ((B - kSum - nCut : Nat) : Int) (FixedIv.scaleInt 2 alpha30Iv)).Contains
      (((B - kSum - nCut : Nat) : ℝ) * (2 * Real.arcsin upperRadius)) := by
    simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains ((B - kSum - nCut : Nat) : Int) h2a
  have hcut : (FixedIv.scaleInt (nCut : Int) beta30Iv).Contains
      ((nCut : ℝ) * (2 * Real.arcsin (1 / M0))) := by
    simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (nCut : Int) beta30Iv_contains
  have hsumIv := FixedIv.add_contains hord hcut
  have hlt : ((FixedIv.add (FixedIv.scaleInt ((B - kSum - nCut : Nat) : Int) (FixedIv.scaleInt 2 alpha30Iv))
      (FixedIv.scaleInt (nCut : Int) beta30Iv)).hi : ℝ) / (S : ℝ) <
      (FixedIv.twoPi.lo : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hchk.2) S_pos_real
  have hstrict : ((B - kSum - nCut : Nat) : ℝ) * (2 * Real.arcsin upperRadius) +
      (nCut : ℝ) * (2 * Real.arcsin (1 / M0)) < 2 * Real.pi :=
    lt_of_le_of_lt hsumIv.2 (hlt.trans_le FixedIv.twoPi_contains.1)
  exact ooo_angle_cap_impossible D hU hsumLe hstrict

/-- All `10` `p = 0` convex cut-chord area exclusion rows `(B, n_cut, k_sum, tauN, vN, gN, gD)`
with `tau = tauN / 10^9`, `v = vN / 10^9`, `min_gap = gN / gD`. -/
def oooP0AreaRows : List (Nat × Nat × Nat × Int × Int × Int × Int) :=
  [(16, 2, 2, 429703320, 563372736, 9, 10),
   (17, 1, 2, 408823346, 559658464, 7, 25),
   (17, 2, 3, 429703320, 563372736, 7, 2),
   (17, 3, 3, 418107460, 561334416, 47, 100),
   (18, 1, 3, 408823346, 559658464, 14, 5),
   (18, 2, 3, 397542749, 557564782, 3, 4),
   (18, 2, 4, 429703320, 563372736, 6, 1),
   (18, 3, 4, 418107460, 561334416, 3, 1),
   (18, 4, 4, 404753092, 558913596, 69, 100),
   (18, 5, 5, 432935804, 563939775, 4, 1)]

def checkOOOP0AreaRow (chordSlope : FixedIv)
    (B nCut kSum : Nat) (tauN vN gN gD : Int) : Bool :=
  if B < kSum + nCut then false
  else
    let nOrd := B - kSum - nCut
    let fRem := 58 - B - kSum
    let tauIv := FixedIv.ofFrac tauN 1000000000
    let vIv := FixedIv.ofFrac vN 1000000000
    match ownerFnIv q30Iv tauIv with
    | none => false
    | some (_, _, hVal, hpVal) =>
      let m2 := FixedIv.sq m30Iv
      let zIv := FixedIv.scaleInt 2 (FixedIv.mul m2 (FixedIv.sub FixedIv.one (FixedIv.cos vIv)))
      if zIv.lo ≤ 3 * S || 4 * S ≤ zIv.hi then false
      else
        match capValDerIv zIv with
        | none => false
        | some (capV, capD) =>
          if 0 ≤ capD.hi then false
          else
            let eVal := FixedIv.sub (FixedIv.add (FixedIv.mul chordSlope vIv) a0Iv) capV
            let eDer := FixedIv.sub chordSlope
              (FixedIv.scaleInt 2 (FixedIv.mul m2 (FixedIv.mul (FixedIv.sin vIv) capD)))
            let cLo := min hpVal.lo eDer.lo
            if cLo ≤ 0 then false
            else
              let cIv := FixedIv.point cLo
              let tOrd := FixedIv.scaleInt (nOrd : Int) (FixedIv.sub hVal (FixedIv.mul hpVal tauIv))
              let tCut := FixedIv.scaleInt (nCut : Int) (FixedIv.sub eVal (FixedIv.mul eDer vIv))
              let lower := FixedIv.add (FixedIv.add tOrd tCut) (FixedIv.mul FixedIv.twoPi cIv)
              let gap := FixedIv.sub lower (FixedIv.scaleInt (fRem : Int) a0Iv)
              (FixedIv.ofFrac gN gD).hi < gap.lo

def checkOOOP0AreaRows : Bool :=
  let m2 := FixedIv.sq m30Iv
  match FixedIv.inv m2 with
  | none => false
  | some invM2 =>
    match fastSqrt (FixedIv.sub FixedIv.one invM2), FixedIv.div (FixedIv.ofInt 2) m30Iv with
    | some rt, some twoM =>
      let sinBeta := FixedIv.mul twoM rt
      match FixedIv.div (FixedIv.mul m2 sinBeta) (FixedIv.scaleInt 2 beta30Iv) with
      | none => false
      | some chordSlope =>
        oooP0AreaRows.all fun (B, nc, ks, tN, vN, gN, gD) =>
          checkOOOP0AreaRow chordSlope B nc ks tN vN gN gD
    | _, _ => false

theorem checkOOOP0AreaRows_ok : checkOOOP0AreaRows = true := by
  decide +kernel

/-- Exact completeness check for the `OOO` outer-cap partition across `B ∈ {15..18}`:
every `(B, n_cut, k_sum)` with `1 ≤ n_cut ≤ k_sum`, `n_cut + k_sum ≤ B` outside
the `7`-element surviving whitelist is covered either by a `p = 0` area row or
dominated by an angle-impossible frontier row. -/
def oooWhitelist : List (Nat × Nat × Nat) :=
  [(16, 1, 1), (17, 1, 1), (17, 2, 2), (18, 1, 1), (18, 2, 2), (18, 3, 3), (18, 1, 2)]

def checkOOOFrontierComplete : Bool :=
  let p0Keys := oooP0AreaRows.map fun (B, nc, ks, _, _, _, _) => (B, nc, ks)
  ([15, 16, 17, 18] : List Nat).all fun B =>
    (List.range (B / 2)).all fun nc0 =>
      let nc := nc0 + 1
      (List.range (B - nc + 1)).all fun ks =>
        if ks < nc then true
        else if oooWhitelist.contains (B, nc, ks) then true
        else if p0Keys.contains (B, nc, ks) then true
        else oooAngleFrontierRows.any fun (B0, ncA, ksA) =>
          B0 == B && ncA ≤ nc && nc - ncA ≤ ks - ksA && ksA ≤ ks

theorem checkOOOFrontierComplete_ok : checkOOOFrontierComplete = true := by
  decide +kernel

/-- Domain check for `three_edge_cap` at `U_30` (`m_long_min = 10`). -/
def checkThreeEdgeDomainU30 : Bool :=
  let ang := FixedIv.sub FixedIv.pi (FixedIv.scaleInt 9 alpha30Iv)
  match FixedIv.div (FixedIv.ofInt 3) m30Iv with
  | none => false
  | some threeM =>
    (FixedIv.sub (FixedIv.sq m30Iv) (FixedIv.ofInt 12)).lo > 0 &&
    (FixedIv.sub q30Iv (FixedIv.ofFrac 8 3)).lo > 0 &&
    0 < ang.lo && ang.hi < FixedIv.halfPi.lo &&
    0 < (FixedIv.sub (FixedIv.sin ang) threeM).lo

theorem checkThreeEdgeDomainU30_ok : checkThreeEdgeDomainU30 = true := by
  decide +kernel

/-- Single 1D `three_edge_cap` row verifier at `U_30` (`sMax: Int` allows negative
entries for completely impossible spans such as `B = 17, m = 7`). -/
def checkThreeEdge1DRow (B m : Nat) (sMax : Int) (tauN tauD : Int) : Bool :=
  if B ≤ m || tauN ≤ 0 || tauD ≤ 0 then false
  else
    let n := B - m
    let d := FixedIv.ofFrac tauN tauD
    let co := FixedIv.cos d
    let si := FixedIv.sin d
    let t := FixedIv.sub (FixedIv.divPosInt d 2) (FixedIv.scaleInt ((m - 1 : Nat) : Int) alpha30Iv)
    let capDom := (FixedIv.sub (FixedIv.scaleInt (2 * m : Int) alpha30Iv) d).lo > 0 &&
      (FixedIv.sub (FixedIv.ofInt 3) (FixedIv.mul m30Iv (FixedIv.sin (FixedIv.divPosInt d 2)))).lo > 0
    if !capDom then false
    else
      let pbOpt : Option (FixedIv × FixedIv × Bool) :=
        if t.hi ≤ 0 then some (FixedIv.sq m30Iv, FixedIv.zero, false)
        else if 0 < t.lo && t.hi < alpha30Iv.lo then
          match ownerFnIv q30Iv (FixedIv.scaleInt 2 t) with
          | some (f, lp, _, _) => some (FixedIv.sq f, lp, true)
          | none => none
        else none
      match pbOpt with
      | none => false
      | some (pIv, bIv, active) =>
        let z := FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.sub FixedIv.one co)) 2
        let zp := FixedIv.divPosInt
          (FixedIv.mul pIv (FixedIv.add (FixedIv.mul bIv (FixedIv.sub FixedIv.one co)) si)) 2
        let val0 := FixedIv.divPosInt (FixedIv.mul pIv si) 2
        let der0 := FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.add (FixedIv.mul bIv si) co)) 2
        let vdOpt : Option (FixedIv × FixedIv) :=
          if z.hi ≤ 4 * S then
            if active then some (FixedIv.sub val0 (FixedIv.scaleInt 3 sqrt3Iv), der0)
            else none
          else if 4 * S < z.lo && z.hi < 9 * S then
            match fastSqrt z with
            | none => none
            | some sz =>
              let x := FixedIv.scaleInt 2 sz
              let xp2 := FixedIv.add x (FixedIv.ofInt 2)
              let sixMx := FixedIv.sub (FixedIv.ofInt 6) x
              let xp2Cub := FixedIv.mul (FixedIv.sq xp2) xp2
              match fastSqrt (FixedIv.mul xp2Cub sixMx),
                    FixedIv.div xp2 sixMx >>= fastSqrt,
                    FixedIv.div zp sz with
              | some f3rt, some ratioRt, some zpSz =>
                let f3 := FixedIv.divPosInt f3rt 4
                let f3p := FixedIv.divPosInt (FixedIv.mul (FixedIv.sub (FixedIv.ofInt 4) x) ratioRt) 2
                some (FixedIv.sub val0 f3, FixedIv.sub der0 (FixedIv.mul f3p zpSz))
              | _, _, _ => none
          else none
        match vdOpt with
        | none => false
        | some (val, der) =>
          let halfM2 := FixedIv.divPosInt (FixedIv.sq m30Iv) 2
          if (FixedIv.sub der halfM2).lo ≤ 0 then false
          else
            let delta := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi d) (n : Int)
            if delta.lo ≤ 0 || (FixedIv.sub (FixedIv.scaleInt 2 alpha30Iv) delta).lo ≤ 0 then false
            else
              match ownerFnIv q30Iv delta with
              | none => false
              | some (_, _, hv, hp) =>
                let cLo := min hp.lo der.lo
                if cLo ≤ 0 then false
                else
                  let tOut := FixedIv.scaleInt (n : Int) (FixedIv.sub hv (FixedIv.mul hp delta))
                  let tCap := FixedIv.sub val (FixedIv.mul der d)
                  let lower := FixedIv.add
                    (FixedIv.add (FixedIv.add tOut tCap) (FixedIv.mul FixedIv.twoPi (FixedIv.point cLo)))
                    (FixedIv.ofFrac 7 20)
                  let faces : Int := (60 - (B : Int) - (m : Int) - 3 - 2 * (sMax + 1))
                  let gap := FixedIv.sub lower (FixedIv.scaleInt faces a0Iv)
                  0 < gap.lo

/-- All `35` `N = 30` `three_edge_cap` 1D rows (`B = 15..19`, `s ≤ 1` on `B = 15`,
`s ≤ 2` on `B = 16..19`). -/
def threeEdgeRowsU30 : List (Nat × Nat × Int × Int × Int) :=
  [(15, 1, 1, 4189, 10000), (15, 2, 1, 4197, 5000), (15, 3, 1, 12507, 10000),
   (15, 4, 1, 16179, 10000), (15, 5, 1, 19167, 10000),
   (16, 1, 2, 491, 1250), (16, 2, 2, 8029, 10000), (16, 3, 2, 243, 200),
   (16, 4, 2, 15693, 10000), (16, 5, 2, 2327, 1250), (16, 6, 0, 9829, 5000),
   (17, 1, 2, 231, 625), (17, 2, 2, 7751, 10000), (17, 3, 2, 5971, 5000),
   (17, 4, 2, 3861, 2500), (17, 5, 2, 9193, 5000), (17, 6, 1, 19279, 10000),
   (17, 7, -1, 9829, 5000),
   (18, 1, 2, 873, 2500), (18, 2, 2, 301, 400), (18, 3, 2, 5899, 5000),
   (18, 4, 2, 7641, 5000), (18, 5, 2, 9123, 5000), (18, 6, 1, 19047, 10000),
   (18, 7, 0, 19279, 10000), (18, 8, -2, 9829, 5000),
   (19, 1, 2, 3307, 10000), (19, 2, 2, 1467, 2000), (19, 3, 2, 11693, 10000),
   (19, 4, 2, 3033, 2000), (19, 5, 2, 18151, 10000), (19, 6, 1, 18879, 10000),
   (19, 7, 0, 19047, 10000), (19, 8, -1, 19279, 10000), (19, 9, -3, 9829, 5000)]

def checkThreeEdgeCapAll35 : Bool :=
  threeEdgeRowsU30.length == 35 &&
  threeEdgeRowsU30.all fun (B, m, sMax, tN, tD) =>
    (if B == 15 then sMax ≤ 1 else sMax ≤ 2) &&
    checkThreeEdge1DRow B m sMax tN tD

theorem checkThreeEdgeCapAll35_ok : checkThreeEdgeCapAll35 = true := by
  decide +kernel

/-! ### Section 5: `short_sep_two_leaf`, `three_span16`, `gap2` Branch 3 & `open_chain` `Lemma 2A` -/

/-- Outward `FixedIv` evaluation of `(ell_M(d), ell_M'(d))` for short-separator
caps (`d ∈ (71/125, 2 arcsin(2/M_0))`). -/
def ellMValDerIv (dIv : FixedIv) : Option (FixedIv × FixedIv) :=
  let m2 := FixedIv.sq m30Iv
  let sh := FixedIv.sin (FixedIv.divPosInt dIv 2)
  let z := FixedIv.mul m2 (FixedIv.sq sh)
  let rad := FixedIv.mul z (FixedIv.sub (FixedIv.ofInt 4) z)
  if z.lo ≤ 0 || 4 * S ≤ z.hi || rad.lo ≤ 0 then none
  else
    match fastSqrt rad with
    | none => none
    | some r =>
      let co := FixedIv.cos dIv
      let si := FixedIv.sin dIv
      let val := FixedIv.sub (FixedIv.divPosInt (FixedIv.mul m2 si) 2) r
      match FixedIv.div (FixedIv.mul (FixedIv.sub z (FixedIv.ofInt 2)) (FixedIv.mul m2 si))
              (FixedIv.scaleInt 2 r) with
      | none => none
      | some t2 =>
        let der := FixedIv.add (FixedIv.divPosInt (FixedIv.mul m2 co) 2) t2
        some (val, der)

/-- Outward `FixedIv` evaluation of `(psi_2(d), psi_2'(d))` for `span = 2` leaves. -/
def psi2ValDerIv (dIv : FixedIv) : Option (FixedIv × FixedIv) :=
  let t := FixedIv.sub (FixedIv.divPosInt dIv 2) alpha30Iv
  if t.lo ≤ 0 || alpha30Iv.lo ≤ t.hi then none
  else
    match ownerFnIv q30Iv (FixedIv.scaleInt 2 t) with
    | none => none
    | some (f, lp, _, _) =>
      let co := FixedIv.cos dIv
      let si := FixedIv.sin dIv
      let pIv := FixedIv.sq f
      let z := FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.sub FixedIv.one co)) 2
      if z.lo ≤ 2 * S || 4 * S ≤ z.hi then none
      else
        match fastSqrt (FixedIv.mul z (FixedIv.sub (FixedIv.ofInt 4) z)) with
        | none => none
        | some r =>
          let zp := FixedIv.divPosInt
            (FixedIv.mul pIv (FixedIv.add (FixedIv.mul lp (FixedIv.sub FixedIv.one co)) si)) 2
          match FixedIv.div (FixedIv.mul (FixedIv.sub z (FixedIv.ofInt 2)) zp) r with
          | none => none
          | some t2 =>
            let val := FixedIv.sub (FixedIv.divPosInt (FixedIv.mul pIv si) 2) r
            let der := FixedIv.add
              (FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.add (FixedIv.mul lp si) co)) 2) t2
            let halfM2 := FixedIv.divPosInt (FixedIv.sq m30Iv) 2
            if (FixedIv.sub der halfM2).lo ≤ 0 then none
            else some (val, der)

/-- Certified `short_sep_two_leaf` suite at `U_30`:
`C_12..C_15` single caps (including near-zero patch for `n ∈ {14, 15}`),
`B = 16` two-leaf pairs `(2, 2), (2, 3), (3, 3)`, and `B = 17` §5.1 exclusions. -/
def checkShortSepSingleCaps : Bool :=
  let cutIv := FixedIv.ofFrac 71 125
  let twoAsin2M := FixedIv.scaleInt 2 asin2MIv
  let m2 := FixedIv.sq m30Iv
  let sinCut := FixedIv.sin cutIv
  let rows : List (Nat × Nat × Int × Int × Int) :=
    [(12, 38, 1169837685, 1, 2),
     (13, 35, 1146511781, 7, 10),
     (14, 34, 1128410974, 3, 20),
     (15, 33, 1113647128, 1, 5)]
  rows.all fun (n, fRem, tauN, gN, gD) =>
    let tauIv := FixedIv.ofFrac tauN 1000000000
    let dl := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi tauIv) (n : Int)
    match ownerFnIv q30Iv dl, ellMValDerIv tauIv with
    | some (_, _, hv, hp), some (ev, ep) =>
      let cLo := min hp.lo ep.lo
      if cLo ≤ 0 || tauIv.lo ≤ cutIv.hi || twoAsin2M.lo ≤ tauIv.hi then false
      else
        let lower := FixedIv.add
          (FixedIv.add (FixedIv.scaleInt (n : Int) (FixedIv.sub hv (FixedIv.mul hp dl)))
            (FixedIv.sub ev (FixedIv.mul ep tauIv)))
          (FixedIv.mul FixedIv.twoPi (FixedIv.point cLo))
        let gap := FixedIv.sub lower (FixedIv.scaleInt (fRem : Int) a0Iv)
        let mainOk : Bool := decide ((FixedIv.ofFrac gN gD).hi < gap.lo)
        let lowOk : Bool :=
          if n == 12 || n == 13 then
            decide (0 < (FixedIv.sub (FixedIv.sub FixedIv.twoPi
              (FixedIv.scaleInt (2 * n : Int) alpha30Iv)) cutIv).lo)
          else
            let dLow := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi cutIv) (n : Int)
            match ownerFnIv q30Iv dLow with
            | none => false
            | some (_, _, hLow, hpLow) =>
              let gn := FixedIv.sub
                (FixedIv.add (FixedIv.scaleInt (n : Int) hLow)
                  (FixedIv.divPosInt (FixedIv.mul m2 sinCut) 2))
                (FixedIv.ofInt 2)
              let gLow := FixedIv.sub gn (FixedIv.scaleInt (fRem : Int) a0Iv)
              decide (0 < (FixedIv.sub hpLow (FixedIv.divPosInt m2 2)).lo) &&
              decide ((FixedIv.ofFrac gN gD).hi < gLow.lo)
        mainOk && lowOk
    | _, _ => false

def checkB16TwoLeavesAndB17 : Bool :=
  let leafPairs : List (Nat × Nat × Int × Int × Int × Int) :=
    [(2, 2, 789941815, 789941815, 3, 10),
     (2, 3, 793000000, 1146304821, 9, 20),
     (3, 3, 1148834294, 1148834294, 3, 5)]
  let b16Ok := leafPairs.all fun (s1, s2, t1N, t2N, gN, gD) =>
    let n := 16 - s1 - s2
    let fRem := 42 - s1 - s2 - 4
    let t1 := FixedIv.ofFrac t1N 1000000000
    let t2 := FixedIv.ofFrac t2N 1000000000
    let dl := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi (FixedIv.add t1 t2)) (n : Int)
    let evalCap (sp : Nat) (tIv : FixedIv) :=
      if sp == 2 then psi2ValDerIv tIv else ellMValDerIv tIv
    match ownerFnIv q30Iv dl, evalCap s1 t1, evalCap s2 t2 with
    | some (_, _, hv, hp), some (v1, d1), some (v2, d2) =>
      let cLo := min hp.lo (min d1.lo d2.lo)
      if cLo ≤ 0 then false
      else
        let lower := FixedIv.add
          (FixedIv.add
            (FixedIv.add (FixedIv.scaleInt (n : Int) (FixedIv.sub hv (FixedIv.mul hp dl)))
              (FixedIv.sub v1 (FixedIv.mul d1 t1)))
            (FixedIv.sub v2 (FixedIv.mul d2 t2)))
          (FixedIv.mul FixedIv.twoPi (FixedIv.point cLo))
        let gap := FixedIv.sub lower (FixedIv.scaleInt (fRem : Int) a0Iv)
        (FixedIv.ofFrac gN gD).hi < gap.lo
    | _, _, _ => false
  -- B=17 two span-4 caps (`v = 1179091236/10^9`, `min_gap = 4`)
  let v2 := FixedIv.ofFrac 1179091236 1000000000
  let dl2 := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi (FixedIv.scaleInt 2 v2)) 9
  let b17TwoOk :=
    match ownerFnIv q30Iv dl2, ellMValDerIv v2 with
    | some (_, _, hv2, hp2), some (ev2, ep2) =>
      let c2 := min hp2.lo ep2.lo
      if c2 ≤ 0 then false
      else
        let lb2 := FixedIv.add
          (FixedIv.add (FixedIv.scaleInt 9 (FixedIv.sub hv2 (FixedIv.mul hp2 dl2)))
            (FixedIv.scaleInt 2 (FixedIv.sub ev2 (FixedIv.mul ep2 v2))))
          (FixedIv.mul FixedIv.twoPi (FixedIv.point c2))
        let g2 := FixedIv.sub lb2 (FixedIv.scaleInt 33 a0Iv)
        (FixedIv.ofInt 4).hi < g2.lo
    | _, _ => false
  -- B=17 span-4 + OOO ear (`d = 1160390639/10^9`, `min_gap = 9/100`)
  let de := FixedIv.ofFrac 1160390639 1000000000
  let dle := FixedIv.divPosInt (FixedIv.sub (FixedIv.sub FixedIv.twoPi beta30Iv) de) 11
  let b17EarOk :=
    match ownerFnIv q30Iv dle, ellMValDerIv de with
    | some (_, _, hve, hpe), some (eve, epe) =>
      let ce := min hpe.lo epe.lo
      let m2 := FixedIv.sq m30Iv
      if ce ≤ (FixedIv.divPosInt m2 2).hi then false
      else
        let earTerm := FixedIv.sub
          (FixedIv.divPosInt (FixedIv.mul m2 (FixedIv.sin beta30Iv)) 2)
          (FixedIv.mul (FixedIv.point ce) beta30Iv)
        let lbe := FixedIv.add
          (FixedIv.add
            (FixedIv.add (FixedIv.scaleInt 11 (FixedIv.sub hve (FixedIv.mul hpe dle)))
              (FixedIv.sub eve (FixedIv.mul epe de)))
            earTerm)
          (FixedIv.mul FixedIv.twoPi (FixedIv.point ce))
        let ge := FixedIv.sub lbe (FixedIv.scaleInt 36 a0Iv)
        (FixedIv.ofFrac 9 100).hi < ge.lo
    | _, _ => false
  b16Ok && b17TwoOk && b17EarOk

theorem checkShortSepSingleCaps_ok : checkShortSepSingleCaps = true := by
  decide +kernel

theorem checkB16TwoLeavesAndB17_ok : checkB16TwoLeavesAndB17 = true := by
  decide +kernel

/-- Certified `three_span16` (`B = 16, e = 0`: no span-3 two-edge cap with
`≥ 1` interior site; `zr = 265/100, u = 1/4, t0 = 109764507/10^9, min_gap = 1/10`). -/
def checkThreeSpan16 : Bool :=
  let zr := FixedIv.ofFrac 265 100
  match capValDerIv zr with
  | none => false
  | some (vr, bo) =>
    let ao := FixedIv.sub vr (FixedIv.mul bo zr)
    let ordEval (delta : FixedIv) : Option (FixedIv × FixedIv) :=
      match ownerFnIv q30Iv delta with
      | none => none
      | some (f, lp, _, _) =>
        let co := FixedIv.cos delta
        let si := FixedIv.sin delta
        let w := FixedIv.sub si (FixedIv.scaleInt 4 (FixedIv.mul bo (FixedIv.sub FixedIv.one co)))
        let wp := FixedIv.sub co (FixedIv.scaleInt 4 (FixedIv.mul bo si))
        let f2 := FixedIv.sq f
        let val := FixedIv.sub (FixedIv.add (FixedIv.divPosInt (FixedIv.mul f2 w) 2) a0Iv) ao
        let der := FixedIv.divPosInt (FixedIv.mul f2 (FixedIv.add (FixedIv.mul lp w) wp)) 2
        some (val, der)
    let b := FixedIv.ofFrac 15 32  -- (1 - (1/4)^2) / (8 * (1/4)) = (15/16)/2 = 15/32
    let kappa := FixedIv.sub (FixedIv.scaleInt 2 (FixedIv.sub a0Iv FixedIv.one)) (FixedIv.ofFrac 1 9)
    let t0 := FixedIv.ofFrac 109764507 1000000000
    let d0 := FixedIv.add (FixedIv.scaleInt 2 t0) (FixedIv.scaleInt 4 alpha30Iv)
    let ta := FixedIv.add t0 alpha30Iv
    let toIv := FixedIv.divPosInt
      (FixedIv.sub (FixedIv.sub FixedIv.twoPi d0) (FixedIv.scaleInt 2 ta)) 11
    match ordEval toIv, ordEval ta, ownerFnIv q30Iv (FixedIv.scaleInt 2 t0) with
    | some (jo, jop), some (ja, jap), some (f, lp, _, _) =>
      let pIv := FixedIv.sq f
      let co := FixedIv.cos d0
      let si := FixedIv.sin d0
      let w := FixedIv.add (FixedIv.divPosInt si 2)
        (FixedIv.scaleInt 2 (FixedIv.mul b (FixedIv.sub FixedIv.one co)))
      let wp := FixedIv.add (FixedIv.divPosInt co 2)
        (FixedIv.scaleInt 2 (FixedIv.mul b si))
      let val := FixedIv.add
        (FixedIv.sub (FixedIv.add (FixedIv.add (FixedIv.scaleInt 11 jo) (FixedIv.scaleInt 2 ja))
          (FixedIv.mul pIv w)) (FixedIv.ofInt 8))
        kappa
      let cd := FixedIv.add (FixedIv.neg jop) (FixedIv.mul pIv wp)
      let ct := FixedIv.add (FixedIv.add (FixedIv.scaleInt (-2) jop) (FixedIv.scaleInt 2 jap))
        (FixedIv.scaleInt 2 (FixedIv.mul pIv (FixedIv.mul lp w)))
      let res := FixedIv.add ct (FixedIv.scaleInt 2 cd)
      let err := FixedIv.point res.absMax
      let gap := FixedIv.sub (FixedIv.sub val (FixedIv.mul alpha30Iv err)) (FixedIv.scaleInt 37 a0Iv)
      cd.hi < 0 && (FixedIv.ofFrac 1 10).hi < gap.lo
    | _, _, _ => false

theorem checkThreeSpan16_ok : checkThreeSpan16 = true := by
  decide +kernel

/-- Certified `gap2` Branch 3 (`B = 16, e = 0, a = 0, K = 12, d = 2`: `deg_D = 4`
exclusion with `p = 83/125`, `charge = 337/500`, `gap > 1/125`). -/
def checkGap2Branch3 : Bool :=
  let p := FixedIv.ofFrac 83 125
  let zr := FixedIv.ofFrac 272 100
  let tau := FixedIv.ofFrac 395 1000
  let radZ := FixedIv.sub (FixedIv.scaleInt 4 zr) (FixedIv.sq zr)
  match fastSqrt zr, fastSqrt radZ with
  | some srtZ, some srtR =>
    match FixedIv.div FixedIv.one (FixedIv.scaleInt 4 srtZ),
          FixedIv.div (FixedIv.add (FixedIv.sub (FixedIv.ofInt 2) zr) (FixedIv.scaleInt 2 p))
            (FixedIv.scaleInt 4 srtR),
          FixedIv.asin (FixedIv.divPosInt srtZ 2) with
    | some b1, some b2, some asZ =>
      let b := FixedIv.add b1 b2
      let a := FixedIv.sub
        (FixedIv.add (FixedIv.add (FixedIv.divPosInt srtZ 2) (FixedIv.divPosInt srtR 4))
          (FixedIv.mul p asZ))
        (FixedIv.mul b zr)
      match ownerFnIv q30Iv tau with
      | none => false
      | some (f, lp, _, _) =>
        let co := FixedIv.cos tau
        let si := FixedIv.sin tau
        let w := FixedIv.sub si (FixedIv.scaleInt 4 (FixedIv.mul b (FixedIv.sub FixedIv.one co)))
        let wp := FixedIv.sub co (FixedIv.scaleInt 4 (FixedIv.mul b si))
        let f2 := FixedIv.sq f
        let vt := FixedIv.sub (FixedIv.add (FixedIv.divPosInt (FixedIv.mul f2 w) 2) a0Iv) a
        let slope := FixedIv.divPosInt (FixedIv.mul f2 (FixedIv.add (FixedIv.mul lp w) wp)) 2
        let inter := FixedIv.sub vt (FixedIv.mul slope tau)
        if slope.lo ≤ 0 then false
        else
          let outerLo := FixedIv.add (FixedIv.scaleInt 16 inter)
            (FixedIv.mul FixedIv.twoPi (FixedIv.point slope.lo))
          match fastSqrt (FixedIv.add (FixedIv.ofInt 9) (FixedIv.scaleInt 8 p)) with
          | none => false
          | some rt98 =>
            let cosA := FixedIv.divPosInt (FixedIv.sub rt98 FixedIv.one) 4
            match fastSqrt (FixedIv.sub FixedIv.one (FixedIv.sq cosA)) with
            | none => false
            | some sinA =>
              match FixedIv.asin sinA with
              | none => false
              | some asSinA =>
                let jp := FixedIv.sub
                  (FixedIv.mul sinA (FixedIv.add FixedIv.one cosA))
                  (FixedIv.mul p asSinA)
                let charge := FixedIv.ofFrac 337 500
                let loss := FixedIv.sub (FixedIv.sub (FixedIv.scaleInt 6 a0Iv)
                  (FixedIv.scaleInt 2 c1Iv)) (FixedIv.scaleInt 2 charge)
                let gap := FixedIv.add
                  (FixedIv.add (FixedIv.sub (FixedIv.sub outerLo (FixedIv.scaleInt 30 a0Iv))
                    (FixedIv.scaleInt 12 jp)) (FixedIv.mul FixedIv.twoPi p))
                  loss
                (FixedIv.ofFrac 1 125).hi < gap.lo
    | _, _, _ => false
  | _, _ => false

theorem checkGap2Branch3_ok : checkGap2Branch3 = true := by
  decide +kernel

/-- Certified `open_chain` `Lemma 2A` `+2 A_0` margins across all five `N = 30`
layers (`B ∈ {15, 16, 17, 18, 19}`): `(B, b_g_hi_milli, s1_cost_milli)` confirming
`b_g_hi < s1_cost + 2 A_0` (retiring `Q4` from `|C| ≥ 2` on every layer). -/
def openChainLemma2ARows : List (Nat × Int × Int) :=
  [(15, 2763, 2424),
   (16, 4683, 2315),
   (17, 3734, 2242),
   (18, 3224, 2242),
   (19, 1360, 2193)]

def checkOpenChainLemma2A : Bool :=
  openChainLemma2ARows.all fun (_, bgM, costM) =>
    (FixedIv.ofFrac bgM 1000).hi <
      (FixedIv.add (FixedIv.ofFrac costM 1000) (FixedIv.scaleInt 2 a0Iv)).lo

theorem checkOpenChainLemma2A_ok : checkOpenChainLemma2A = true := by
  decide +kernel

theorem openChainLemma2A_sound {B : Nat} {bgM costM : Int}
    (hRow : (B, bgM, costM) ∈ openChainLemma2ARows)
    {baseCost bHi : ℝ} {h s : Nat} (hs : 2 ≤ s)
    (hbg : bHi ≤ (bgM : ℝ) / 1000)
    (hcost : (costM : ℝ) / 1000 ≤ capCharge baseCost h 1)
    (hphys : capCharge baseCost h s ≤ bHi) : False := by
  have hchk := List.all_eq_true.mp checkOpenChainLemma2A_ok (B, bgM, costM) hRow
  have hlt : (FixedIv.ofFrac bgM 1000).hi <
      (FixedIv.add (FixedIv.ofFrac costM 1000) (FixedIv.scaleInt 2 a0Iv)).lo :=
    of_decide_eq_true hchk
  have h1 := (FixedIv.ofFrac_contains (num := bgM) (den := 1000) (by decide)).2
  have h2 := (FixedIv.add_contains
    (FixedIv.ofFrac_contains (num := costM) (den := 1000) (by decide))
    (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 a0Iv_contains)).1
  have hdiv : ((FixedIv.ofFrac bgM 1000).hi : ℝ) / (S : ℝ) <
      ((FixedIv.add (FixedIv.ofFrac costM 1000) (FixedIv.scaleInt 2 a0Iv)).lo : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
  have hmargin : bHi < capCharge baseCost h 1 + 2 * A0 := by
    norm_num at h1 h2
    linarith
  exact open_chain_s_ge_two_exclusion hs hphys hmargin

/-! ### Section 6: Milestone 3 Master Reduction (`no_strict_cover_of_k3_k4_k5`) -/

/-- Exact Milestone 4 combinatorial residual obligations remaining after
Milestone 3 closes all `21` candidate-topology leaves (`Frontend.CandidateExit`),
formalizes the unified `d = 1` ring verifier (`OneDeepRing`), proves the
`m = 29` `-2 A_0` corollaries, and certifies the K1 frontend bounds. -/
structure ResidualKernelObligations where
  /-- Unified `d = 1` radial-slab ring regime (`40` schema-`3011` rows). -/
  oneDeepRing : RadialStrictVoronoiCover 30 radius → Prop
  /-- `K4 v4f` flow-duality regime (including `d = 1` and `m = 29` bundles). -/
  k4Flow : RadialStrictVoronoiCover 30 radius → Prop
  /-- `K3-A` / `K3-Tree` weighted derivation regime (`kind=3`, `kind=31`, `schema=301`). -/
  k3Weighted : RadialStrictVoronoiCover 30 radius → Prop
  /-- `K3-B` two-deep unified regime (`schema=302`). -/
  k3TwoDeep : RadialStrictVoronoiCover 30 radius → Prop
  /-- `K5` geometric obstruction regime (`S0`, `OHP`, `Schur-RLT`). -/
  k5Obstruction : RadialStrictVoronoiCover 30 radius → Prop
  /-- K1 frontend classification reducing every residual competitor into either
  one of the `21` already-excluded candidate leaves or the five M4 kernel regimes. -/
  classify : ∀ D : RadialStrictVoronoiCover 30 radius, ResidualTarget D →
    (∃ (hB : D.B = 16) (k : Fin 21), MatchesCandidateLeaf D hB k) ∨
    oneDeepRing D ∨ k4Flow D ∨ k3Weighted D ∨ k3TwoDeep D ∨ k5Obstruction D

/-- **Milestone 3 Master Reduction Theorem**:
automatically discharges all `21/21` candidate-topology leaves via
`Frontend.CandidateExit.candidate_leaf_excluded`, reducing `NoStrictCover 30 radius`
strictly to the five Milestone 4 combinatorial residual predicates. -/
theorem no_strict_cover_of_k3_k4_k5 (O : ResidualKernelObligations)
    (hD1 : ∀ D, ResidualTarget D → O.oneDeepRing D → False)
    (hK4 : ∀ D, ResidualTarget D → O.k4Flow D → False)
    (hK3A : ∀ D, ResidualTarget D → O.k3Weighted D → False)
    (hK3B : ∀ D, ResidualTarget D → O.k3TwoDeep D → False)
    (hK5 : ∀ D, ResidualTarget D → O.k5Obstruction D → False) :
    NoStrictCover 30 radius := by
  apply no_strict_cover_of_residual
  intro D hT
  rcases O.classify D hT with ⟨hB, k, hMatch⟩ | h1 | h2 | h3 | h4 | h5
  · exact candidate_leaf_excluded k D hB hMatch
  · exact hD1 D hT h1
  · exact hK4 D hT h2
  · exact hK3A D hT h3
  · exact hK3B D hT h4
  · exact hK5 D hT h5

/-- **Milestone 3 Master Reduction with Certified `OneDeepRing` Slab Partitions**:
additionally discharges `O.oneDeepRing` directly from kernel-verified
`checkD1SlabPartition` certificates via `OneDeepRing.d1_slab_partition_excluded`. -/
theorem no_strict_cover_of_k3_k4_k5_with_d1_slabs (O : ResidualKernelObligations)
    (hD1Real : ∀ D, ResidualTarget D → O.oneDeepRing D →
      ∃ (sLo sHi : Int) (leaves : List D1RingLeafCert) (s0Val : ℝ),
        checkD1SlabPartition q30Num q30Den sLo sHi leaves = true ∧
        (sLo : ℝ) / (S : ℝ) ≤ s0Val ∧ s0Val ≤ (sHi : ℝ) / (S : ℝ) ∧
        ∀ cert ∈ leaves, cert.slab.Contains s0Val →
          Nonempty (D1RingRealization q30Num q30Den cert))
    (hK4 : ∀ D, ResidualTarget D → O.k4Flow D → False)
    (hK3A : ∀ D, ResidualTarget D → O.k3Weighted D → False)
    (hK3B : ∀ D, ResidualTarget D → O.k3TwoDeep D → False)
    (hK5 : ∀ D, ResidualTarget D → O.k5Obstruction D → False) :
    NoStrictCover 30 radius := by
  refine no_strict_cover_of_k3_k4_k5 O ?_ hK4 hK3A hK3B hK5
  intro D hT h1
  obtain ⟨sLo, sHi, leaves, s0Val, hpart, hsLo, hsHi, hreal⟩ := hD1Real D hT h1
  exact d1_slab_partition_excluded hpart hsLo hsHi
    (fun cert hmem hcont => Classical.choice (hreal cert hmem hcont))

end DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
