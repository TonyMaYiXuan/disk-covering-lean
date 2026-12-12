module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordWindow

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Bridge.Receiver.BridgeLeaf (Slot ownerAt window)
open Geometry.Basic (cross length length_nonneg)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.K11.Classification.SeventeenEleven.Ear B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain
open B17.Classification.SeventeenEleven.Ear.Compound Exact.Interval Classification.TenInnerRadial Classification.OriginalArea
open scoped BigOperators Classical

def price (two : Bool) : ℚ := if two then 631/50 else 258/25
def den : ℕ := 10^6
def intLower (q : ℚ) : ℤ := ⌊den*q⌋
def trunc (k : ℤ) : ℚ := (k:ℚ)/den
def defaultFee : ℤ := -(100*(den:ℤ))
def chargeBin (A B : Bounds) (p L : ℚ) (v : Band) : ℤ :=
  if v.l≤L then (if safe A B p v then intLower (net A B p v) else defaultFee) else 0

def phases := Vector.ofFn band

def byPhase (src : PhaseBin→Band) (A B : Bounds) (p L : ℚ) (k : PhaseBin) : ℤ :=
  if angleEdge k.val≤L then chargeBin A B p L (src k) else 0

def weightUsing (src : PhaseBin→Band) (two jump : Bool) (i j : Radial) : ℤ :=
  let A:=bin i;let B:=bin j
  if threshold jump A B then
    (List.finRange 2048).foldl (fun z k => min z (byPhase src A B (price two) (limit jump A B) k)) 0
  else defaultFee

def weight := weightUsing band

theorem cached (two jump : Bool) (i j : Radial) : weightUsing phases.get two jump i j=weight two jump i j := by
  have eq : phases.get=band := Exact.Certificate.FiniteTable.vector_get_ofFn band
  rw [eq];rfl

private def radDen : ℕ := 819200000
private def trigDen : ℕ := 10^9
private def zzDen : ℕ := radDen * radDen * trigDen
private def netDen : ℕ := 2000 * radDen * radDen
private def priceMul : ℤ := 13107200000000000000000
private def roofMul : ℤ := 335544320
private def roofCapNum : ℤ := 1744830464000000000000000000
private def threeZZ : ℤ := 3 * (zzDen : ℤ)
private def fourZZ : ℤ := 4 * (zzDen : ℤ)
private def rootScaleSq : ℕ := rootScale * rootScale
private def zzDenSq : ℕ := zzDen * zzDen
private def u3Val : ℕ := Nat.sqrt (3 * rootScaleSq) + 1
private def roof3Sum : ℤ := 3 * (u3Val : ℤ)
private def radNum (j : ℕ) : ℤ := 2876416000 + 45253 * (j : ℤ) ^ 2

private structure PhaseInt where
  sinNum : ℤ
  omCosL : ℤ
  omCosH : ℤ

private def cosBoundsTable : Vector (ℚ × ℚ) 2049 :=
  Vector.ofFn (fun k : Fin 2049 => Exact.Interval.RationalTrig.cosRadianBounds (angleEdge k.val))

private def phaseInts : Vector PhaseInt 2048 :=
  Vector.ofFn (fun k : PhaseBin =>
    let sinNum := ⌊(trigDen : ℚ) * (Exact.Interval.RationalTrig.sinRadianBounds (angleEdge (k.val + 1))).1⌋
    let omCosL := (trigDen : ℤ) + ⌊(trigDen : ℚ) * -(cosBoundsTable[k.val]'(by omega)).2⌋
    let omCosH := (trigDen : ℤ) - ⌊(trigDen : ℚ) * (cosBoundsTable[k.val + 1]'(by omega)).1⌋
    ⟨sinNum, omCosL, omCosH⟩)

private def roofSumOfNat (tn : ℕ) : ℤ :=
  let u1 := Nat.sqrt (tn * rootScaleSq / zzDen) + 1
  let u2 := Nat.sqrt (tn * (4 * zzDen - tn) * rootScaleSq / zzDenSq) + 1
  2 * (u1 : ℤ) + (u2 : ℤ)

private def stepRoofSum (gapSqLo gapSqHi twoABLo twoABHi c1 c2 : ℤ) : ℤ :=
  let (prodLo, prodHi) :=
    if 0 ≤ c1 && c1 ≤ c2 then
      (twoABLo * c1, twoABHi * c2)
    else
      (min (min (twoABLo * c1) (twoABLo * c2)) (min (twoABHi * c1) (twoABHi * c2)),
       max (max (twoABLo * c1) (twoABLo * c2)) (max (twoABHi * c1) (twoABHi * c2)))
  let zzLo := gapSqLo * (trigDen : ℤ) + prodLo
  let zzHi := gapSqHi * (trigDen : ℤ) + prodHi
  if zzHi ≤ threeZZ then
    roofSumOfNat (max 0 zzHi).toNat
  else if threeZZ ≤ zzLo then
    roofSumOfNat (min fourZZ zzLo).toNat
  else
    roof3Sum

private def weightLoop (gapSqLo gapSqHi twoABLo twoABHi abProd priceStep : ℤ) :
    ℕ → ℤ → ℤ → ℤ
  | 0, z, _ => z
  | k + 1, z, zScaled =>
    if hk : k < 2048 then
      let ph := phaseInts[k]
      let baseNum := abProd * ph.sinNum - priceStep * ((k : ℤ) + 1)
      if zScaled ≤ baseNum then
        weightLoop gapSqLo gapSqHi twoABLo twoABHi abProd priceStep k z zScaled
      else
        let roofSum := stepRoofSum gapSqLo gapSqHi twoABLo twoABHi ph.omCosL ph.omCosH
        let val := (baseNum - roofMul * roofSum) / (netDen : ℤ)
        if val < z then
          weightLoop gapSqLo gapSqHi twoABLo twoABHi abProd priceStep k val (val * (netDen : ℤ) + roofCapNum)
        else
          weightLoop gapSqLo gapSqHi twoABLo twoABHi abProd priceStep k z zScaled
    else
      weightLoop gapSqLo gapSqHi twoABLo twoABHi abProd priceStep k z zScaled

@[no_expose] def weightFromLimit (two : Bool) (i j : Radial) (L : ℚ) : ℤ :=
  let kMax : ℕ := if L < 0 then 0 else min 2048 ((⌊(2048 : ℚ) * L⌋).toNat + 1)
  if kMax = 0 then 0
  else
    let aLo := radNum i.val
    let bLo := radNum j.val
    let abProd := aLo * bLo
    let pNum : ℤ := if two then 631 else 516
    if abProd * 25 ≤ pNum * (radDen : ℤ) * (radDen : ℤ) then
      let aHi := radNum (i.val + 1)
      let bHi := radNum (j.val + 1)
      let gLo := aLo - bHi
      let gHi := aHi - bLo
      let gapSqLo := min (min (gLo * gLo) (gLo * gHi)) (min (gHi * gLo) (gHi * gHi))
      let gapSqHi := max (max (gLo * gLo) (gLo * gHi)) (max (gHi * gLo) (gHi * gHi))
      let twoABLo := 2 * abProd
      let twoABHi := 2 * aHi * bHi
      let priceStep := priceMul * pNum
      weightLoop gapSqLo gapSqHi twoABLo twoABHi abProd priceStep kMax 0 roofCapNum
    else
      defaultFee

private theorem radNum_pos (j : ℕ) : 0 < radNum j := by
  unfold radNum; positivity

private theorem radNum_mono (j : ℕ) : radNum j ≤ radNum (j + 1) := by
  have hj : (0 : ℤ) ≤ j := Int.natCast_nonneg j
  unfold radNum; push_cast; nlinarith

private theorem edge_eq_radNum (j : ℕ) :
    edge j = (radNum j : ℚ) / (radDen : ℚ) := by
  unfold edge radNum radDen ownerRange far B18.Classification.Eighteen.Chord.q
  push_cast
  ring

private theorem phaseInts_spec (k : PhaseBin) :
    ((phaseInts[k.val]).sinNum : ℚ) / (trigDen : ℚ) = (band k).sine ∧
    ((phaseInts[k.val]).omCosL : ℚ) / (trigDen : ℚ) = 1 - (band k).cosL ∧
    ((phaseInts[k.val]).omCosH : ℚ) / (trigDen : ℚ) = 1 - (band k).cosH := by
  have hc1 : cosBoundsTable[k.val] = Exact.Interval.RationalTrig.cosRadianBounds (angleEdge k.val) := by
    simp [cosBoundsTable]
  have hc2 : cosBoundsTable[k.val + 1] = Exact.Interval.RationalTrig.cosRadianBounds (angleEdge (k.val + 1)) := by
    simp [cosBoundsTable]
  have hp : phaseInts[k.val] =
      ⟨⌊(trigDen : ℚ) * (Exact.Interval.RationalTrig.sinRadianBounds (angleEdge (k.val + 1))).1⌋,
       (trigDen : ℤ) + ⌊(trigDen : ℚ) * -(cosBoundsTable[k.val]).2⌋,
       (trigDen : ℤ) - ⌊(trigDen : ℚ) * (cosBoundsTable[k.val + 1]).1⌋⟩ := by
    simp [phaseInts]
  rw [hp, hc1, hc2]
  have h10 : (trigDen : ℚ) = (10 : ℚ) ^ 9 := by norm_num [trigDen]
  refine ⟨?_, ?_, ?_⟩
  · simp only [band, floorRat, h10]
  · simp only [band, upperRat, floorRat]
    rw [Int.cast_add, Int.cast_natCast, h10]
    ring
  · simp only [band, floorRat]
    rw [Int.cast_sub, Int.cast_natCast, h10]
    ring

private theorem lowerRootNat_eq (num : ℤ) (den : ℕ) :
    Lower.NativeKernel.Trig.lowerRootNat num den =
      Nat.sqrt (num * (rootScale : ℤ) ^ 2 / (den : ℤ)).toNat := by
  dsimp [Lower.NativeKernel.Trig.lowerRootNat,
    Lower.NativeKernel.Trig.rootScale]
  norm_num [rootScale]

private theorem lowerRoot_eq (x : ℚ) :
    lowerRoot x = (Nat.sqrt (x.num * (rootScale : ℤ) ^ 2 / (x.den : ℤ)).toNat : ℚ) / (rootScale : ℚ) := by
  rw [lowerRoot, lowerRootNat_eq]

private theorem squareOK_always (t : ℚ) : squareOK t := by
  unfold squareOK upperRoot
  rw [lowerRoot_eq t]
  have hs : (0 : ℚ) < (rootScale : ℚ) := by norm_num [rootScale]
  constructor
  · positivity
  · by_cases ht : t ≤ 0
    · exact ht.trans (sq_nonneg _)
    · push Not at ht
      set w : ℕ := (t.num * (rootScale : ℤ) ^ 2 / (t.den : ℤ)).toNat
      have hd : (0 : ℤ) < (t.den : ℤ) := Int.natCast_pos.mpr t.pos
      have hn : 0 ≤ t.num * (rootScale : ℤ) ^ 2 := by
        have : 0 < t.num := Rat.num_pos.mpr ht
        positivity
      have hdiv_nn : 0 ≤ t.num * (rootScale : ℤ) ^ 2 / (t.den : ℤ) := Int.ediv_nonneg hn hd.le
      have hw : (w : ℤ) = t.num * (rootScale : ℤ) ^ 2 / (t.den : ℤ) := Int.toNat_of_nonneg hdiv_nn
      have hlt1 : t.num * (rootScale : ℤ) ^ 2 < ((w : ℤ) + 1) * (t.den : ℤ) := by
        have hrem := Int.emod_lt_of_pos (t.num * (rootScale : ℤ) ^ 2) hd
        have hmod := Int.mul_ediv_add_emod (t.num * (rootScale : ℤ) ^ 2) (t.den : ℤ)
        rw [← hw] at hmod
        nlinarith
      have hlt2 : w + 1 ≤ (Nat.sqrt w + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt w
        nlinarith
      have hlt2' : (w : ℤ) + 1 ≤ ((Nat.sqrt w : ℤ) + 1) ^ 2 := by exact_mod_cast hlt2
      have hprod : t.num * (rootScale : ℤ) ^ 2 ≤ ((Nat.sqrt w : ℤ) + 1) ^ 2 * (t.den : ℤ) :=
        hlt1.le.trans (mul_le_mul_of_nonneg_right hlt2' hd.le)
      have hprodQ : (t.num : ℚ) * (rootScale : ℚ) ^ 2 ≤ ((Nat.sqrt w : ℚ) + 1) ^ 2 * (t.den : ℚ) := by
        exact_mod_cast hprod
      have htd : (0 : ℚ) < (t.den : ℚ) := by exact_mod_cast t.pos
      have hnum : t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm
      rw [hnum]
      have hcomb : (Nat.sqrt w : ℚ) / (rootScale : ℚ) + 1 / (rootScale : ℚ) =
          ((Nat.sqrt w : ℚ) + 1) / (rootScale : ℚ) := by ring
      rw [hcomb, div_pow, div_le_div_iff₀ htd (pow_pos hs 2)]
      exact hprodQ

private theorem lowerRoot_nat_div (n d : ℕ) (hd : 0 < d) :
    lowerRoot ((n : ℚ) / (d : ℚ)) = (Nat.sqrt (n * rootScaleSq / d) : ℚ) / (rootScale : ℚ) := by
  rw [lowerRoot_eq]
  set q : ℚ := (n : ℚ) / (d : ℚ)
  have hq_nn : 0 ≤ q := by positivity
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nn
  have hden_pos : 0 < q.den := q.pos
  have hrel : q.num * (d : ℤ) = (n : ℤ) * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (n : ℚ) / (d : ℚ) := Rat.num_div_den q
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hqQ : (q.den : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have h2 : (q.num : ℚ) * (d : ℚ) = (n : ℚ) * (q.den : ℚ) := by
      field_simp [hdQ, hqQ] at h1; linarith
    exact_mod_cast h2
  have hnat : q.num.toNat * d = n * q.den := by
    have h3 : ((q.num.toNat : ℤ) * (d : ℤ)) = (n : ℤ) * (q.den : ℤ) := by
      rwa [Int.toNat_of_nonneg hnum_nn]
    exact_mod_cast h3
  have hdiv : (q.num * (rootScale : ℤ) ^ 2 / (q.den : ℤ)).toNat = q.num.toNat * rootScaleSq / q.den := by
    have hsq : ((rootScale : ℤ) ^ 2) = (rootScaleSq : ℤ) := by simp [rootScaleSq, pow_two]
    rw [hsq, ← Int.toNat_of_nonneg hnum_nn]
    norm_cast
  have hwhole : (q.num * (rootScale : ℤ) ^ 2 / (q.den : ℤ)).toNat = n * rootScaleSq / d := by
    rw [hdiv]
    calc
      q.num.toNat * rootScaleSq / q.den
          = (q.num.toNat * rootScaleSq * d) / (q.den * d) := (Nat.mul_div_mul_right _ _ hd).symm
      _ = (q.num.toNat * d * rootScaleSq) / (d * q.den) := by ring_nf
      _ = (n * q.den * rootScaleSq) / (d * q.den) := by rw [hnat]
      _ = (n * rootScaleSq * q.den) / (d * q.den) := by ring_nf
      _ = n * rootScaleSq / d := Nat.mul_div_mul_right _ _ hden_pos
  rw [hwhole]

private theorem lowerRoot_sq_le {x : ℚ} (hx : 0 ≤ x) : (lowerRoot x) ^ 2 ≤ x := by
  rw [lowerRoot_eq x]
  have hs : (0 : ℚ) < (rootScale : ℚ) := by norm_num [rootScale]
  set w : ℕ := (x.num * (rootScale : ℤ) ^ 2 / (x.den : ℤ)).toNat
  have hd : (0 : ℤ) < (x.den : ℤ) := Int.natCast_pos.mpr x.pos
  have hn : 0 ≤ x.num * (rootScale : ℤ) ^ 2 := by
    have : 0 ≤ x.num := Rat.num_nonneg.mpr hx
    positivity
  have hw : (w : ℤ) = x.num * (rootScale : ℤ) ^ 2 / (x.den : ℤ) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg hn hd.le)
  have hsq : (Nat.sqrt w) ^ 2 ≤ w := by simpa [sq] using Nat.sqrt_le w
  have hsqZ : ((Nat.sqrt w : ℤ) ^ 2) ≤ (w : ℤ) := by exact_mod_cast hsq
  have hmul : (w : ℤ) * (x.den : ℤ) ≤ x.num * (rootScale : ℤ) ^ 2 := by
    have hrem := Int.emod_nonneg (x.num * (rootScale : ℤ) ^ 2) hd.ne'
    have hmod := Int.mul_ediv_add_emod (x.num * (rootScale : ℤ) ^ 2) (x.den : ℤ)
    rw [← hw] at hmod
    nlinarith
  have hprod : ((Nat.sqrt w : ℤ) ^ 2) * (x.den : ℤ) ≤ x.num * (rootScale : ℤ) ^ 2 :=
    (mul_le_mul_of_nonneg_right hsqZ hd.le).trans hmul
  have hprodQ : ((Nat.sqrt w : ℚ) ^ 2) * (x.den : ℚ) ≤ (x.num : ℚ) * (rootScale : ℚ) ^ 2 := by
    exact_mod_cast hprod
  have htd : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.pos
  rw [← Rat.num_div_den x, div_pow, div_le_div_iff₀ (pow_pos hs 2) htd]
  exact hprodQ

private theorem roof_le_cap {t : ℚ} (h0 : 0 ≤ t) (h4 : t ≤ 4) : roof t ≤ 13 / 10 := by
  have hq : 0 ≤ 4 * t - t ^ 2 := by nlinarith
  have h1 : ((lowerRoot t : ℚ) : ℝ) ≤ Real.sqrt (t : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast lowerRoot_sq_le h0
  have h2 : ((lowerRoot (4 * t - t ^ 2) : ℚ) : ℝ) ≤ Real.sqrt ((4 * t - t ^ 2 : ℚ) : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast lowerRoot_sq_le hq
  have hreal : (roof t : ℝ) ≤ (13 / 10 : ℚ) := by
    set s : ℝ := Real.sqrt 3
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    set a : ℝ := Real.sqrt (t : ℝ)
    set b : ℝ := Real.sqrt ((4 * t - t ^ 2 : ℚ) : ℝ)
    have ha2 : a ^ 2 = (t : ℝ) := Real.sq_sqrt (by exact_mod_cast h0)
    have hb2 : b ^ 2 = 4 * (t : ℝ) - (t : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by exact_mod_cast hq)]; push_cast; ring
    have ha_le : 2 * s * a ≤ 3 + (t : ℝ) := by nlinarith [sq_nonneg (s - a), hs2, ha2]
    have hb_le : 2 * s * b ≤ 3 + (4 * (t : ℝ) - (t : ℝ) ^ 2) := by nlinarith [sq_nonneg (s - b), hs2, hb2]
    have hcomb : 2 * s * (2 * a + b) ≤ 6 * s ^ 2 := by nlinarith [sq_nonneg ((t : ℝ) - 3), hs2, ha_le, hb_le]
    have hsum : 2 * a + b ≤ 3 * s := by nlinarith
    have hs_ub : s ≤ 17321 / 10000 := by
      have : s ^ 2 ≤ (17321 / 10000 : ℝ) ^ 2 := by rw [hs2]; norm_num
      nlinarith [sq_nonneg (17321 / 10000 - s)]
    have hroof : (roof t : ℝ) = ((lowerRoot t : ℚ) : ℝ) / 2 + ((lowerRoot (4 * t - t ^ 2) : ℚ) : ℝ) / 4 +
        3 / (4 * (rootScale : ℝ)) := by
      unfold roof upperRoot; push_cast; ring
    rw [hroof]
    norm_num [rootScale]
    linarith
  exact_mod_cast hreal

private theorem floor_int_div_nat (N : ℤ) (M : ℕ) (hM : 0 < M) :
    ⌊(N : ℚ) / (M : ℚ)⌋ = N / (M : ℤ) := by
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hMz : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  rw [Int.floor_eq_iff]
  have hmod := Int.mul_ediv_add_emod N (M : ℤ)
  have hr0 := Int.emod_nonneg N hMz.ne'
  have hr1 := Int.emod_lt_of_pos N hMz
  constructor
  · rw [le_div_iff₀ hMq]
    exact_mod_cast (by linarith : (N / (M : ℤ)) * (M : ℤ) ≤ N)
  · rw [div_lt_iff₀ hMq]
    exact_mod_cast (by linarith : N < (N / (M : ℤ) + 1) * (M : ℤ))

private theorem roof_of_nat_div (tn : ℕ) (htn : tn ≤ 4 * zzDen) :
    roof ((tn : ℚ) / (zzDen : ℚ)) = (roofSumOfNat tn : ℚ) / (4 * (rootScale : ℚ)) := by
  have hzz : 0 < zzDen := by norm_num [zzDen, radDen, trigDen]
  have hzz2 : 0 < zzDenSq := Nat.mul_pos hzz hzz
  have h1 : lowerRoot ((tn : ℚ) / (zzDen : ℚ)) =
      (Nat.sqrt (tn * rootScaleSq / zzDen) : ℚ) / (rootScale : ℚ) :=
    lowerRoot_nat_div tn zzDen hzz
  have h4eq : 4 * ((tn : ℚ) / (zzDen : ℚ)) - ((tn : ℚ) / (zzDen : ℚ)) ^ 2 =
      ((tn * (4 * zzDen - tn) : ℕ) : ℚ) / (zzDenSq : ℚ) := by
    have hsub : ((4 * zzDen - tn : ℕ) : ℚ) = 4 * (zzDen : ℚ) - (tn : ℚ) := by
      rw [Nat.cast_sub htn]; push_cast; ring
    have hzd : (zzDen : ℚ) ≠ 0 := by exact_mod_cast hzz.ne'
    have hzd2 : (zzDenSq : ℚ) = (zzDen : ℚ) * (zzDen : ℚ) := by simp [zzDenSq]
    rw [Nat.cast_mul, hsub, hzd2]
    field_simp [hzd]
  have h2 : lowerRoot (4 * ((tn : ℚ) / (zzDen : ℚ)) - ((tn : ℚ) / (zzDen : ℚ)) ^ 2) =
      (Nat.sqrt (tn * (4 * zzDen - tn) * rootScaleSq / zzDenSq) : ℚ) / (rootScale : ℚ) := by
    rw [h4eq]
    exact lowerRoot_nat_div (tn * (4 * zzDen - tn)) zzDenSq hzz2
  unfold roof upperRoot roofSumOfNat
  rw [h1, h2]
  push_cast
  ring

private theorem roof_three :
    roof (3 : ℚ) = (roof3Sum : ℚ) / (4 * (rootScale : ℚ)) := by
  have h1 : lowerRoot (3 : ℚ) = (Nat.sqrt (3 * rootScaleSq) : ℚ) / (rootScale : ℚ) := by
    have := lowerRoot_nat_div 3 1 (by norm_num)
    simpa using this
  have h4 : (4 * (3 : ℚ) - (3 : ℚ) ^ 2) = 3 := by norm_num
  unfold roof upperRoot roof3Sum u3Val
  rw [h4, h1]
  push_cast
  ring

private theorem mulBounds_scaled {a b c d : ℤ} {D1 D2 : ℕ} (h1 : 0 < D1) (h2 : 0 < D2) :
    mulBounds ⟨(a : ℚ) / D1, (b : ℚ) / D1⟩ ⟨(c : ℚ) / D2, (d : ℚ) / D2⟩ =
      ⟨((min (min (a * c) (a * d)) (min (b * c) (b * d)) : ℤ) : ℚ) / ((D1 * D2 : ℕ) : ℚ),
       ((max (max (a * c) (a * d)) (max (b * c) (b * d)) : ℤ) : ℚ) / ((D1 * D2 : ℕ) : ℚ)⟩ := by
  have hd : (0 : ℚ) < ((D1 * D2 : ℕ) : ℚ) := by positivity
  have hdiv (x y : ℤ) : ((x : ℚ) / D1) * ((y : ℚ) / D2) = ((x * y : ℤ) : ℚ) / ((D1 * D2 : ℕ) : ℚ) := by
    push_cast; ring
  unfold mulBounds
  simp only [hdiv]
  have hmin (u v : ℤ) : min ((u : ℚ) / ((D1 * D2 : ℕ) : ℚ)) ((v : ℚ) / ((D1 * D2 : ℕ) : ℚ)) =
      ((min u v : ℤ) : ℚ) / ((D1 * D2 : ℕ) : ℚ) := by
    rw [min_div_div_right hd.le]; push_cast; rfl
  have hmax (u v : ℤ) : max ((u : ℚ) / ((D1 * D2 : ℕ) : ℚ)) ((v : ℚ) / ((D1 * D2 : ℕ) : ℚ)) =
      ((max u v : ℤ) : ℚ) / ((D1 * D2 : ℕ) : ℚ) := by
    rw [max_div_div_right hd.le]; push_cast; rfl
  simp only [hmin, hmax]

private theorem foldl_finRange_eq_range {N : ℕ} (f : Fin N → ℤ) (z : ℤ) :
    (List.finRange N).foldl (fun acc k => min acc (f k)) z =
      (List.range N).foldl (fun acc m => min acc (if hm : m < N then f ⟨m, hm⟩ else 0)) z := by
  have hmap : List.finRange N = (List.range N).pmap Fin.mk (fun _ h => List.mem_range.mp h) := by
    apply List.ext_getElem
    · simp
    · intro n h1 h2; simp
  rw [hmap]
  have hfold : ∀ (l : List ℕ) (hl : ∀ m ∈ l, m < N) (acc : ℤ),
      (l.pmap Fin.mk hl).foldl (fun acc k => min acc (f k)) acc =
        l.foldl (fun acc m => min acc (if hm : m < N then f ⟨m, hm⟩ else 0)) acc := by
    intro l hl acc
    induction l generalizing acc with
    | nil => rfl
    | cons a t iht =>
      have ha : a < N := hl a List.mem_cons_self
      simp only [List.pmap, List.foldl_cons, ha, ↓reduceDIte]
      exact iht (fun m hm => hl m (List.mem_cons_of_mem _ hm)) _
  exact hfold (List.range N) (fun _ h => List.mem_range.mp h) z

private theorem foldl_min_shift {α : Type*} (f : α → ℤ) (l : List α) (a b : ℤ) :
    l.foldl (fun acc x => min acc (f x)) (min a b) =
      min (l.foldl (fun acc x => min acc (f x)) a) b := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hcomm : min (min a b) (f x) = min (min a (f x)) b := by omega
    rw [hcomm, ih]

private theorem foldl_min_le_init {α : Type*} (f : α → ℤ) (l : List α) (z : ℤ) :
    l.foldl (fun acc x => min acc (f x)) z ≤ z := by
  induction l generalizing z with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (ih (min z (f x))).trans (min_le_left _ _)

private theorem weightStep_eq
    {A B : Bounds} {aLo aHi bLo bHi : ℤ}
    (ha0 : 0 < aLo) (hb0 : 0 < bLo) (haM : aLo ≤ aHi) (hbM : bLo ≤ bHi)
    (hA : A = ⟨(aLo : ℚ) / radDen, (aHi : ℚ) / radDen⟩)
    (hB : B = ⟨(bLo : ℚ) / radDen, (bHi : ℚ) / radDen⟩)
    {p : ℚ} {pNum : ℤ} (hp_eq : p = (pNum : ℚ) / 50)
    {v : Band} {m : ℕ} {sinNum c1 c2 : ℤ}
    (hv_h : v.h = ((m + 1 : ℕ) : ℚ) / 2048)
    (hsin : (sinNum : ℚ) / (trigDen : ℚ) = v.sine)
    (hc1 : (c1 : ℚ) / (trigDen : ℚ) = 1 - v.cosL)
    (hc2 : (c2 : ℚ) / (trigDen : ℚ) = 1 - v.cosH) :
    let gLo := aLo - bHi
    let gHi := aHi - bLo
    let gapSqLo := min (min (gLo * gLo) (gLo * gHi)) (min (gHi * gLo) (gHi * gHi))
    let gapSqHi := max (max (gLo * gLo) (gLo * gHi)) (max (gHi * gLo) (gHi * gHi))
    let abProd := aLo * bLo
    let twoABLo := 2 * abProd
    let twoABHi := 2 * aHi * bHi
    let priceStep := priceMul * pNum
    let baseNum := abProd * sinNum - priceStep * ((m : ℤ) + 1)
    let rSum := stepRoofSum gapSqLo gapSqHi twoABLo twoABHi c1 c2
    intLower (net A B p v) = (baseNum - roofMul * rSum) / (netDen : ℤ) ∧
      roofMul * rSum ≤ roofCapNum := by
  intro gLo gHi gapSqLo gapSqHi abProd twoABLo twoABHi priceStep baseNum rSum
  let pr := if 0 ≤ c1 && c1 ≤ c2 then (twoABLo * c1, twoABHi * c2)
    else (min (min (twoABLo * c1) (twoABLo * c2)) (min (twoABHi * c1) (twoABHi * c2)),
          max (max (twoABLo * c1) (twoABLo * c2)) (max (twoABHi * c1) (twoABHi * c2)))
  let zzLo := gapSqLo * (trigDen : ℤ) + pr.1
  let zzHi := gapSqHi * (trigDen : ℤ) + pr.2
  have h2ab0 : 0 ≤ twoABLo := by dsimp [twoABLo, abProd]; nlinarith
  have h2abM : twoABLo ≤ twoABHi := by dsimp [twoABLo, twoABHi, abProd]; nlinarith
  have hR : 0 < radDen := by norm_num [radDen]
  have hT : 0 < trigDen := by norm_num [trigDen]
  have hN : 0 < netDen := by norm_num [netDen, radDen]
  have hgap : gap A B = ⟨(gLo : ℚ) / radDen, (gHi : ℚ) / radDen⟩ := by
    rw [gap, hA, hB, subBounds, addBounds, negBounds]
    dsimp [gLo, gHi]
    congr 1 <;> push_cast <;> ring
  have hgapSq : mulBounds (gap A B) (gap A B) =
      ⟨(gapSqLo : ℚ) / ((radDen * radDen : ℕ) : ℚ), (gapSqHi : ℚ) / ((radDen * radDen : ℕ) : ℚ)⟩ := by
    rw [hgap]
    exact mulBounds_scaled hR hR
  have htwoAB : scaleBounds (mulBounds A B) 2 =
      ⟨(twoABLo : ℚ) / ((radDen * radDen : ℕ) : ℚ), (twoABHi : ℚ) / ((radDen * radDen : ℕ) : ℚ)⟩ := by
    rw [hA, hB, mulBounds_scaled hR hR, scaleBounds, pointBounds]
    have h1 : aLo * bLo ≤ aLo * bHi := mul_le_mul_of_nonneg_left hbM ha0.le
    have h2 : aLo * bLo ≤ aHi * bLo := mul_le_mul_of_nonneg_right haM hb0.le
    have h3 : aLo * bHi ≤ aHi * bHi := mul_le_mul_of_nonneg_right haM (hb0.le.trans hbM)
    have h4 : aHi * bLo ≤ aHi * bHi := mul_le_mul_of_nonneg_left hbM (ha0.le.trans haM)
    have h5 : aLo * bLo ≤ aHi * bHi := h1.trans h3
    have hlo : min (min (aLo * bLo) (aLo * bHi)) (min (aHi * bLo) (aHi * bHi)) = aLo * bLo := by
      rw [min_eq_left h1, min_eq_left h4, min_eq_left h2]
    have hhi : max (max (aLo * bLo) (aLo * bHi)) (max (aHi * bLo) (aHi * bHi)) = aHi * bHi := by
      rw [max_eq_right h1, max_eq_right h4, max_eq_right h3]
    rw [hlo, hhi]
    have h2eq : (2 : ℚ) = ((2 : ℤ) : ℚ) / ((1 : ℕ) : ℚ) := by norm_num
    rw [h2eq, mulBounds_scaled (mul_pos hR hR) (by norm_num)]
    have h2m : aLo * bLo * 2 ≤ aHi * bHi * 2 := mul_le_mul_of_nonneg_right h5 (by norm_num)
    have hl2 : min (min (aLo * bLo * 2) (aLo * bLo * 2)) (min (aHi * bHi * 2) (aHi * bHi * 2)) = twoABLo := by
      rw [min_self, min_self, min_eq_left h2m]; dsimp [twoABLo, abProd]; ring
    have hh2 : max (max (aLo * bLo * 2) (aLo * bLo * 2)) (max (aHi * bHi * 2) (aHi * bHi * 2)) = twoABHi := by
      rw [max_self, max_self, max_eq_right h2m]; dsimp [twoABHi]; ring
    rw [hl2, hh2]
    simp
  have hbase : (den : ℚ) * (A.lo * B.lo / 2 * v.sine - p * v.h) =
      (baseNum : ℚ) / (netDen : ℚ) := by
    rw [hA, hB, ← hsin, hp_eq, hv_h]
    dsimp only [baseNum, abProd, priceStep, den, radDen, trigDen, netDen, priceMul]
    push_cast
    ring
  have hpr : pr = (min (min (twoABLo * c1) (twoABLo * c2)) (min (twoABHi * c1) (twoABHi * c2)),
      max (max (twoABLo * c1) (twoABLo * c2)) (max (twoABHi * c1) (twoABHi * c2))) := by
    dsimp [pr]
    split_ifs with hcs
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
      obtain ⟨h10, h12⟩ := hcs
      have h1 : twoABLo * c1 ≤ twoABLo * c2 := mul_le_mul_of_nonneg_left h12 h2ab0
      have h2 : twoABLo * c1 ≤ twoABHi * c1 := mul_le_mul_of_nonneg_right h2abM h10
      have h4 : twoABLo * c2 ≤ twoABHi * c2 := mul_le_mul_of_nonneg_right h2abM (h10.trans h12)
      have h5 : twoABHi * c1 ≤ twoABHi * c2 := mul_le_mul_of_nonneg_left h12 (h2ab0.trans h2abM)
      exact Prod.ext
        (by rw [min_eq_left h1, min_eq_left h5, min_eq_left h2])
        (by rw [max_eq_right h1, max_eq_right h5, max_eq_right h4])
    · rfl
  have hzz_eq : zz A B v = ⟨(zzLo : ℚ) / (zzDen : ℚ), (zzHi : ℚ) / (zzDen : ℚ)⟩ := by
    unfold zz
    rw [hgapSq, htwoAB, ← hc1, ← hc2]
    rw [mulBounds_scaled (mul_pos hR hR) hT, addBounds]
    have hpr1 : pr.1 = min (min (twoABLo * c1) (twoABLo * c2)) (min (twoABHi * c1) (twoABHi * c2)) :=
      congrArg Prod.fst hpr
    have hpr2 : pr.2 = max (max (twoABLo * c1) (twoABLo * c2)) (max (twoABHi * c1) (twoABHi * c2)) :=
      congrArg Prod.snd hpr
    rw [← hpr1, ← hpr2]
    have hzd : (zzDen : ℚ) = ((radDen * radDen * trigDen : ℕ) : ℚ) := by simp [zzDen]
    rw [hzd]
    dsimp [zzLo, zzHi]
    have hR2 : ((radDen * radDen : ℕ) : ℚ) ≠ 0 := by positivity
    have hTq : (trigDen : ℚ) ≠ 0 := by positivity
    congr 1 <;> (push_cast; field_simp [hR2, hTq])
  have hpeak_bounds : 0 ≤ peak (zz A B v) ∧ peak (zz A B v) ≤ 4 := by
    unfold peak
    split_ifs with h1 h2
    · exact ⟨le_max_left _ _, max_le (by norm_num) (h1.trans (by norm_num))⟩
    · exact ⟨le_min (by norm_num) ((by norm_num : (0 : ℚ) ≤ 3).trans h2), min_le_left _ _⟩
    · constructor <;> norm_num
  have hroof_eq : roof (peak (zz A B v)) = (rSum : ℚ) / (4 * (rootScale : ℚ)) := by
    rw [hzz_eq]
    unfold peak
    have hzz_pos : (0 : ℚ) < (zzDen : ℚ) := by unfold zzDen radDen trigDen; norm_num
    have h3 : (3 : ℚ) = (threeZZ : ℚ) / (zzDen : ℚ) := by
      unfold threeZZ; push_cast; field_simp [hzz_pos.ne']
    have h4 : (4 : ℚ) = (fourZZ : ℚ) / (zzDen : ℚ) := by
      unfold fourZZ; push_cast; field_simp [hzz_pos.ne']
    have hcmp1 : ((zzHi : ℚ) / (zzDen : ℚ) ≤ 3) ↔ zzHi ≤ threeZZ := by
      rw [h3, div_le_div_iff_of_pos_right hzz_pos]; exact_mod_cast Iff.rfl
    have hcmp2 : (3 ≤ (zzLo : ℚ) / (zzDen : ℚ)) ↔ threeZZ ≤ zzLo := by
      rw [h3, div_le_div_iff_of_pos_right hzz_pos]; exact_mod_cast Iff.rfl
    dsimp only [rSum, stepRoofSum]
    change _ = ((if zzHi ≤ threeZZ then roofSumOfNat (max 0 zzHi).toNat
      else if threeZZ ≤ zzLo then roofSumOfNat (min fourZZ zzLo).toNat else roof3Sum : ℤ) : ℚ) / (4 * (rootScale : ℚ))
    by_cases hle1 : zzHi ≤ threeZZ
    · have hle1' : (zzHi : ℚ) / (zzDen : ℚ) ≤ 3 := hcmp1.mpr hle1
      simp only [hle1, hle1', ↓reduceIte]
      have hnn : 0 ≤ max 0 zzHi := le_max_left _ _
      have hle : (max 0 zzHi).toNat ≤ 4 * zzDen := by
        have h03 : 0 ≤ threeZZ := by norm_num [threeZZ, zzDen, radDen, trigDen]
        have h34 : threeZZ ≤ fourZZ := by norm_num [threeZZ, fourZZ, zzDen, radDen, trigDen]
        have hmax_le : max 0 zzHi ≤ fourZZ := max_le (h03.trans h34) (hle1.trans h34)
        have hcast : ((max 0 zzHi).toNat : ℤ) ≤ (4 * zzDen : ℕ) := by
          rw [Int.toNat_of_nonneg hnn]; simpa [fourZZ] using hmax_le
        exact_mod_cast hcast
      have hmax : max (0 : ℚ) ((zzHi : ℚ) / (zzDen : ℚ)) =
          (((max 0 zzHi).toNat : ℕ) : ℚ) / (zzDen : ℚ) := by
        have h0 : (0 : ℚ) = ((0 : ℤ) : ℚ) / (zzDen : ℚ) := by simp
        rw [h0, max_div_div_right hzz_pos.le]
        have hto : ((max 0 zzHi).toNat : ℤ) = max 0 zzHi := Int.toNat_of_nonneg hnn
        have htoQ : (((max 0 zzHi).toNat : ℕ) : ℚ) = ((max 0 zzHi : ℤ) : ℚ) := by exact_mod_cast hto
        rw [htoQ, Int.cast_max]
      rw [hmax]
      exact roof_of_nat_div _ hle
    · have hle1' : ¬((zzHi : ℚ) / (zzDen : ℚ) ≤ 3) := mt hcmp1.mp hle1
      simp only [hle1, hle1', ↓reduceIte]
      by_cases hle2 : threeZZ ≤ zzLo
      · have hle2' : 3 ≤ (zzLo : ℚ) / (zzDen : ℚ) := hcmp2.mpr hle2
        simp only [hle2, hle2', ↓reduceIte]
        have hnn : 0 ≤ min fourZZ zzLo := by
          have h03 : 0 ≤ threeZZ := by norm_num [threeZZ, zzDen, radDen, trigDen]
          have h04 : 0 ≤ fourZZ := by norm_num [fourZZ, zzDen, radDen, trigDen]
          exact le_min h04 (h03.trans hle2)
        have hle : (min fourZZ zzLo).toNat ≤ 4 * zzDen := by
          have hcast : ((min fourZZ zzLo).toNat : ℤ) ≤ (4 * zzDen : ℕ) := by
            rw [Int.toNat_of_nonneg hnn]; simp [fourZZ]
          exact_mod_cast hcast
        have hmin : min (4 : ℚ) ((zzLo : ℚ) / (zzDen : ℚ)) =
            (((min fourZZ zzLo).toNat : ℕ) : ℚ) / (zzDen : ℚ) := by
          rw [h4, min_div_div_right hzz_pos.le]
          have hto : ((min fourZZ zzLo).toNat : ℤ) = min fourZZ zzLo := Int.toNat_of_nonneg hnn
          have htoQ : (((min fourZZ zzLo).toNat : ℕ) : ℚ) = ((min fourZZ zzLo : ℤ) : ℚ) := by exact_mod_cast hto
          rw [htoQ, Int.cast_min]
        rw [hmin]
        exact roof_of_nat_div _ hle
      · have hle2' : ¬(3 ≤ (zzLo : ℚ) / (zzDen : ℚ)) := mt hcmp2.mp hle2
        simp only [hle2, hle2', ↓reduceIte]
        exact roof_three
  have hval_eq : intLower (net A B p v) = (baseNum - roofMul * rSum) / (netDen : ℤ) := by
    unfold intLower net
    have hnet : (den : ℚ) * (A.lo * B.lo / 2 * v.sine - p * v.h - roof (peak (zz A B v))) =
        ((baseNum - roofMul * rSum : ℤ) : ℚ) / (netDen : ℚ) := by
      rw [mul_sub, hbase, hroof_eq]
      unfold den roofMul rootScale netDen radDen
      push_cast
      ring
    rw [hnet]
    exact floor_int_div_nat _ _ hN
  have hroof_cap : roofMul * rSum ≤ roofCapNum := by
    have hcap := roof_le_cap hpeak_bounds.1 hpeak_bounds.2
    rw [hroof_eq] at hcap
    have hcapQ : ((roofMul * rSum : ℤ) : ℚ) ≤ (roofCapNum : ℚ) := by
      have h1 : (rSum : ℚ) ≤ (13 / 10 : ℚ) * (4 * (rootScale : ℚ)) := by
        rwa [div_le_iff₀ (by norm_num [rootScale] : (0 : ℚ) < 4 * rootScale)] at hcap
      have h2 : (roofMul : ℚ) * (rSum : ℚ) ≤ (roofMul : ℚ) * ((13 / 10 : ℚ) * (4 * (rootScale : ℚ))) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num [roofMul])
      have h3 : (roofMul : ℚ) * ((13 / 10 : ℚ) * (4 * (rootScale : ℚ))) = (roofCapNum : ℚ) := by
        norm_num [roofMul, rootScale, roofCapNum]
      push_cast
      linarith
    exact_mod_cast hcapQ
  exact ⟨hval_eq, hroof_cap⟩

private theorem weightLoop_eq (two : Bool) (i j : Radial) (k : ℕ) (hk : k ≤ 2048) (z : ℤ) :
    let aLo := radNum i.val
    let aHi := radNum (i.val + 1)
    let bLo := radNum j.val
    let bHi := radNum (j.val + 1)
    let gLo := aLo - bHi
    let gHi := aHi - bLo
    let gapSqLo := min (min (gLo * gLo) (gLo * gHi)) (min (gHi * gLo) (gHi * gHi))
    let gapSqHi := max (max (gLo * gLo) (gLo * gHi)) (max (gHi * gLo) (gHi * gHi))
    let abProd := aLo * bLo
    let twoABLo := 2 * abProd
    let twoABHi := 2 * aHi * bHi
    let pNum : ℤ := if two then 631 else 516
    let priceStep := priceMul * pNum
    weightLoop gapSqLo gapSqHi twoABLo twoABHi abProd priceStep k z (z * (netDen : ℤ) + roofCapNum) =
      (List.range k).foldl (fun acc m =>
        min acc (if hm : m < 2048 then intLower (net (bin i) (bin j) (price two) (band ⟨m, hm⟩)) else 0)) z := by
  intro aLo aHi bLo bHi gLo gHi gapSqLo gapSqHi abProd twoABLo twoABHi pNum priceStep
  have ha0 : 0 < aLo := radNum_pos i.val
  have hb0 : 0 < bLo := radNum_pos j.val
  have haM : aLo ≤ aHi := radNum_mono i.val
  have hbM : bLo ≤ bHi := radNum_mono j.val
  have hN : (0 : ℤ) < (netDen : ℤ) := by norm_num [netDen, radDen]
  have hA : bin i = ⟨(aLo : ℚ) / radDen, (aHi : ℚ) / radDen⟩ := by
    simp [bin, edge_eq_radNum, aLo, aHi]
  have hB : bin j = ⟨(bLo : ℚ) / radDen, (bHi : ℚ) / radDen⟩ := by
    simp [bin, edge_eq_radNum, bLo, bHi]
  have hp_eq : price two = (pNum : ℚ) / 50 := by
    cases two <;> norm_num [price, pNum]
  induction k generalizing z with
  | zero => simp [weightLoop]
  | succ m ih =>
    have hm : m < 2048 := by omega
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← foldl_min_shift]
    simp only [hm, ↓reduceDIte]
    have hph := phaseInts_spec ⟨m, hm⟩
    have hstep := weightStep_eq ha0 hb0 haM hbM hA hB hp_eq
      (v := band ⟨m, hm⟩) (m := m) (sinNum := (phaseInts[m]).sinNum)
      (c1 := (phaseInts[m]).omCosL) (c2 := (phaseInts[m]).omCosH)
      rfl hph.1 hph.2.1 hph.2.2
    obtain ⟨hval_eq, hroof_cap⟩ := hstep
    rw [weightLoop]
    simp only [hm, ↓reduceDIte]
    rw [hval_eq]
    by_cases hskip : z * (netDen : ℤ) + roofCapNum ≤ abProd * (phaseInts[m]).sinNum - priceStep * ((m : ℤ) + 1)
    · simp only [hskip, ↓reduceIte]
      have hge : z ≤ (abProd * (phaseInts[m]).sinNum - priceStep * ((m : ℤ) + 1) -
          roofMul * stepRoofSum gapSqLo gapSqHi twoABLo twoABHi (phaseInts[m]).omCosL (phaseInts[m]).omCosH) / (netDen : ℤ) :=
        (Int.le_ediv_iff_mul_le hN).mpr (by linarith)
      rw [min_eq_left hge]
      exact ih (by omega) z
    · simp only [hskip, ↓reduceIte]
      by_cases hlt : (abProd * (phaseInts[m]).sinNum - priceStep * ((m : ℤ) + 1) -
          roofMul * stepRoofSum gapSqLo gapSqHi twoABLo twoABHi (phaseInts[m]).omCosL (phaseInts[m]).omCosH) / (netDen : ℤ) < z
      · simp only [hlt, ↓reduceIte]
        rw [min_eq_right hlt.le]
        exact ih (by omega) _
      · simp only [hlt, ↓reduceIte]
        rw [min_eq_left (not_lt.mp hlt)]
        exact ih (by omega) z

theorem weightFromLimit_eq_fold (two : Bool) (i j : Radial) (L : ℚ) :
    weightFromLimit two i j L =
      (List.finRange 2048).foldl (fun z k => min z (byPhase phases.get (bin i) (bin j) (price two) L k)) 0 := by
  have hph : phases.get = band := Exact.Certificate.FiniteTable.vector_get_ofFn band
  rw [hph]
  let g : ℕ → ℤ := fun m =>
    if hm : m < 2048 then byPhase band (bin i) (bin j) (price two) L ⟨m, hm⟩ else 0
  have hrange : (List.finRange 2048).foldl (fun z k => min z (byPhase band (bin i) (bin j) (price two) L k)) 0 =
      (List.range 2048).foldl (fun z m => min z (g m)) 0 :=
    foldl_finRange_eq_range (fun k => byPhase band (bin i) (bin j) (price two) L k) 0
  rw [hrange]
  set kMax : ℕ := if L < 0 then 0 else min 2048 ((⌊(2048 : ℚ) * L⌋).toNat + 1)
  have hkMax_le : kMax ≤ 2048 := by
    dsimp [kMax]; split_ifs <;> omega
  have hcut : ∀ m : ℕ, m < kMax ↔ m < 2048 ∧ angleEdge m ≤ L := by
    intro m
    dsimp [kMax]
    by_cases hL : L < 0
    · simp only [hL, ↓reduceIte, Nat.not_lt_zero, false_iff, not_and]
      intro _; unfold angleEdge; linarith [show (0 : ℚ) ≤ (m : ℚ) / 2048 by positivity]
    · simp only [hL, ↓reduceIte, lt_min_iff]
      push Not at hL
      have hfl_nn : 0 ≤ ⌊(2048 : ℚ) * L⌋ := Int.floor_nonneg.mpr (by linarith)
      have hto : ((⌊(2048 : ℚ) * L⌋.toNat : ℤ)) = ⌊(2048 : ℚ) * L⌋ := Int.toNat_of_nonneg hfl_nn
      constructor
      · rintro ⟨hm2, hm1⟩
        refine ⟨hm2, ?_⟩
        unfold angleEdge
        rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2048)]
        have hmz : (m : ℤ) ≤ ⌊(2048 : ℚ) * L⌋ := by
          rw [← hto]; exact_mod_cast (Nat.lt_succ_iff.mp hm1)
        calc
          (m : ℚ) ≤ (⌊(2048 : ℚ) * L⌋ : ℚ) := by exact_mod_cast hmz
          _ ≤ 2048 * L := Int.floor_le _
          _ = L * 2048 := by ring
      · rintro ⟨hm2, hle⟩
        refine ⟨hm2, ?_⟩
        unfold angleEdge at hle
        rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2048)] at hle
        have hmz : (m : ℤ) ≤ ⌊(2048 : ℚ) * L⌋ := Int.le_floor.mpr (by push_cast; linarith)
        rw [← hto] at hmz
        have hmn : m ≤ ⌊(2048 : ℚ) * L⌋.toNat := by exact_mod_cast hmz
        omega
  have htail : (List.range 2048).foldl (fun z m => min z (g m)) 0 =
      (List.range kMax).foldl (fun z m => min z (g m)) 0 := by
    have hsplit : List.range 2048 = List.range kMax ++ (List.range (2048 - kMax)).map (kMax + ·) := by
      have h1 := List.range_add (n := kMax) (m := 2048 - kMax)
      rwa [Nat.add_sub_cancel' hkMax_le] at h1
    rw [hsplit, List.foldl_append]
    set z0 := (List.range kMax).foldl (fun z m => min z (g m)) 0
    have hz0 : z0 ≤ 0 := foldl_min_le_init g (List.range kMax) 0
    have hzero : ∀ l : List ℕ, (∀ m ∈ l, kMax ≤ m) → ∀ z ≤ 0,
        l.foldl (fun acc m => min acc (g m)) z = z := by
      intro l hl z hz
      induction l generalizing z with
      | nil => rfl
      | cons a t iht =>
        have ha : kMax ≤ a := hl a List.mem_cons_self
        have hga : g a = 0 := by
          dsimp [g]
          split_ifs with ha2
          · unfold byPhase
            have hnot : ¬(angleEdge a ≤ L) := fun h => (not_lt.mpr ha) ((hcut a).mpr ⟨ha2, h⟩)
            simp [hnot]
          · rfl
        simp only [List.foldl_cons, hga, min_eq_left hz]
        exact iht (fun m hm => hl m (List.mem_cons_of_mem _ hm)) z hz
    exact hzero _ (fun m hm => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm; omega) z0 hz0
  rw [htail]
  unfold weightFromLimit
  change (if kMax = 0 then 0 else _) = _
  by_cases hk0 : kMax = 0
  · simp [hk0]
  · simp only [hk0, ↓reduceIte]
    have ha0 : 0 ≤ (bin i).lo := by rw [bin, edge_eq_radNum]; have := radNum_pos i.val; positivity
    have hb0 : 0 ≤ (bin j).lo := by rw [bin, edge_eq_radNum]; have := radNum_pos j.val; positivity
    set pNum : ℤ := if two then 631 else 516
    have hp_eq : price two = (pNum : ℚ) / 50 := by cases two <;> norm_num [price, pNum]
    have hsafe_iff : (bin i).lo * (bin j).lo / 2 ≤ price two ↔
        radNum i.val * radNum j.val * 25 ≤ pNum * (radDen : ℤ) * (radDen : ℤ) := by
      simp only [bin, edge_eq_radNum, hp_eq]
      have hR : (0 : ℚ) < (radDen : ℚ) := by norm_num [radDen]
      have hQ : ((radNum i.val : ℚ) / radDen) * ((radNum j.val : ℚ) / radDen) / 2 ≤ (pNum : ℚ) / 50 ↔
          (radNum i.val : ℚ) * (radNum j.val : ℚ) * 25 ≤ (pNum : ℚ) * (radDen : ℚ) * (radDen : ℚ) := by
        rw [show ((radNum i.val : ℚ) / radDen) * ((radNum j.val : ℚ) / radDen) / 2 =
            ((radNum i.val : ℚ) * (radNum j.val : ℚ)) / (2 * (radDen : ℚ) * (radDen : ℚ)) by ring]
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 50)]
        constructor <;> intro h <;> linarith
      rw [hQ]
      exact_mod_cast Iff.rfl
    by_cases hs : radNum i.val * radNum j.val * 25 ≤ pNum * (radDen : ℤ) * (radDen : ℤ)
    · simp only [hs, ↓reduceIte]
      have hloop := weightLoop_eq two i j kMax hkMax_le 0
      simp only [zero_mul, zero_add] at hloop
      rw [hloop]
      have heq_fold : ∀ (l : List ℕ), (∀ m ∈ l, m < kMax) → ∀ z : ℤ,
          l.foldl (fun acc m => min acc (if hm : m < 2048 then intLower (net (bin i) (bin j) (price two) (band ⟨m, hm⟩)) else 0)) z =
          l.foldl (fun acc m => min acc (g m)) z := by
        intro l hl z
        induction l generalizing z with
        | nil => rfl
        | cons a t iht =>
          have ha_k : a < kMax := hl a List.mem_cons_self
          have ⟨ha2, haL⟩ := (hcut a).mp ha_k
          have hga : g a = intLower (net (bin i) (bin j) (price two) (band ⟨a, ha2⟩)) := by
            dsimp [g]
            simp only [ha2, ↓reduceDIte, byPhase, haL, ↓reduceIte, chargeBin]
            have hvl : (band ⟨a, ha2⟩).l ≤ L := haL
            have hsf : safe (bin i) (bin j) (price two) (band ⟨a, ha2⟩) :=
              ⟨ha0, hb0, hsafe_iff.mpr hs, squareOK_always _, squareOK_always _⟩
            simp [hvl, hsf]
          simp only [List.foldl_cons, ha2, ↓reduceDIte, hga]
          exact iht (fun m hm => hl m (List.mem_cons_of_mem _ hm)) _
      exact heq_fold (List.range kMax) (fun m hm => List.mem_range.mp hm) 0
    · simp only [hs, ↓reduceIte]
      have hns : ¬((bin i).lo * (bin j).lo / 2 ≤ price two) := mt hsafe_iff.mp hs
      have hconst : ∀ m < kMax, g m = defaultFee := by
        intro m hm
        have ⟨hm2, hmL⟩ := (hcut m).mp hm
        dsimp [g]
        simp only [hm2, ↓reduceDIte, byPhase, hmL, ↓reduceIte, chargeBin]
        have hvl : (band ⟨m, hm2⟩).l ≤ L := hmL
        have hnsf : ¬safe (bin i) (bin j) (price two) (band ⟨m, hm2⟩) := fun h => hns h.2.2.1
        simp [hvl, hnsf]
      have hfold_const : ∀ (n : ℕ), 0 < n → n ≤ kMax →
          (List.range n).foldl (fun acc m => min acc (g m)) 0 = defaultFee := by
        intro n hn hnk
        induction n with
        | zero => omega
        | succ m ihm =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hconst m (by omega)]
          cases m with
          | zero => simp [defaultFee, den]
          | succ m' =>
            rw [ihm (by omega) (by omega), min_self]
      exact (hfold_const kMax (Nat.pos_of_ne_zero hk0) le_rfl).symm

@[no_expose] def weightUsingFast (src : PhaseBin → Band) (two jump : Bool) (i j : Radial) : ℤ :=
  let A := bin i; let B := bin j
  if threshold jump A B then
    let L := limit jump A B
    let p := price two
    (List.finRange 2048).foldl (fun z k => min z (byPhase src A B p L k)) 0
  else defaultFee

@[csimp] theorem weightUsing_eq_fast : @weightUsing = @weightUsingFast := by
  funext src two jump i j
  rfl

private theorem minimum {α : Type*} (g : α→ℤ) (z : ℤ) (l : List α) :
    l.foldl (fun h k => min h (g k)) z≤z ∧ ∀ j∈l,l.foldl (fun h k => min h (g k)) z≤g j := by
  induction l generalizing z with
  | nil => simp
  | cons x l ih =>
    have tail := ih (min z (g x))
    refine ⟨tail.1.trans (min_le_left _ _),?_⟩
    rintro j hj;rcases List.mem_cons.mp hj with rfl|h;exact tail.1.trans (min_le_right _ _);exact tail.2 j h

noncomputable section
private theorem lower (q : ℚ) : (trunc (intLower q):ℝ)≤(q:ℝ) := by
  have h : trunc (intLower q)≤q := by unfold trunc intLower;apply (div_le_iff₀ (by norm_num [den])).mpr;simpa only [mul_comm] using Int.floor_le ((den:ℚ)*q)
  exact_mod_cast h
private theorem mono {a b : ℤ} (h : a≤b) : (trunc a:ℝ)≤(trunc b:ℝ) := by
  unfold trunc;push_cast;exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [den])

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {hb : (positiveOwners d).card=17}

theorem weight_paid (E : B17.K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (two : Bool) (i : Slot) (live : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb))
    (a b : Radial) (v : PhaseBin) (left : Contains (bin a) (length (scaled d (ownerAt D hb i))))
    (right : Contains (bin b) (length (scaled d (ownerAt D hb (B17.K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))))
    (phase : ((band v).l:ℝ)≤B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i ∧ B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i≤((band v).h:ℝ)) :
    let dest:=B17.K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
    let A:=scaled d (ownerAt D hb i);let B:=scaled d (ownerAt D hb dest)
    (price two:ℝ)*B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i+(trunc (weight two (decide (i∈origins D hb)) a b):ℝ)≤
      cross A B/2-(B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (B17.K11.Classification.SeventeenEleven.Ear.Many.face E i) := by
  let jump:=decide (i∈origins D hb);let dest:=B17.K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
  let A:=scaled d (ownerAt D hb i);let B:=scaled d (ownerAt D hb dest)
  let g:=B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i
  obtain ⟨pos,pi,ang,lo,hi,data,cost,ordinary⟩:=original E M coarse cap T i live
  have weak : (price two:ℝ)*g+(trunc defaultFee:ℝ)≤cross A B/2-(B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (B17.K11.Classification.SeventeenEleven.Ear.Many.face E i) := by
    have cross:=Geometry.Basic.SignedAngle.cross_value A B;rw [ang] at cross
    have cross0:=mul_nonneg (mul_nonneg (length_nonneg A) (length_nonneg B)) (Real.sin_nonneg_of_nonneg_of_le_pi pos pi)
    have roof:=(cap_three lo hi).trans (show 3*Real.sqrt 3/4≤2 by nlinarith only [Real.sq_sqrt (by norm_num:0≤(3:ℝ)),Real.sqrt_nonneg 3])
    have top : g≤4 := pi.trans Real.pi_lt_four.le
    cases two <;> norm_num [price,trunc,defaultFee,den] <;> linarith only [top,cost,roof,cross0,cross]
  change (price two:ℝ)*g+(trunc (weight two jump a b):ℝ)≤_
  by_cases test : threshold jump (bin a) (bin b)=true
  · have window:=limit_sound test left right pos pi data hi (fun no => ordinary (by simpa [jump] using no))
    have considered : (band v).l≤limit jump (bin a) (bin b) := by exact_mod_cast phase.1.trans window
    have minimumAt : weight two jump a b≤chargeBin (bin a) (bin b) (price two) (limit jump (bin a) (bin b)) (band v) := by
      have possible : angleEdge v.val≤limit jump (bin a) (bin b) := considered
      simpa only [weight,weightUsing,test,ite_true,byPhase,ite_eq_left possible] using (minimum
        (byPhase band (bin a) (bin b) (price two) (limit jump (bin a) (bin b))) 0 (List.finRange 2048)).2 v (List.mem_finRange v)
    by_cases safe : SharedSide.safe (bin a) (bin b) (price two) (band v)
    · rw [chargeBin,ite_eq_left considered,ite_eq_left safe] at minimumAt
      have selected:=charge E M coarse cap T i live (band v) (band_valid v) safe left right phase
      linarith only [selected,(mono minimumAt).trans (lower _)]
    · rw [chargeBin,ite_eq_left considered,ite_eq_right safe] at minimumAt
      linarith only [weak,mono minimumAt]
  · simpa only [weight,weightUsing,ite_eq_right test] using weak

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
