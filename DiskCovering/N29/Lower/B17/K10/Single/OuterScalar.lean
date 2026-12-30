module

public import DiskCovering.N29.Lower.B17.K10.Twin.Budget
public import DiskCovering.N29.Lower.B17.K10.Twin.BudgetCache
public import DiskCovering.N29.Lower.NativeKernel
public import DiskCovering.N29.Lower.Classification.NativeBridge
public import DiskCovering.N29.Lower.Classification.NativeTrigBridge
meta import DiskCovering.N29.Lower.B17.K10.Twin.Budget
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.Classification.NativeTrigBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Exact.Interval
open scoped Classical

def sharp : ℚ:=46611/20000
def cost : ℚ:=price false

set_option maxRecDepth 40000 in
theorem ordinary : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.chords cost sharp false ⟨0,1⟩ 17=true := by native_decide

abbrev Fine := Fin 512
abbrev Part := Fin 4
def rimEdge (i : Nat) := ownerRange.lo+(ownerRange.hi-ownerRange.lo)*(i:ℚ)^2/512^2
def rimCell (i : Fine) : Bounds := ⟨rimEdge i.val,rimEdge (i.val+1)⟩
def parent (i : Fine) : Radial:=⟨i.val/4,by have hi:=i.isLt;omega⟩
def child (i : Radial) (j : Part) : Fine:=⟨4*i.val+j.val,by have l:=i.isLt;have r:=j.isLt;omega⟩
def frac (i : Fine) : Part:=⟨i.val%4,Nat.mod_lt _ (by decide)⟩
theorem address : ∀ i : Fine, child (parent i) (frac i)=i := by
  intro i
  apply Fin.ext
  change 4*(i.val/4)+i.val%4=i.val
  omega

theorem cutGood : ∀ i : Fine,DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.good false (rimCell i)=true ∧ 0<(rimCell i).lo := by native_decide

abbrev Triple := ℚ×ℚ×ℚ
def tick (i : Nat) : ℚ:=(i:ℚ)/8192
def exactPoint (k : Nat) : Triple :=
  let t:=tick k
  (floorRat (Exact.Interval.RationalTrig.sinRadianBounds t).1,upperRat (Exact.Interval.RationalTrig.cosRadianBounds t).2,
    floorRat (Exact.Interval.RationalTrig.cosRadianBounds t).1)
@[noinline] def points : Vector Triple 8193 := Vector.ofFn (fun i=>exactPoint i.val)
def lookup (k : Nat) := points.get ⟨k%8193,Nat.mod_lt _ (by decide)⟩
def part (l h : Nat) : Band:=⟨tick l,tick h,(lookup h).1,(lookup l).2.1,(lookup h).2.2⟩

attribute [local irreducible] points in
set_option maxRecDepth 30000 in
theorem validPart {l h : Nat} (lh : l≤h) (hi : h≤8192) : valid (part l h)=true := by
  have get {k : Nat} (lim : k≤8192) : lookup k=exactPoint k := by
    simp only [lookup,points,Exact.Certificate.FiniteTable.vector_get_ofFn,Nat.mod_eq_of_lt (by omega : k<8193)]
  unfold valid
  apply decide_eq_true
  change 0≤tick l ∧ tick l≤tick h ∧ tick h≤1 ∧
    (lookup h).1≤(Exact.Interval.RationalTrig.sinRadianBounds (tick h)).1 ∧
    (Exact.Interval.RationalTrig.cosRadianBounds (tick l)).2≤(lookup l).2.1 ∧
    (lookup h).2.2≤(Exact.Interval.RationalTrig.cosRadianBounds (tick h)).1
  rw [get hi,get (lh.trans hi)]
  refine ⟨by unfold tick;positivity,by unfold tick;exact div_le_div_of_nonneg_right (by exact_mod_cast lh) (by norm_num),
    by unfold tick;apply (div_le_iff₀ (by norm_num)).mpr;simpa using (show (h:ℚ)≤8192 by exact_mod_cast hi),
    (rounded _).1,(rounded _).2,(rounded _).1⟩

def leaf (jump : Bool) (a b : Fine) (need : ℤ) (l h : Nat) : Prop :=
  (jump=false ∧ DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a)+DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b)<tick l) ∨
    4<(zz (rimCell a) (rimCell b) (part l h)).lo ∨
    (safe (rimCell a) (rimCell b) cost (part l h) ∧ trunc need≤net (rimCell a) (rimCell b) cost (part l h))
instance (j a b w l h) : Decidable (leaf j a b w l h) := by unfold leaf;infer_instance

def ranges (j : Bool) (a b : Fine) (w : ℤ) (l h : Nat) : Nat→Bool
  | 0=>decide (leaf j a b w l h)
  | k+1=>decide (leaf j a b w l h) || (ranges j a b w l ((l+h)/2) k && ranges j a b w ((l+h)/2) h k)

section NativeRanges
open Lower.NativeKernel Lower.Classification.NativeBridge Lower.Classification.NativeTrigBridge
attribute [local irreducible] points

@[noinline] private def rimCellQVec : Array Lower.NativeKernel.Bounds :=
  Array.ofFn fun a : Fine => ofBounds (rimCell a)
@[noinline] private def rimAngleQVec : Array Q :=
  Array.ofFn fun a : Fine => ofRat (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a))
@[noinline] private def tickQVec : Array Q :=
  Array.ofFn fun i : Fin 8193 => ofRat (tick i.val)
@[noinline] private def pointsQVec : Array (Q × Q × Q) :=
  Array.ofFn fun i : Fin 8193 =>
    let p := lookup i.val
    (ofRat p.1, ofRat p.2.1, ofRat p.2.2)
@[noinline] private def costQ : Q := ofRat cost

private theorem valid_mulBoundsRaw {a b : Lower.NativeKernel.Bounds} (ha : ValidB a) (hb : ValidB b) :
    ValidB (OuterGate.mulBoundsRaw a b) ∧
    toBounds (OuterGate.mulBoundsRaw a b) = mulBounds (toBounds a) (toBounds b) := by
  have h1 := mulRaw_den_pos ha.1 hb.1
  have h2 := mulRaw_den_pos ha.1 hb.2
  have h3 := mulRaw_den_pos ha.2 hb.1
  have h4 := mulRaw_den_pos ha.2 hb.2
  refine ⟨⟨min_den_pos (min_den_pos h1 h2) (min_den_pos h3 h4),
    max_den_pos (max_den_pos h1 h2) (max_den_pos h3 h4)⟩, ?_⟩
  unfold OuterGate.mulBoundsRaw toBounds mulBounds
  congr 1
  · rw [toRat_min (min_den_pos h1 h2) (min_den_pos h3 h4), toRat_min h1 h2, toRat_min h3 h4,
        toRat_mulRaw ha.1 hb.1, toRat_mulRaw ha.1 hb.2, toRat_mulRaw ha.2 hb.1, toRat_mulRaw ha.2 hb.2]
  · rw [toRat_max (max_den_pos h1 h2) (max_den_pos h3 h4), toRat_max h1 h2, toRat_max h3 h4,
        toRat_mulRaw ha.1 hb.1, toRat_mulRaw ha.1 hb.2, toRat_mulRaw ha.2 hb.1, toRat_mulRaw ha.2 hb.2]

private theorem valid_addBoundsRaw {a b : Lower.NativeKernel.Bounds} (ha : ValidB a) (hb : ValidB b) :
    ValidB (OuterGate.addBoundsRaw a b) ∧
    toBounds (OuterGate.addBoundsRaw a b) = addBounds (toBounds a) (toBounds b) := by
  refine ⟨⟨addRaw_den_pos ha.1 hb.1, addRaw_den_pos ha.2 hb.2⟩, ?_⟩
  unfold OuterGate.addBoundsRaw toBounds addBounds
  rw [toRat_addRaw ha.1 hb.1, toRat_addRaw ha.2 hb.2]

private theorem valid_peakQ {I : Lower.NativeKernel.Bounds} (hI : ValidB I) :
    0 < (OuterGate.peakQ I).den ∧ toRat (OuterGate.peakQ I) = peak (toBounds I) := by
  unfold OuterGate.peakQ peak toBounds
  have h0d : 0 < Q.zero.den := by decide
  have h3d : 0 < (⟨3, 1⟩ : Q).den := by decide
  have h4d : 0 < (⟨4, 1⟩ : Q).den := by decide
  have h3r : toRat ⟨3, 1⟩ = 3 := by norm_num [toRat]
  have h4r : toRat ⟨4, 1⟩ = 4 := by norm_num [toRat]
  by_cases h1 : toRat I.hi ≤ 3
  · have h1q : Q.le I.hi ⟨3, 1⟩ = true := (q_le_iff hI.2 h3d).mpr (by simpa [h3r] using h1)
    simp only [h1q, ↓reduceIte, h1]
    exact ⟨max_den_pos h0d hI.2, by rw [toRat_max h0d hI.2, toRat_zero]⟩
  · have h1q : Q.le I.hi ⟨3, 1⟩ = false := Bool.eq_false_iff.mpr (fun ht => h1 (by simpa [h3r] using (q_le_iff hI.2 h3d).mp ht))
    simp only [h1q, Bool.false_eq_true, ↓reduceIte, h1]
    by_cases h2 : 3 ≤ toRat I.lo
    · have h2q : Q.le ⟨3, 1⟩ I.lo = true := (q_le_iff h3d hI.1).mpr (by simpa [h3r] using h2)
      simp only [h2q, ↓reduceIte, h2]
      exact ⟨min_den_pos h4d hI.1, by rw [toRat_min h4d hI.1, h4r]⟩
    · have h2q : Q.le ⟨3, 1⟩ I.lo = false := Bool.eq_false_iff.mpr (fun ht => h2 (by simpa [h3r] using (q_le_iff h3d hI.1).mp ht))
      simp only [h2q, Bool.false_eq_true, ↓reduceIte, h2]
      exact ⟨h3d, h3r⟩

private theorem valid_upperRootQ {q : Q} (hq : 0 < q.den) :
    0 < (OuterGate.upperRootQ q).den ∧ toRat (OuterGate.upperRootQ q) = upperRoot (toRat q) := by
  have hir : 0 < Interval.invRootScale.den := by decide
  refine ⟨add_den_pos _ _, ?_⟩
  unfold OuterGate.upperRootQ upperRoot
  rw [toRat_add (lowerRoot_den_pos q) hir, toRat_lowerRoot hq]
  norm_num [toRat, Interval.invRootScale, DiskCovering.N29.Lower.Classification.TenInnerRadial.rootScale]

private theorem tickQVec_getD (k : Nat) (hk : k ≤ 8192) :
    tickQVec.getD k Q.zero = ofRat (tick k) := by
  simp only [tickQVec, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, show k < 8193 by omega, ↓reduceDIte, Option.getD_some]

private theorem pointsQVec_getD (k : Nat) (hk : k ≤ 8192) :
    pointsQVec.getD k (Q.zero, Q.zero, Q.zero) =
      (ofRat (lookup k).1, ofRat (lookup k).2.1, ofRat (lookup k).2.2) := by
  simp only [pointsQVec, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, show k < 8193 by omega, ↓reduceDIte, Option.getD_some]

set_option maxRecDepth 4000 in
private theorem leafQ_eq (j : Bool) (a b : Fine) (w : ℤ) (l h : Nat)
    (hl : l ≤ 8192) (hh : h ≤ 8192)
    (abDiff ab2 : Lower.NativeKernel.Bounds) (abHalf angSum : Q)
    (habDiffV : ValidB abDiff)
    (habDiffB : toBounds abDiff = mulBounds (gap (rimCell a) (rimCell b)) (gap (rimCell a) (rimCell b)))
    (hab2V : ValidB ab2)
    (hab2B : toBounds ab2 = scaleBounds (mulBounds (rimCell a) (rimCell b)) 2)
    (hHalfD : 0 < abHalf.den) (hHalfR : toRat abHalf = (rimCell a).lo * (rimCell b).lo / 2)
    (hAngD : 0 < angSum.den)
    (hAngR : toRat angSum = DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a) +
      DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b)) :
    let baseSafe := decide (0 ≤ (rimCell a).lo ∧ 0 ≤ (rimCell b).lo ∧ (rimCell a).lo * (rimCell b).lo / 2 ≤ cost)
    OuterGate.leafQ costQ tickQVec pointsQVec j abDiff ab2 abHalf baseSafe angSum (ofRat (trunc w)) l h =
      decide (leaf j a b w l h) := by
  dsimp only
  have h1d : 0 < Q.one.den := by decide
  have h0d : 0 < Q.zero.den := by decide
  have h4d : 0 < (⟨4, 1⟩ : Q).den := by decide
  have h4r : toRat ⟨4, 1⟩ = 4 := by norm_num [toRat]
  have hcostd : 0 < costQ.den := ofRat_den_pos cost
  have hcostr : toRat costQ = cost := toRat_ofRat cost
  unfold OuterGate.leafQ
  rw [tickQVec_getD l hl, tickQVec_getD h hh, pointsQVec_getD l hl, pointsQVec_getD h hh]
  dsimp only
  have hcond1 : ((!j && Q.lt angSum (ofRat (tick l))) = true) ↔
      (j = false ∧ DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a) +
        DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b) < tick l) := by
    rw [Bool.and_eq_true, q_lt_iff hAngD (ofRat_den_pos _), hAngR, toRat_ofRat]
    cases j <;> simp
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold leaf
  by_cases hc1 : (!j && Q.lt angSum (ofRat (tick l))) = true
  · rw [ite_eq_left hc1]
    exact ⟨fun _ => Or.inl (hcond1.mp hc1), fun _ => rfl⟩
  · rw [ite_eq_right hc1]
    have hnot1 : ¬(j = false ∧ DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a) +
      DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b) < tick l) :=
      fun h => hc1 (hcond1.mpr h)
    have hcosV : ValidB ⟨Q.subRaw Q.one (ofRat (lookup l).2.1), Q.subRaw Q.one (ofRat (lookup h).2.2)⟩ :=
      ⟨subRaw_den_pos h1d (ofRat_den_pos (lookup l).2.1), subRaw_den_pos h1d (ofRat_den_pos (lookup h).2.2)⟩
    have hcosB : toBounds ⟨Q.subRaw Q.one (ofRat (lookup l).2.1), Q.subRaw Q.one (ofRat (lookup h).2.2)⟩ =
        ⟨1 - (lookup l).2.1, 1 - (lookup h).2.2⟩ := by
      unfold toBounds
      rw [toRat_subRaw h1d (ofRat_den_pos _), toRat_subRaw h1d (ofRat_den_pos _), toRat_one, toRat_ofRat, toRat_ofRat]
    obtain ⟨hmV, hmB⟩ := valid_mulBoundsRaw hab2V hcosV
    obtain ⟨hzV, hzB⟩ := valid_addBoundsRaw habDiffV hmV
    have hzEq : toBounds (OuterGate.addBoundsRaw abDiff
        (OuterGate.mulBoundsRaw ab2
          ⟨Q.subRaw Q.one (ofRat (lookup l).2.1), Q.subRaw Q.one (ofRat (lookup h).2.2)⟩)) =
        zz (rimCell a) (rimCell b) (part l h) := by
      rw [hzB, hmB, habDiffB, hab2B, hcosB]; unfold zz part; rfl
    set zQ := OuterGate.addBoundsRaw abDiff
        (OuterGate.mulBoundsRaw ab2
          ⟨Q.subRaw Q.one (ofRat (lookup l).2.1), Q.subRaw Q.one (ofRat (lookup h).2.2)⟩)
    have hzLo : toRat zQ.lo = (zz (rimCell a) (rimCell b) (part l h)).lo := congrArg Exact.Interval.Bounds.lo hzEq
    by_cases hc2 : Q.lt ⟨4, 1⟩ zQ.lo = true
    · rw [ite_eq_left hc2]
      have h4lt : 4 < (zz (rimCell a) (rimCell b) (part l h)).lo := by
        simpa [h4r, hzLo] using (q_lt_iff h4d hzV.1).mp hc2
      exact ⟨fun _ => Or.inr (Or.inl h4lt), fun _ => rfl⟩
    · rw [ite_eq_right hc2]
      have hnot2 : ¬(4 < (zz (rimCell a) (rimCell b) (part l h)).lo) := fun h =>
        hc2 ((q_lt_iff h4d hzV.1).mpr (by simpa [h4r, hzLo] using h))
      simp only [hnot1, hnot2, false_or]
      set baseSafe := decide (0 ≤ (rimCell a).lo ∧ 0 ≤ (rimCell b).lo ∧ (rimCell a).lo * (rimCell b).lo / 2 ≤ cost)
      by_cases hbs : (!baseSafe) = true
      · rw [ite_eq_left hbs]
        have hbn : ¬(0 ≤ (rimCell a).lo ∧ 0 ≤ (rimCell b).lo ∧ (rimCell a).lo * (rimCell b).lo / 2 ≤ cost) := by
          intro h; have : baseSafe = true := decide_eq_true h; simp [this] at hbs
        exact ⟨fun hf => Bool.false_ne_true hf |>.elim, fun ⟨hs, _⟩ => (hbn ⟨hs.1, hs.2.1, hs.2.2.1⟩).elim⟩
      · rw [ite_eq_right hbs]
        have hbsT : 0 ≤ (rimCell a).lo ∧ 0 ≤ (rimCell b).lo ∧ (rimCell a).lo * (rimCell b).lo / 2 ≤ cost := by
          have : baseSafe = true := by revert hbs; cases baseSafe <;> decide
          exact of_decide_eq_true this
        obtain ⟨hpkD, hpkR⟩ := valid_peakQ hzV
        rw [hzEq] at hpkR
        set pk := OuterGate.peakQ zQ
        obtain ⟨hu1D, hu1R⟩ := valid_upperRootQ hpkD
        rw [hpkR] at hu1R
        set u1 := OuterGate.upperRootQ pk
        have hsq1 : (Q.le Q.zero u1 && Q.le pk (Q.sqRaw u1)) = true ↔
            squareOK (peak (zz (rimCell a) (rimCell b) (part l h))) := by
          rw [Bool.and_eq_true, q_le_iff h0d hu1D, q_le_iff hpkD (sqRaw_den_pos hu1D),
              toRat_zero, toRat_sqRaw hu1D, hu1R, hpkR]
          unfold squareOK; rfl
        by_cases hc3 : (!(Q.le Q.zero u1 && Q.le pk (Q.sqRaw u1))) = true
        · rw [ite_eq_left hc3]
          have hn3 : ¬squareOK (peak (zz (rimCell a) (rimCell b) (part l h))) := by
            intro h; have : (Q.le Q.zero u1 && Q.le pk (Q.sqRaw u1)) = true := hsq1.mpr h; simp [this] at hc3
          exact ⟨fun hf => Bool.false_ne_true hf |>.elim, fun ⟨hs, _⟩ => (hn3 hs.2.2.2.1).elim⟩
        · rw [ite_eq_right hc3]
          have h3T : squareOK (peak (zz (rimCell a) (rimCell b) (part l h))) :=
            hsq1.mp (by revert hc3; cases (Q.le Q.zero u1 && Q.le pk (Q.sqRaw u1)) <;> decide)
          have hq2D : 0 < (Q.subRaw (Q.mulRaw ⟨4, 1⟩ pk) (Q.sqRaw pk)).den :=
            subRaw_den_pos (mulRaw_den_pos h4d hpkD) (sqRaw_den_pos hpkD)
          have hq2R : toRat (Q.subRaw (Q.mulRaw ⟨4, 1⟩ pk) (Q.sqRaw pk)) =
              4 * peak (zz (rimCell a) (rimCell b) (part l h)) - (peak (zz (rimCell a) (rimCell b) (part l h))) ^ 2 := by
            rw [toRat_subRaw (mulRaw_den_pos h4d hpkD) (sqRaw_den_pos hpkD),
                toRat_mulRaw h4d hpkD, toRat_sqRaw hpkD, h4r, hpkR]
          set q2 := Q.subRaw (Q.mulRaw ⟨4, 1⟩ pk) (Q.sqRaw pk)
          obtain ⟨hu2D, hu2R⟩ := valid_upperRootQ hq2D
          rw [hq2R] at hu2R
          set u2 := OuterGate.upperRootQ q2
          have hsq2 : (Q.le Q.zero u2 && Q.le q2 (Q.sqRaw u2)) = true ↔
              squareOK (4 * peak (zz (rimCell a) (rimCell b) (part l h)) - (peak (zz (rimCell a) (rimCell b) (part l h))) ^ 2) := by
            rw [Bool.and_eq_true, q_le_iff h0d hu2D, q_le_iff hq2D (sqRaw_den_pos hu2D),
                toRat_zero, toRat_sqRaw hu2D, hu2R, hq2R]
            unfold squareOK; rfl
          by_cases hc4 : (!(Q.le Q.zero u2 && Q.le q2 (Q.sqRaw u2))) = true
          · rw [ite_eq_left hc4]
            have hn4 : ¬squareOK (4 * peak (zz (rimCell a) (rimCell b) (part l h)) - (peak (zz (rimCell a) (rimCell b) (part l h))) ^ 2) := by
              intro h; have : (Q.le Q.zero u2 && Q.le q2 (Q.sqRaw u2)) = true := hsq2.mpr h; simp [this] at hc4
            exact ⟨fun hf => Bool.false_ne_true hf |>.elim, fun ⟨hs, _⟩ => (hn4 hs.2.2.2.2).elim⟩
          · rw [ite_eq_right hc4]
            have h4T : squareOK (4 * peak (zz (rimCell a) (rimCell b) (part l h)) - (peak (zz (rimCell a) (rimCell b) (part l h))) ^ 2) :=
              hsq2.mp (by revert hc4; cases (Q.le Q.zero u2 && Q.le q2 (Q.sqRaw u2)) <;> decide)
            have hsafeT : safe (rimCell a) (rimCell b) cost (part l h) := ⟨hbsT.1, hbsT.2.1, hbsT.2.2, h3T, h4T⟩
            have hroofD : 0 < (Q.addRaw (Q.half u1) (Q.div4Raw u2)).den :=
              addRaw_den_pos (half_den_pos hu1D) (div4Raw_den_pos hu2D)
            have hroofR : toRat (Q.addRaw (Q.half u1) (Q.div4Raw u2)) =
                roof (peak (zz (rimCell a) (rimCell b) (part l h))) := by
              rw [toRat_addRaw (half_den_pos hu1D) (div4Raw_den_pos hu2D),
                  toRat_half hu1D, toRat_div4Raw hu2D, hu1R, hu2R]
              unfold roof; rfl
            have hnetD : 0 < (Q.subRaw (Q.subRaw (Q.mulRaw abHalf (ofRat (lookup h).1))
                (Q.mulRaw costQ (ofRat (tick h)))) (Q.addRaw (Q.half u1) (Q.div4Raw u2))).den :=
              subRaw_den_pos (subRaw_den_pos (mulRaw_den_pos hHalfD (ofRat_den_pos _))
                (mulRaw_den_pos hcostd (ofRat_den_pos _))) hroofD
            have hnetR : toRat (Q.subRaw (Q.subRaw (Q.mulRaw abHalf (ofRat (lookup h).1))
                (Q.mulRaw costQ (ofRat (tick h)))) (Q.addRaw (Q.half u1) (Q.div4Raw u2))) =
                net (rimCell a) (rimCell b) cost (part l h) := by
              rw [toRat_subRaw (subRaw_den_pos (mulRaw_den_pos hHalfD (ofRat_den_pos _))
                    (mulRaw_den_pos hcostd (ofRat_den_pos _))) hroofD,
                  toRat_subRaw (mulRaw_den_pos hHalfD (ofRat_den_pos _))
                    (mulRaw_den_pos hcostd (ofRat_den_pos _)),
                  toRat_mulRaw hHalfD (ofRat_den_pos _),
                  toRat_mulRaw hcostd (ofRat_den_pos _),
                  hHalfR, toRat_ofRat, hcostr, toRat_ofRat, hroofR]
              unfold net part; rfl
            rw [q_le_iff (ofRat_den_pos _) hnetD, toRat_ofRat, hnetR]
            exact ⟨fun hle => ⟨hsafeT, hle⟩, fun h => h.2⟩

private theorem rangesAuxQ_eq (j : Bool) (a b : Fine) (w : ℤ) (l h : Nat)
    (hl : l ≤ 8192) (hh : h ≤ 8192) (d : Nat)
    (abDiff ab2 : Lower.NativeKernel.Bounds) (abHalf angSum : Q)
    (habDiffV : ValidB abDiff)
    (habDiffB : toBounds abDiff = mulBounds (gap (rimCell a) (rimCell b)) (gap (rimCell a) (rimCell b)))
    (hab2V : ValidB ab2)
    (hab2B : toBounds ab2 = scaleBounds (mulBounds (rimCell a) (rimCell b)) 2)
    (hHalfD : 0 < abHalf.den) (hHalfR : toRat abHalf = (rimCell a).lo * (rimCell b).lo / 2)
    (hAngD : 0 < angSum.den)
    (hAngR : toRat angSum = DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a) +
      DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b)) :
    let baseSafe := decide (0 ≤ (rimCell a).lo ∧ 0 ≤ (rimCell b).lo ∧ (rimCell a).lo * (rimCell b).lo / 2 ≤ cost)
    OuterGate.rangesAuxQ costQ tickQVec pointsQVec j abDiff ab2 abHalf baseSafe angSum (ofRat (trunc w)) l h d =
      ranges j a b w l h d := by
  induction d generalizing l h with
  | zero => exact leafQ_eq j a b w l h hl hh abDiff ab2 abHalf angSum habDiffV habDiffB hab2V hab2B hHalfD hHalfR hAngD hAngR
  | succ d ih =>
    dsimp only
    unfold OuterGate.rangesAuxQ ranges
    rw [leafQ_eq j a b w l h hl hh abDiff ab2 abHalf angSum habDiffV habDiffB hab2V hab2B hHalfD hHalfR hAngD hAngR,
        ih l ((l + h) / 2) hl (by omega), ih ((l + h) / 2) h (by omega) hh]

@[no_expose] def rangesFast (j : Bool) (a b : Fine) (w : ℤ) (l h d : Nat) : Bool :=
  if l ≤ 8192 && h ≤ 8192 then
    let ra := rimCellQVec.getD a.val ⟨Q.zero, Q.zero⟩
    let rb := rimCellQVec.getD b.val ⟨Q.zero, Q.zero⟩
    let diff : Lower.NativeKernel.Bounds := ⟨Q.subRaw ra.lo rb.hi, Q.subRaw ra.hi rb.lo⟩
    let abDiff := OuterGate.mulBoundsRaw diff diff
    let ab := OuterGate.mulBoundsRaw ra rb
    let ab2 := OuterGate.mulBoundsRaw ab ⟨⟨2, 1⟩, ⟨2, 1⟩⟩
    let abHalf := Q.half (Q.mulRaw ra.lo rb.lo)
    let baseSafe := Q.le Q.zero ra.lo && Q.le Q.zero rb.lo && Q.le abHalf costQ
    let angSum := Q.addRaw (rimAngleQVec.getD a.val Q.zero) (rimAngleQVec.getD b.val Q.zero)
    OuterGate.rangesAuxQ costQ tickQVec pointsQVec j abDiff ab2 abHalf baseSafe angSum (ofRat (trunc w)) l h d
  else ranges j a b w l h d

@[csimp] theorem ranges_eq_fast : @ranges = @rangesFast := by
  funext j a b w l h d
  unfold rangesFast
  by_cases hbd : (l ≤ 8192 && h ≤ 8192) = true
  · rw [ite_eq_left hbd]
    obtain ⟨hl, hh⟩ := Bool.and_eq_true_iff.mp hbd
    have hl' : l ≤ 8192 := of_decide_eq_true hl
    have hh' : h ≤ 8192 := of_decide_eq_true hh
    have hra : rimCellQVec.getD a.val ⟨Q.zero, Q.zero⟩ = ofBounds (rimCell a) := by
      simp only [rimCellQVec, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, a.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
    have hrb : rimCellQVec.getD b.val ⟨Q.zero, Q.zero⟩ = ofBounds (rimCell b) := by
      simp only [rimCellQVec, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, b.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
    have hangA : rimAngleQVec.getD a.val Q.zero = ofRat (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a)) := by
      simp only [rimAngleQVec, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, a.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
    have hangB : rimAngleQVec.getD b.val Q.zero = ofRat (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b)) := by
      simp only [rimAngleQVec, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, b.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
    dsimp only
    rw [hra, hrb, hangA, hangB]
    have hva := ofBounds_valid (rimCell a)
    have hvb := ofBounds_valid (rimCell b)
    have hdiffV : ValidB ⟨Q.subRaw (ofBounds (rimCell a)).lo (ofBounds (rimCell b)).hi,
        Q.subRaw (ofBounds (rimCell a)).hi (ofBounds (rimCell b)).lo⟩ :=
      ⟨subRaw_den_pos hva.1 hvb.2, subRaw_den_pos hva.2 hvb.1⟩
    have hdiffB : toBounds ⟨Q.subRaw (ofBounds (rimCell a)).lo (ofBounds (rimCell b)).hi,
        Q.subRaw (ofBounds (rimCell a)).hi (ofBounds (rimCell b)).lo⟩ = gap (rimCell a) (rimCell b) := by
      unfold toBounds gap subBounds addBounds negBounds ofBounds
      rw [toRat_subRaw (ofRat_den_pos _) (ofRat_den_pos _), toRat_subRaw (ofRat_den_pos _) (ofRat_den_pos _),
          toRat_ofRat, toRat_ofRat, toRat_ofRat, toRat_ofRat]
      simp [sub_eq_add_neg]
    obtain ⟨habDiffV, habDiffB⟩ := valid_mulBoundsRaw hdiffV hdiffV
    rw [hdiffB] at habDiffB
    obtain ⟨habV, habB⟩ := valid_mulBoundsRaw hva hvb
    rw [toBounds_ofBounds, toBounds_ofBounds] at habB
    have h2d : 0 < (⟨2, 1⟩ : Q).den := by decide
    have h2r : toRat ⟨2, 1⟩ = 2 := by norm_num [toRat]
    obtain ⟨hab2V, hab2B⟩ := valid_mulBoundsRaw habV (show ValidB ⟨⟨2, 1⟩, ⟨2, 1⟩⟩ from ⟨h2d, h2d⟩)
    have hab2B' : toBounds (OuterGate.mulBoundsRaw (OuterGate.mulBoundsRaw (ofBounds (rimCell a)) (ofBounds (rimCell b))) ⟨⟨2, 1⟩, ⟨2, 1⟩⟩) =
        scaleBounds (mulBounds (rimCell a) (rimCell b)) 2 := by
      rw [hab2B, habB]; unfold toBounds scaleBounds pointBounds; rw [h2r]
    have hHalfD := half_den_pos (mulRaw_den_pos hva.1 hvb.1)
    have hHalfR : toRat (Q.half (Q.mulRaw (ofBounds (rimCell a)).lo (ofBounds (rimCell b)).lo)) =
        (rimCell a).lo * (rimCell b).lo / 2 := by
      rw [toRat_half (mulRaw_den_pos hva.1 hvb.1), toRat_mulRaw hva.1 hvb.1]
      simp only [ofBounds, toRat_ofRat]
    have h0d : 0 < Q.zero.den := by decide
    have hbsEq : (Q.le Q.zero (ofBounds (rimCell a)).lo && Q.le Q.zero (ofBounds (rimCell b)).lo &&
        Q.le (Q.half (Q.mulRaw (ofBounds (rimCell a)).lo (ofBounds (rimCell b)).lo)) costQ) =
        decide (0 ≤ (rimCell a).lo ∧ 0 ≤ (rimCell b).lo ∧ (rimCell a).lo * (rimCell b).lo / 2 ≤ cost) := by
      apply Bool.eq_iff_iff.mpr
      have hcostD : 0 < costQ.den := ofRat_den_pos cost
      have hcostR : toRat costQ = cost := toRat_ofRat cost
      rw [Bool.and_eq_true, Bool.and_eq_true, q_le_iff h0d hva.1, q_le_iff h0d hvb.1,
          q_le_iff hHalfD hcostD, toRat_zero, hHalfR, hcostR, decide_eq_true_eq]
      simp only [ofBounds, toRat_ofRat, and_assoc]
    have hAngD := addRaw_den_pos (ofRat_den_pos (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a)))
        (ofRat_den_pos (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b)))
    have hAngR : toRat (Q.addRaw (ofRat (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a)))
        (ofRat (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b)))) =
        DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a) +
        DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b) := by
      rw [toRat_addRaw (ofRat_den_pos _) (ofRat_den_pos _), toRat_ofRat, toRat_ofRat]
    rw [hbsEq]
    exact (rangesAuxQ_eq j a b w l h hl' hh' d _ _ _ _ habDiffV habDiffB hab2V hab2B' hHalfD hHalfR hAngD hAngR).symm
  · rw [ite_eq_right hbd]

end NativeRanges

def priced (j : Bool) (a b : Fine) (w : ℤ) :=
  (!j && decide (trunc w ≤ -sharp)) || ranges j a b w 0 8192 13

noncomputable section

theorem fine_cover {x : ℝ} (hx : Contains ownerRange x) : ∃ i : Fine,Contains (rimCell i) x := by
  by_contra missing
  have start : rimEdge 0=ownerRange.lo := by unfold rimEdge;ring
  have below (k : Nat) : k<512 → (rimEdge (k+1):ℝ)<x := by
    induction k with
    | zero => intro hk;by_contra! above
              apply missing
              refine ⟨0,?_⟩
              change (rimEdge 0:ℝ)≤x ∧ x≤(rimEdge 1:ℝ)
              rw [start]
              exact ⟨hx.1,above⟩
    | succ k ih => intro hk;by_contra! above
                   exact missing ⟨⟨k+1,hk⟩,(ih (by omega)).le,above⟩
  have stop:=below 511 (by decide)
  have eq : rimEdge 512=ownerRange.hi:=by unfold rimEdge;ring
  rw [show 511+1=512 by decide,eq] at stop
  exact (not_lt_of_ge hx.2) stop

theorem enclosed {a b : Bounds} {x y t z : ℝ} {l h : Nat}
    (lx : Contains a x) (ly : Contains b y) (window : (tick l:ℝ)≤t ∧ t≤(tick h:ℝ))
    (lh : l≤h) (hi : h≤8192) (id : z=(x-y)^2+2*x*y*(1-Real.cos t)) :
    Contains (zz a b (part l h)) z := by
  let v:=part l h
  obtain ⟨ll,lv,hh,_,cL,cH⟩:=of_decide_eq_true (validPart lh hi)
  have l0 : (0:ℝ)≤(v.l:ℝ):=by exact_mod_cast ll
  have h1 : (v.h:ℝ)≤1:=by exact_mod_cast hh
  have pi : (v.h:ℝ)≤Real.pi:=by linarith only [h1,Real.pi_gt_three]
  have L:=Exact.Interval.RationalTrig.cosRadian_enclosed v.l (by rw [abs_of_nonneg ll];linarith only [lv,hh])
  have H:=Exact.Interval.RationalTrig.cosRadian_enclosed v.h (by rw [abs_of_nonneg (ll.trans lv)];linarith only [hh])
  have lo:=((show (v.cosH:ℝ)≤((Exact.Interval.RationalTrig.cosRadianBounds v.h).1:ℝ) by exact_mod_cast cH).trans H.1).trans
    (Real.cos_le_cos_of_nonneg_of_le_pi (l0.trans window.1) pi window.2)
  have up:=((Real.cos_le_cos_of_nonneg_of_le_pi l0 (window.2.trans pi) window.1).trans L.2).trans
    (show ((Exact.Interval.RationalTrig.cosRadianBounds v.l).2:ℝ)≤(v.cosL:ℝ) by exact_mod_cast cL)
  have radius : Contains ⟨1-v.cosL,1-v.cosH⟩ (1-Real.cos t) := by constructor <;> push_cast <;> linarith only [lo,up]
  have diff:=subBounds_contains lx ly
  rw [id]
  simpa [zz,gap,v,pow_two,mul_assoc,mul_left_comm,mul_comm] using addBounds_contains (mulBounds_contains diff diff)
    (mulBounds_contains (scaleBounds_contains (mulBounds_contains lx ly) 2) radius)

theorem ranges_sound {a b : Fine} {j : Bool} {w : ℤ} {x y t z : ℝ}
    (lx : Contains (rimCell a) x) (ly : Contains (rimCell b) y)
    (turn : j=false → t≤DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false x+DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.turnLimit false y)
    (id : z=(x-y)^2+2*x*y*(1-Real.cos t)) (low : 0≤z) (high : z≤4)
    {l h : Nat} (lh : l≤h) (hu : h≤8192) (rng : (tick l:ℝ)≤t ∧ t≤(tick h:ℝ))
    (k : Nat) (ok : ranges j a b w l h k=true) :
    (trunc w:ℝ)≤x*y/2*Real.sin t-(cost:ℝ)*t-capacity z := by
  have one {l h : Nat} (lh : l≤h) (hu : h≤8192) (rng : (tick l:ℝ)≤t ∧ t≤(tick h:ℝ))
      (cert : leaf j a b w l h) : (trunc w:ℝ)≤x*y/2*Real.sin t-(cost:ℝ)*t-capacity z := by
    rcases cert with ⟨plain,empty⟩|impossible|⟨safe,bill⟩
    · have angles:=add_le_add (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound (cutGood a).1 (cutGood a).2 lx) (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle_sound (cutGood b).1 (cutGood b).2 ly)
      have bad : ((DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell a):ℝ)+(DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.Price.angle false (rimCell b):ℝ))<(tick l:ℝ) := by exact_mod_cast empty
      exact (not_lt_of_ge ((rng.1.trans (turn plain)).trans angles) bad).elim
    · have bounds:=enclosed lx ly rng lh hu id
      have bad : (4:ℝ)<((zz (rimCell a) (rimCell b) (part l h)).lo:ℝ):=by exact_mod_cast impossible
      exact (not_lt_of_ge (bounds.1.trans high) bad).elim
    · exact (show (trunc w:ℝ)≤(net (rimCell a) (rimCell b) cost (part l h):ℝ) by exact_mod_cast bill).trans
        (net_sound (part l h) (validPart lh hu) safe lx ly rng id low high)
  induction k generalizing l h with
  | zero=>exact one lh hu rng (of_decide_eq_true ok)
  | succ k ih=>
    rcases Bool.or_eq_true_iff.mp ok with done|sub
    · exact one lh hu rng (of_decide_eq_true done)
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp sub
    rcases le_total t (tick ((l+h)/2):ℝ) with lft|rgt
    · exact ih (by omega) (by omega) ⟨rng.1,lft⟩ left
    · exact ih (by omega) hu ⟨rgt,rng.2⟩ right

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
