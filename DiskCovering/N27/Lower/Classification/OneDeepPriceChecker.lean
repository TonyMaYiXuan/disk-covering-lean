module

public import DiskCovering.N27.Lower.Classification.OneDeepStarChecker
public import DiskCovering.N27.Lower.Classification.Bundle07
public import DiskCovering.Exact.Interval.QuadraticCircleCap
public import DiskCovering.N27.Lower.Classification.NativeKernelBridge

@[expose] public section

/-! Pure joint owner/shell price forests and their full-domain semantics.
An accepted leaf retains one owner radius, one shell radius and the same
star-certificate shell interval in all its charges.  The only empty-cell
rule is the true two-rod inequality `ownerRadius ≤ shellRadius + 2`. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepPriceChecker
open DiskCovering.Exact.Interval DiskCovering.Geometry.Circle.HarmonicCapTree DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepMass
open DiskCovering.Geometry.Circle.HarmonicCircleMass

def outerRadius : ℚ := 1 / DiskCovering.N27.Lower.Classification.OneDeepPriceData.upper
def ownerLower : ℚ := outerRadius - 1
def shellLower : ℚ := outerRadius - 3
def ownerBox : Bounds := ⟨ownerLower, outerRadius⟩
def shellBox : Bounds := ⟨shellLower, ownerLower⟩

noncomputable def radialValue (radial : List (ℚ × ℚ)) (t : ℝ) : ℝ :=
  (radial.map (fun p => (p.2 : ℝ) * beta p.1 t)).sum
def radialUpper : List (ℚ × ℚ) → List ℚ → ℚ
  | [], _ => 0
  | _, [] => 0
  | p :: ps, a :: as => p.2 * a + radialUpper ps as
def radialCheck : List (ℚ × ℚ) → Bounds → List ℚ → Bool
  | [], _, [] => true
  | p :: ps, box, a :: as => decide (0 ≤ p.2) &&
      DiskCovering.Exact.Interval.QuadraticCircleCap.check p.1 box a && radialCheck ps box as
  | _, _, _ => false

theorem radial_sound {radial : List (ℚ × ℚ)} {box : Bounds} {angles : List ℚ}
    (h : radialCheck radial box angles = true) {t : ℝ} (ht : Contains box t) :
    radialValue radial t ≤ (radialUpper radial angles : ℝ) := by
  induction radial generalizing angles with
  | nil => cases angles <;> simp [radialCheck, radialValue, radialUpper] at h ⊢
  | cons p ps ih =>
    cases angles with
    | nil => simp [radialCheck] at h
    | cons a as =>
      simp only [radialCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      have hw : (0 : ℝ) ≤ p.2 := by exact_mod_cast h.1.1
      have hc := DiskCovering.Exact.Interval.QuadraticCircleCap.sound h.1.2 ht
      have hr := ih h.2
      change (p.2 : ℝ) * beta p.1 t + radialValue ps t ≤ _
      simpa [radialUpper, beta, Rat.cast_add, Rat.cast_mul] using
        add_le_add (mul_le_mul_of_nonneg_left hc hw) hr

structure OwnerCertificate where
  outerAngle : ℚ
  radialAngles : List ℚ
  deriving Repr, DecidableEq

def OwnerCertificate.upper (r : Row) (c : OwnerCertificate) : ℚ :=
  r.outer * c.outerAngle + radialUpper r.radial c.radialAngles
def OwnerCertificate.check (r : Row) (box : Bounds) (c : OwnerCertificate) : Bool :=
  decide (0 ≤ r.outer) && DiskCovering.Exact.Interval.QuadraticCircleCap.check outerRadius box c.outerAngle &&
    radialCheck r.radial box c.radialAngles
noncomputable def ownerValue (r : Row) (o : ℝ) : ℝ :=
  (r.outer : ℝ) * beta outerRadius o + radialValue r.radial o

theorem OwnerCertificate.sound {r : Row} {box : Bounds} {c : OwnerCertificate}
    (h : c.check r box = true) {o : ℝ} (ho : Contains box o) :
    ownerValue r o ≤ (c.upper r : ℝ) := by
  simp only [OwnerCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp : (0 : ℝ) ≤ r.outer := by exact_mod_cast h.1.1
  have hc := DiskCovering.Exact.Interval.QuadraticCircleCap.sound h.1.2 ho
  have hr := radial_sound h.2 ho
  simpa only [ownerValue, OwnerCertificate.upper, beta, Rat.cast_add, Rat.cast_mul] using
    add_le_add (mul_le_mul_of_nonneg_left hc hp) hr

inductive EndpointCertificate where
  | asin (angle : ℚ)
  | acos (angle : ℚ)
  | mixed (asinAngle acosAngle : ℚ)
  deriving Repr, DecidableEq

def EndpointCertificate.upper : EndpointCertificate → ℚ
  | .asin a | .acos a => a
  | .mixed a b => max a b
def EndpointCertificate.check (o t : Bounds) : EndpointCertificate → Bool
  | .asin a => decide ((o.lo - 1) ^ 2 ≤ t.lo ^ 2 - 1) &&
      DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck (1 / t.lo) a
  | .acos a => decide (t.hi ^ 2 - 1 < (o.lo - 1) ^ 2) &&
      DiskCovering.Exact.Interval.QuadraticCircleCap.check (o.lo - 1) t a
  | .mixed a b => DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck (1 / t.lo) a &&
      DiskCovering.Exact.Interval.QuadraticCircleCap.check (o.lo - 1) t b

theorem EndpointCertificate.sound {c : EndpointCertificate} {obox tbox : Bounds}
    (h : c.check obox tbox = true) (ho0 : 1 < obox.lo) (ht0 : 1 < tbox.lo)
    {o t : ℝ} (ho : Contains obox o) (ht : Contains tbox t) :
    endpoint o t ≤ (c.upper : ℝ) := by
  have hoL : (1 : ℝ) < obox.lo := by exact_mod_cast ho0
  have htL : (1 : ℝ) < tbox.lo := by exact_mod_cast ht0
  have htP : 0 < t := (by linarith : (0 : ℝ) < tbox.lo).trans_le ht.1
  have hasin (a : ℚ) (ha : DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck (1 / tbox.lo) a = true) :
      Real.arcsin (1 / t) ≤ (a : ℝ) := by
    apply DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound ha
    push_cast
    exact one_div_le_one_div_of_le (by linarith : (0 : ℝ) < tbox.lo) ht.1
  apply (endpoint_antitone_owner hoL ho.1 (htL.trans_le ht.1)).trans
  cases c with
  | asin a =>
    obtain ⟨hf, ha⟩ := Bool.and_eq_true_iff.mp h
    have hfR : ((obox.lo : ℝ) - 1) ^ 2 ≤ (tbox.lo : ℝ) ^ 2 - 1 := by
      exact_mod_cast (of_decide_eq_true hf : (obox.lo - 1) ^ 2 ≤ tbox.lo ^ 2 - 1)
    have hbranch : ((obox.lo : ℝ) - 1) ^ 2 ≤ t ^ 2 - 1 := by nlinarith [ht.1]
    rw [endpoint, ite_eq_left hbranch]
    exact hasin a ha
  | acos a =>
    obtain ⟨hf, ha⟩ := Bool.and_eq_true_iff.mp h
    have hfR : (tbox.hi : ℝ) ^ 2 - 1 < ((obox.lo : ℝ) - 1) ^ 2 := by
      exact_mod_cast (of_decide_eq_true hf : tbox.hi ^ 2 - 1 < (obox.lo - 1) ^ 2)
    have hbranch : ¬ ((obox.lo : ℝ) - 1) ^ 2 ≤ t ^ 2 - 1 := by nlinarith [ht.2]
    rw [endpoint, ite_eq_right hbranch]
    simpa [beta, EndpointCertificate.upper] using DiskCovering.Exact.Interval.QuadraticCircleCap.sound ha ht
  | mixed a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    unfold endpoint
    split_ifs
    · simpa only [EndpointCertificate.upper, Rat.cast_max] using
        (hasin a ha).trans (le_max_left (a : ℝ) b)
    · simpa [EndpointCertificate.upper, beta] using
        (DiskCovering.Exact.Interval.QuadraticCircleCap.sound hb ht).trans (le_max_right (a : ℝ) b)

def mix (r : Row) (m : ℕ) : ℚ := if m = 1 then r.mixSingle else r.mixDouble
def limit (r : Row) (m : ℕ) : ℚ := if m = 1 then r.singleLimit else r.doubleLimit
noncomputable def common (m : ℕ) (o : ℝ) : ℝ :=
  if m = 1 then Real.arcsin (1 / (o - 1)) else Real.arcsin (2 / o)
def commonArgument (m : ℕ) (o : Bounds) : ℚ :=
  if m = 1 then 1 / (o.lo - 1) else 2 / o.lo

theorem common_sound {m : ℕ} {box : Bounds} {angle : ℚ}
    (h : DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck (commonArgument m box) angle = true)
    (hlo : 1 < box.lo) {o : ℝ} (ho : Contains box o) :
    common m o ≤ (angle : ℝ) := by
  have hloR : (1 : ℝ) < box.lo := by exact_mod_cast hlo
  unfold common commonArgument at *
  split_ifs at * with hm
  · apply DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound h
    push_cast
    exact one_div_le_one_div_of_le (by linarith) (sub_le_sub_right ho.1 1)
  · apply DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound h
    push_cast
    apply (div_le_div_iff₀ (by linarith [ho.1] : (0 : ℝ) < o) (by linarith : (0 : ℝ) < box.lo)).2
    linarith [ho.1]

structure JointLeaf where
  endpoint : EndpointCertificate
  commonAngle : ℚ
  shellAngles : List ℚ
  owner : OwnerCertificate
  starIndex : ℕ
  deriving Repr, DecidableEq

noncomputable def jointValue (r : Row) (m : ℕ) (o t s v : ℝ) : ℝ :=
  (1 - (mix r m : ℝ)) * endpoint o t + (mix r m : ℝ) * common m o / m +
    radialValue r.radial t + (r.star : ℝ) * capMass r.linear r.quadratic t s (v ^ 2) +
      ownerValue r o / m

def JointLeaf.upper (r : Row) (m : ℕ) (c : JointLeaf) (starBound : ℚ) : ℚ :=
  (1 - mix r m) * c.endpoint.upper + mix r m * c.commonAngle / m +
    radialUpper r.radial c.shellAngles + r.star * starBound + c.owner.upper r / m

def JointLeaf.check (r : Row) (stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate)
    (m : ℕ) (o t : Bounds) (c : JointLeaf) : Bool :=
  match stars[c.starIndex]? with
  | none => false
  | some star =>
    decide (0 < m) &&
    decide (1 < o.lo ∧ 1 < t.lo ∧ 0 ≤ mix r m ∧ mix r m ≤ 1 ∧ 0 ≤ r.star ∧
      star.shell = t ∧ c.upper r m star.bound < limit r m) &&
    c.endpoint.check o t && DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck (commonArgument m o) c.commonAngle &&
    radialCheck r.radial t c.shellAngles && c.owner.check r o

theorem JointLeaf.sound {r : Row} {stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate}
    {m : ℕ} {obox tbox : Bounds} {c : JointLeaf}
    (hstars : ∀ i (hi : i < stars.size), (stars[i]).check r = true)
    (h : c.check r stars m obox tbox = true)
    {o t s v : ℝ} (ho : Contains obox o) (ht : Contains tbox t)
    (hv : (r.low : ℝ) ≤ v ∧ v ≤ (r.high : ℝ)) (hs : 0 < s)
    (htriangle : |t - s| ≤ v) : jointValue r m o t s v < (limit r m : ℝ) := by
  unfold JointLeaf.check at h
  cases hstar : stars[c.starIndex]? with
  | none => simp [hstar] at h
  | some star =>
    rw [hstar] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hm, hf⟩, hep⟩, hc⟩, hr⟩, hoC⟩ := h
    obtain ⟨ho0, ht0, hm0, hm1, hs0, hbox, hstrict⟩ := hf
    have hmP : (0 : ℝ) < m := by exact_mod_cast hm
    have hm0R : (0 : ℝ) ≤ mix r m := by exact_mod_cast hm0
    have hm1R : (mix r m : ℝ) ≤ 1 := by exact_mod_cast hm1
    have hs0R : (0 : ℝ) ≤ r.star := by exact_mod_cast hs0
    have hstarCheck : star.check r = true := by
      have hi : c.starIndex < stars.size := by
        exact (Array.getElem?_eq_some_iff.mp hstar).1
      have he : stars[c.starIndex] = star := (Array.getElem?_eq_some_iff.mp hstar).2
      simpa only [he] using hstars c.starIndex hi
    have hmass := OneDeepStarChecker.Certificate.sound hstarCheck
      (by simpa only [hbox] using ht) hv hs htriangle
    have he := EndpointCertificate.sound hep ho0 ht0 ho ht
    have hcommon := common_sound hc ho0 ho
    have hradial := radial_sound hr ht
    have howner := OwnerCertificate.sound hoC ho
    have htotal : jointValue r m o t s v ≤ (c.upper r m star.bound : ℝ) := by
      unfold jointValue JointLeaf.upper
      push_cast
      exact add_le_add (add_le_add (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hm1R))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcommon hm0R) hmP.le))
        hradial) (mul_le_mul_of_nonneg_left hmass hs0R))
        (div_le_div_of_nonneg_right howner hmP.le)
    exact htotal.trans_lt (by exact_mod_cast hstrict)

inductive JointTree where
  | empty
  | leaf (certificate : JointLeaf)
  | ownerSplit (left right : JointTree)
  | shellSplit (left right : JointTree)
  deriving Repr, DecidableEq

def JointTree.check (r : Row) (stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate)
    (m : ℕ) (o t : Bounds) : JointTree → Bool
  | .empty => decide (t.hi + 2 < o.lo)
  | .leaf c => c.check r stars m o t
  | .ownerSplit a b => a.check r stars m (leftHalf o) t && b.check r stars m (rightHalf o) t
  | .shellSplit a b => a.check r stars m o (leftHalf t) && b.check r stars m o (rightHalf t)

theorem JointTree.sound (tree : JointTree) {r : Row}
    {stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate} {m : ℕ} {obox tbox : Bounds}
    (hstars : ∀ i (hi : i < stars.size), (stars[i]).check r = true)
    (h : tree.check r stars m obox tbox = true)
    {o t s v : ℝ} (ho : Contains obox o) (ht : Contains tbox t)
    (hv : (r.low : ℝ) ≤ v ∧ v ≤ (r.high : ℝ)) (hs : 0 < s)
    (htriangle : |t - s| ≤ v) (hrods : o ≤ t + 2) :
    jointValue r m o t s v < (limit r m : ℝ) := by
  induction tree generalizing obox tbox with
  | empty =>
    have hf : (tbox.hi : ℝ) + 2 < obox.lo := by
      exact_mod_cast (of_decide_eq_true h : tbox.hi + 2 < obox.lo)
    linarith [ho.1, ht.2]
  | leaf c => exact c.sound hstars h ho ht hv hs htriangle
  | ownerSplit a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rcases midpoint_cases ho with ho | ho
    · exact iha ha ho ht
    · exact ihb hb ho ht
  | shellSplit a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rcases midpoint_cases ht with ht | ht
    · exact iha ha ho ht
    · exact ihb hb ho ht

inductive OuterTree where
  | leaf (certificate : OwnerCertificate)
  | split (left right : OuterTree)
  deriving Repr, DecidableEq

def OuterTree.check (r : Row) (o : Bounds) : OuterTree → Bool
  | .leaf c => c.check r o && decide (c.upper r < r.outerLimit)
  | .split a b => a.check r (leftHalf o) && b.check r (rightHalf o)

theorem OuterTree.sound (tree : OuterTree) {r : Row} {box : Bounds}
    (h : tree.check r box = true) {o : ℝ} (ho : Contains box o) :
    ownerValue r o < (r.outerLimit : ℝ) := by
  induction tree generalizing box with
  | leaf c =>
    obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp h
    exact (c.sound hc ho).trans_lt (by exact_mod_cast
      (of_decide_eq_true hb : c.upper r < r.outerLimit))
  | split a b iha ihb =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rcases midpoint_cases ho with ho | ho
    · exact iha ha ho
    · exact ihb hb ho

structure Certificate where
  stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate
  single : JointTree
  double : Option JointTree
  outer : OuterTree

def Certificate.check (r : Row) (c : Certificate) : Bool :=
  r.check &&
  (List.finRange c.stars.size).all (fun i => (c.stars[i]).check r) &&
  c.single.check r c.stars 1 ownerBox shellBox &&
  (if r.doubles = 0 then true else match c.double with
    | none => false
    | some tree => tree.check r c.stars 2 ownerBox shellBox) &&
  c.outer.check r ownerBox

theorem Certificate.stars_sound {r : Row} {c : Certificate}
    (h : c.check r = true) :
    ∀ i (hi : i < c.stars.size), (c.stars[i]).check r = true := by
  simp only [Certificate.check, Bool.and_eq_true] at h
  intro i hi
  exact (List.all_eq_true.mp h.1.1.1.2) ⟨i, hi⟩ (List.mem_finRange _)

theorem Certificate.joint_sound {r : Row} {c : Certificate}
    (h : c.check r = true) {m : ℕ}
    (hm : m = 1 ∨ (m = 2 ∧ r.doubles ≠ 0))
    {o t s v : ℝ} (ho : Contains ownerBox o) (ht : Contains shellBox t)
    (hv : (r.low : ℝ) ≤ v ∧ v ≤ (r.high : ℝ)) (hs : 0 < s)
    (htriangle : |t - s| ≤ v) (hrods : o ≤ t + 2) :
    jointValue r m o t s v < (limit r m : ℝ) := by
  have hstars := c.stars_sound h
  simp only [Certificate.check, Bool.and_eq_true] at h
  rcases hm with rfl | ⟨rfl, hm⟩
  · exact c.single.sound hstars h.1.1.2 ho ht hv hs htriangle hrods
  · have hd := h.1.2
    rw [ite_eq_right hm] at hd
    cases he : c.double with
    | none => simp [he] at hd
    | some tree =>
      rw [he] at hd
      exact tree.sound hstars hd ho ht hv hs htriangle hrods

theorem Certificate.outer_sound {r : Row} {c : Certificate}
    (h : c.check r = true) {o : ℝ} (ho : Contains ownerBox o) :
    ownerValue r o < (r.outerLimit : ℝ) :=
  c.outer.sound (Bool.and_eq_true_iff.mp h).2 ho

theorem Certificate.row_sound {r : Row} {c : Certificate}
    (h : c.check r = true) : r.check = true := by
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).1

/-! ## Soundness bridges to `NativeKernel.quadCircleCapCheck` / `asinCheck` -/

@[no_expose, noinline] def radialCheckFast : List (ℚ × ℚ) → Bounds → List ℚ → Bool
  | [], _, [] => true
  | p :: ps, box, a :: as => decide (0 ≤ p.2) &&
      DiskCovering.N27.Lower.NativeKernel.quadCircleCapCheck p.1 (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB box) a &&
      radialCheckFast ps box as
  | _, _, _ => false

theorem radialCheckFast_eq (radial : List (ℚ × ℚ)) (box : Bounds) (angles : List ℚ) :
    radialCheckFast radial box angles = radialCheck radial box angles := by
  induction radial generalizing angles with
  | nil => cases angles <;> rfl
  | cons p ps ih =>
    cases angles with
    | nil => rfl
    | cons a as =>
      simp only [radialCheckFast, radialCheck, DiskCovering.N27.Lower.Classification.NativeKernelBridge.quadCircleCapCheck_eq, ih]

@[csimp] theorem radialCheck_csimp : @radialCheck = @radialCheckFast := by
  funext radial box angles
  exact (radialCheckFast_eq radial box angles).symm

@[no_expose, noinline] def OwnerCertificate.checkFast (r : Row) (box : Bounds)
    (c : OwnerCertificate) : Bool :=
  decide (0 ≤ r.outer) &&
    DiskCovering.N27.Lower.NativeKernel.quadCircleCapCheck outerRadius (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB box) c.outerAngle &&
    radialCheckFast r.radial box c.radialAngles

theorem OwnerCertificate.checkFast_eq (r : Row) (box : Bounds) (c : OwnerCertificate) :
    c.checkFast r box = c.check r box := by
  simp only [OwnerCertificate.checkFast, OwnerCertificate.check,
    DiskCovering.N27.Lower.Classification.NativeKernelBridge.quadCircleCapCheck_eq, radialCheckFast_eq]

@[csimp] theorem OwnerCertificate.check_csimp :
    @OwnerCertificate.check = @OwnerCertificate.checkFast := by
  funext r box c
  exact (OwnerCertificate.checkFast_eq r box c).symm

@[no_expose, noinline] def EndpointCertificate.checkFast (o t : Bounds) :
    EndpointCertificate → Bool
  | .asin a => decide ((o.lo - 1) ^ 2 ≤ t.lo ^ 2 - 1) &&
      DiskCovering.N27.Lower.NativeKernel.asinCheck (1 / t.lo) a
  | .acos a => decide (t.hi ^ 2 - 1 < (o.lo - 1) ^ 2) &&
      DiskCovering.N27.Lower.NativeKernel.quadCircleCapCheck (o.lo - 1) (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB t) a
  | .mixed a b => DiskCovering.N27.Lower.NativeKernel.asinCheck (1 / t.lo) a &&
      DiskCovering.N27.Lower.NativeKernel.quadCircleCapCheck (o.lo - 1) (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB t) b

theorem EndpointCertificate.checkFast_eq (o t : Bounds) (c : EndpointCertificate) :
    c.checkFast o t = c.check o t := by
  cases c <;> simp only [EndpointCertificate.checkFast, EndpointCertificate.check,
    DiskCovering.N27.Lower.Classification.NativeKernelBridge.asinCheck_eq, DiskCovering.N27.Lower.Classification.NativeKernelBridge.quadCircleCapCheck_eq]

@[csimp] theorem EndpointCertificate.check_csimp :
    @EndpointCertificate.check = @EndpointCertificate.checkFast := by
  funext o t c
  exact (EndpointCertificate.checkFast_eq o t c).symm

@[no_expose, noinline] def JointLeaf.checkFast (r : Row)
    (stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate) (m : ℕ) (o t : Bounds) (c : JointLeaf) : Bool :=
  match stars[c.starIndex]? with
  | none => false
  | some star =>
    decide (0 < m) &&
    decide (1 < o.lo ∧ 1 < t.lo ∧ 0 ≤ mix r m ∧ mix r m ≤ 1 ∧ 0 ≤ r.star ∧
      star.shell = t ∧ c.upper r m star.bound < limit r m) &&
    c.endpoint.checkFast o t && DiskCovering.N27.Lower.NativeKernel.asinCheck (commonArgument m o) c.commonAngle &&
    radialCheckFast r.radial t c.shellAngles && c.owner.checkFast r o

theorem JointLeaf.checkFast_eq (r : Row) (stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate)
    (m : ℕ) (o t : Bounds) (c : JointLeaf) :
    c.checkFast r stars m o t = c.check r stars m o t := by
  unfold JointLeaf.checkFast JointLeaf.check
  cases stars[c.starIndex]? with
  | none => rfl
  | some star =>
    simp only [EndpointCertificate.checkFast_eq, DiskCovering.N27.Lower.Classification.NativeKernelBridge.asinCheck_eq,
      radialCheckFast_eq, OwnerCertificate.checkFast_eq]

@[csimp] theorem JointLeaf.check_csimp : @JointLeaf.check = @JointLeaf.checkFast := by
  funext r stars m o t c
  exact (JointLeaf.checkFast_eq r stars m o t c).symm

/-! ## Soundness bridge to `NativeKernel.nJointTreeCheck` -/

def compileEndpoint : EndpointCertificate → DiskCovering.N27.Lower.NativeKernel.NEndpoint
  | .asin a => .asin a
  | .acos a => .acos a
  | .mixed a b => .mixed a b

def compileOwner (c : OwnerCertificate) : DiskCovering.N27.Lower.NativeKernel.NOwner :=
  ⟨c.outerAngle, c.radialAngles⟩

def compileJointLeaf (c : JointLeaf) : DiskCovering.N27.Lower.NativeKernel.NJointLeaf :=
  ⟨compileEndpoint c.endpoint, c.commonAngle, c.shellAngles, compileOwner c.owner, c.starIndex⟩

def compileJointTree : JointTree → DiskCovering.N27.Lower.NativeKernel.NJointTree
  | .empty => .empty
  | .leaf c => .leaf (compileJointLeaf c)
  | .ownerSplit a b => .ownerSplit (compileJointTree a) (compileJointTree b)
  | .shellSplit a b => .shellSplit (compileJointTree a) (compileJointTree b)

private theorem nRadialUpper_eq (radial : List (ℚ × ℚ)) (angles : List ℚ) :
    DiskCovering.N27.Lower.NativeKernel.nRadialUpper radial angles = radialUpper radial angles := by
  induction radial generalizing angles with
  | nil => cases angles <;> rfl
  | cons p ps ih =>
    cases angles with
    | nil => rfl
    | cons a as =>
      simp only [DiskCovering.N27.Lower.NativeKernel.nRadialUpper, radialUpper, ih]; rfl

private theorem nRadialCheck_eq (radial : List (ℚ × ℚ)) (box : Bounds) (angles : List ℚ) :
    DiskCovering.N27.Lower.NativeKernel.nRadialCheck radial (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB box) angles =
      radialCheck radial box angles := by
  induction radial generalizing angles with
  | nil => cases angles <;> rfl
  | cons p ps ih =>
    cases angles with
    | nil => rfl
    | cons a as =>
      simp only [DiskCovering.N27.Lower.NativeKernel.nRadialCheck, radialCheck, DiskCovering.N27.Lower.Classification.NativeKernelBridge.rle_eq,
        DiskCovering.N27.Lower.Classification.NativeKernelBridge.quadCircleCapCheck_eq, ih]

private theorem nEndpointUpper_eq (c : EndpointCertificate) :
    DiskCovering.N27.Lower.NativeKernel.nEndpointUpper (compileEndpoint c) = c.upper := by
  cases c with
  | asin a => rfl
  | acos a => rfl
  | mixed a b => exact DiskCovering.N27.Lower.Classification.NativeKernelBridge.rmax_eq a b

private theorem nEndpointCheck_eq (o t : Bounds) (c : EndpointCertificate) :
    DiskCovering.N27.Lower.NativeKernel.nEndpointCheck (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB o) (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB t)
      (compileEndpoint c) = c.check o t := by
  cases c with
  | asin a =>
    unfold compileEndpoint DiskCovering.N27.Lower.NativeKernel.nEndpointCheck EndpointCertificate.check
    dsimp only [DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB]
    rw [DiskCovering.N27.Lower.Classification.NativeKernelBridge.rle_eq, DiskCovering.N27.Lower.Classification.NativeKernelBridge.asinCheck_eq]
    have h1 : Rat.mul (Rat.sub o.lo 1) (Rat.sub o.lo 1) = (o.lo - 1) ^ 2 := by
      change (o.lo - 1) * (o.lo - 1) = _; ring
    have h2 : Rat.sub (Rat.mul t.lo t.lo) 1 = t.lo ^ 2 - 1 := by
      change t.lo * t.lo - 1 = _; ring
    rw [h1, h2]; rfl
  | acos a =>
    unfold compileEndpoint DiskCovering.N27.Lower.NativeKernel.nEndpointCheck EndpointCertificate.check
    dsimp only
    rw [DiskCovering.N27.Lower.Classification.NativeKernelBridge.rlt_eq, DiskCovering.N27.Lower.Classification.NativeKernelBridge.quadCircleCapCheck_eq]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB]
    have h1 : Rat.mul (Rat.sub o.lo 1) (Rat.sub o.lo 1) = (o.lo - 1) ^ 2 := by
      change (o.lo - 1) * (o.lo - 1) = _; ring
    have h2 : Rat.sub (Rat.mul t.hi t.hi) 1 = t.hi ^ 2 - 1 := by
      change t.hi * t.hi - 1 = _; ring
    rw [h1, h2]; rfl
  | mixed a b =>
    unfold compileEndpoint DiskCovering.N27.Lower.NativeKernel.nEndpointCheck EndpointCertificate.check
    dsimp only
    rw [DiskCovering.N27.Lower.Classification.NativeKernelBridge.asinCheck_eq, DiskCovering.N27.Lower.Classification.NativeKernelBridge.quadCircleCapCheck_eq]
    rfl

private theorem nOwnerUpper_eq (r : Row) (c : OwnerCertificate) :
    DiskCovering.N27.Lower.NativeKernel.nOwnerUpper r.outer r.radial (compileOwner c) = c.upper r := by
  unfold DiskCovering.N27.Lower.NativeKernel.nOwnerUpper OwnerCertificate.upper compileOwner
  rw [nRadialUpper_eq]; rfl

private theorem nOwnerCheck_eq (r : Row) (box : Bounds) (c : OwnerCertificate) :
    DiskCovering.N27.Lower.NativeKernel.nOwnerCheck outerRadius r.outer r.radial (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB box)
      (compileOwner c) = c.check r box := by
  unfold DiskCovering.N27.Lower.NativeKernel.nOwnerCheck OwnerCertificate.check compileOwner
  rw [DiskCovering.N27.Lower.Classification.NativeKernelBridge.rle_eq, DiskCovering.N27.Lower.Classification.NativeKernelBridge.quadCircleCapCheck_eq, nRadialCheck_eq]

private theorem nJointLeafCheck_eq (r : Row)
    (stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate) (m : ℕ) (o t : Bounds) (c : JointLeaf) :
    DiskCovering.N27.Lower.NativeKernel.nJointLeafCheck outerRadius r.outer r.star (mix r m) (limit r m) r.radial
      (stars.map (fun s => DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB s.shell))
      (stars.map (fun s => s.bound)) m
      (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB o) (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB t) (compileJointLeaf c) =
    c.check r stars m o t := by
  unfold DiskCovering.N27.Lower.NativeKernel.nJointLeafCheck JointLeaf.check compileJointLeaf
  by_cases hlt : c.starIndex < stars.size
  · have hlt' : c.starIndex < (stars.map (fun s => DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB s.shell)).size := by
      simpa using hlt
    rw [dite_eq_left hlt', Array.getElem?_eq_getElem hlt]
    dsimp only
    have hsh : (stars.map (fun s => DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB s.shell))[c.starIndex]'hlt' =
        DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB (stars[c.starIndex]'hlt).shell := by simp
    have hbd : (stars.map (fun s => s.bound))[c.starIndex]! = (stars[c.starIndex]'hlt).bound := by
      rw [getElem!_pos (stars.map (fun s => s.bound)) c.starIndex (by simpa using hlt)]
      simp
    rw [hsh, hbd, nEndpointUpper_eq, nRadialUpper_eq, nOwnerUpper_eq,
      nEndpointCheck_eq, nRadialCheck_eq, nOwnerCheck_eq, DiskCovering.N27.Lower.Classification.NativeKernelBridge.asinCheck_eq]
    have hup :
        Rat.add
          (Rat.add
            (Rat.add
              (Rat.add
                (Rat.mul (Rat.sub 1 (mix r m)) c.endpoint.upper)
                (Rat.div (Rat.mul (mix r m) c.commonAngle) (DiskCovering.N27.Lower.NativeKernel.rnat m)))
              (radialUpper r.radial c.shellAngles))
            (Rat.mul r.star (stars[c.starIndex]'hlt).bound))
          (Rat.div (c.owner.upper r) (DiskCovering.N27.Lower.NativeKernel.rnat m)) =
        c.upper r m (stars[c.starIndex]'hlt).bound := by
      unfold JointLeaf.upper DiskCovering.N27.Lower.NativeKernel.rnat
      change (1 - mix r m) * c.endpoint.upper + mix r m * c.commonAngle / (m : ℚ) +
        radialUpper r.radial c.shellAngles + r.star * (stars[c.starIndex]'hlt).bound +
        c.owner.upper r / (m : ℚ) = _
      rfl
    have hcarg : (if (m == 1) = true then Rat.div 1 (Rat.sub o.lo 1)
        else Rat.div (DiskCovering.N27.Lower.NativeKernel.rnat 2) o.lo) = commonArgument m o := by
      unfold commonArgument DiskCovering.N27.Lower.NativeKernel.rnat
      by_cases hm : m = 1
      · simp only [hm, beq_self_eq_true, ↓reduceIte]; rfl
      · simp only [beq_iff_eq, hm, ↓reduceIte]; rfl
    have hshell : (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB (stars[c.starIndex]'hlt).shell ==
        DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB t) = decide ((stars[c.starIndex]'hlt).shell = t) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      cases (stars[c.starIndex]'hlt).shell; cases t
      simp [DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB]
    rw [hshell]
    dsimp only [DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB]
    rw [hup, hcarg]
    simp only [DiskCovering.N27.Lower.Classification.NativeKernelBridge.rlt_eq, DiskCovering.N27.Lower.Classification.NativeKernelBridge.rle_eq]
    rw [Bool.eq_iff_iff]
    simp [Bool.and_eq_true, and_assoc]
  · have hlt' : ¬(c.starIndex < (stars.map (fun s => DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB s.shell)).size) := by
      simpa using hlt
    rw [dite_eq_right hlt', Array.getElem?_eq_none (Nat.le_of_not_lt hlt)]

private theorem nJointTreeCheck_eq (r : Row)
    (stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate) (m : ℕ) (o t : Bounds) (tree : JointTree) :
    DiskCovering.N27.Lower.NativeKernel.nJointTreeCheck outerRadius r.outer r.star (mix r m) (limit r m) r.radial
      (stars.map (fun s => DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB s.shell))
      (stars.map (fun s => s.bound)) m
      (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB o) (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB t) (compileJointTree tree) =
    tree.check r stars m o t := by
  induction tree generalizing o t with
  | empty =>
    unfold compileJointTree DiskCovering.N27.Lower.NativeKernel.nJointTreeCheck JointTree.check
    rw [DiskCovering.N27.Lower.Classification.NativeKernelBridge.rlt_eq]; rfl
  | leaf c =>
    exact nJointLeafCheck_eq r stars m o t c
  | ownerSplit a b iha ihb =>
    unfold compileJointTree DiskCovering.N27.Lower.NativeKernel.nJointTreeCheck JointTree.check
    rw [DiskCovering.N27.Lower.Classification.NativeKernelBridge.rbLeft_eq, DiskCovering.N27.Lower.Classification.NativeKernelBridge.rbRight_eq, iha, ihb]
  | shellSplit a b iha ihb =>
    unfold compileJointTree DiskCovering.N27.Lower.NativeKernel.nJointTreeCheck JointTree.check
    rw [DiskCovering.N27.Lower.Classification.NativeKernelBridge.rbLeft_eq, DiskCovering.N27.Lower.Classification.NativeKernelBridge.rbRight_eq, iha, ihb]

@[no_expose, noinline] def JointTree.checkFast (r : Row)
    (stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate) (m : ℕ) (o t : Bounds) (tree : JointTree) : Bool :=
  DiskCovering.N27.Lower.NativeKernel.nJointTreeCheck outerRadius r.outer r.star (mix r m) (limit r m) r.radial
    (stars.map (fun s => DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB s.shell))
    (stars.map (fun s => s.bound)) m
    (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB o) (DiskCovering.N27.Lower.Classification.NativeKernelBridge.toRB t) (compileJointTree tree)

theorem JointTree.checkFast_eq (r : Row) (stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate)
    (m : ℕ) (o t : Bounds) (tree : JointTree) :
    tree.checkFast r stars m o t = tree.check r stars m o t :=
  nJointTreeCheck_eq r stars m o t tree

@[csimp] theorem JointTree.check_csimp : @JointTree.check = @JointTree.checkFast := by
  funext r stars m o t tree
  exact (JointTree.checkFast_eq r stars m o t tree).symm

end DiskCovering.N27.Lower.Classification.OneDeepPriceChecker
