module

public import DiskCovering.N27.Lower.Classification.OneDeepAnalytic
public import DiskCovering.N27.Lower.Classification.OneDeepEncoding
public import DiskCovering.N27.Lower.Classification.OneDeepAuxiliary

@[expose] public section

/-! The same complete pointwise theory with every positive support
multiplicity up to four.  Analytic metadata are independent of the final
owner/shell budget; each accepted branch is an actual full-domain tree. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepFamily
open DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepPriceChecker DiskCovering.N27.Lower.Classification.OneDeepEncoding DiskCovering.Exact.Interval

structure Family where
  base : Row
  active : Fin 4 → Bool
  mixes : Fin 4 → ℚ
  limits : Fin 4 → ℚ
  auxiliaryLimit : ℚ

def multiplicity (i : Fin 4) : ℕ := i.val + 1
def Family.offer (f : Family) (i : Fin 4) : Row :=
  { f.base with
    mixSingle := f.mixes i
    mixDouble := f.mixes i
    singleLimit := f.limits i
    doubleLimit := f.limits i }

@[simp] theorem mix_offer (f : Family) (i : Fin 4) (m : ℕ) :
    mix (f.offer i) m = f.mixes i := by unfold mix Family.offer; split_ifs <;> rfl
@[simp] theorem limit_offer (f : Family) (i : Fin 4) (m : ℕ) :
    limit (f.offer i) m = f.limits i := by unfold limit Family.offer; split_ifs <;> rfl
@[simp] theorem analytic_offer (f : Family) (i : Fin 4) :
    (f.offer i).analyticCheck = f.base.analyticCheck := rfl
@[simp] theorem star_offer (f : Family) (i : Fin 4) (c : DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate) :
    c.check (f.offer i) = c.check f.base := rfl

structure Certificate where
  stars : Array DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate
  trees : Fin 4 → Option JointTree
  outer : OuterTree
  auxiliaryAngles : List ℚ

def branchCheck (f : Family) (c : Certificate) (i : Fin 4) : Bool :=
  if f.active i then
    match c.trees i with
    | none => false
    | some tree => decide (0 ≤ f.mixes i ∧ f.mixes i ≤ 1) &&
        tree.check (f.offer i) c.stars (multiplicity i) ownerBox shellBox
  else true

def Certificate.check (f : Family) (c : Certificate) : Bool :=
  f.base.analyticCheck &&
  (List.finRange c.stars.size).all (fun i => (c.stars[i]).check f.base) &&
  (List.finRange 4).all (branchCheck f c) &&
  c.outer.check f.base ownerBox &&
  (DiskCovering.N27.Lower.Classification.OneDeepAuxiliary.checkRadial f.base.radial c.auxiliaryAngles &&
    decide (radialUpper f.base.radial c.auxiliaryAngles ≤ f.auxiliaryLimit))

theorem Certificate.base_analytic {f : Family} {c : Certificate}
    (h : c.check f = true) : f.base.analyticCheck = true := by
  simp only [Certificate.check, Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem Certificate.stars_sound {f : Family} {c : Certificate}
    (h : c.check f = true) (offer : Fin 4) :
    ∀ i (hi : i < c.stars.size), (c.stars[i]).check (f.offer offer) = true := by
  simp only [Certificate.check, Bool.and_eq_true] at h
  intro i hi
  rw [star_offer]
  exact (List.all_eq_true.mp h.1.1.1.2) ⟨i, hi⟩ (List.mem_finRange _)

theorem Certificate.mixes_sound {f : Family} {c : Certificate}
    (h : c.check f = true) (i : Fin 4) (hi : f.active i = true) :
    0 ≤ f.mixes i ∧ f.mixes i ≤ 1 := by
  simp only [Certificate.check, Bool.and_eq_true] at h
  have hb := (List.all_eq_true.mp h.1.1.2) i (List.mem_finRange i)
  unfold branchCheck at hb
  rw [hi] at hb
  cases he : c.trees i with
  | none => simp [he] at hb
  | some tree =>
    rw [he] at hb
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hb).1

theorem Certificate.joint {f : Family} {c : Certificate}
    (h : c.check f = true) (i : Fin 4) (hi : f.active i = true)
    {o t s v : ℝ} (ho : Contains ownerBox o) (ht : (shellLower : ℝ) ≤ t)
    (hv : (f.base.low : ℝ) ≤ v ∧ v ≤ (f.base.high : ℝ)) (hs : 0 < s)
    (htriangle : |t - s| ≤ v) (hrods : o ≤ t + 2) :
    jointValue (f.offer i) (multiplicity i) o t s v < (f.limits i : ℝ) := by
  have ha := c.base_analytic h
  have hstars := c.stars_sound h i
  simp only [Certificate.check, Bool.and_eq_true] at h
  have hb := (List.all_eq_true.mp h.1.1.2) i (List.mem_finRange i)
  unfold branchCheck at hb
  rw [hi] at hb
  cases he : c.trees i with
  | none => simp [he] at hb
  | some tree =>
    rw [he] at hb
    obtain ⟨hm, htC⟩ := Bool.and_eq_true_iff.mp hb
    have hm' : 0 ≤ f.mixes i ∧ f.mixes i ≤ 1 := of_decide_eq_true hm
    have hfull := tree.full (by simpa only [analytic_offer] using ha) hstars htC
      (by rw [mix_offer]; exact_mod_cast hm'.2) ho ht hv hs htriangle hrods
    simpa only [limit_offer] using hfull

theorem Certificate.outer_price {f : Family} {c : Certificate}
    (h : c.check f = true) {o : ℝ} (ho : Contains ownerBox o) :
    ownerValue f.base o < (f.base.outerLimit : ℝ) := by
  simp only [Certificate.check, Bool.and_eq_true] at h
  exact c.outer.sound h.1.2 ho

theorem Certificate.auxiliary_price {f : Family} {c : Certificate}
    (h : c.check f = true) {t : ℝ} (ht : 0 < t) :
    radialValue f.base.radial t ≤ (f.auxiliaryLimit : ℝ) := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
  exact (DiskCovering.N27.Lower.Classification.OneDeepAuxiliary.checkRadial_sound ha ht).trans (by
    exact_mod_cast (of_decide_eq_true hb :
      radialUpper f.base.radial c.auxiliaryAngles ≤ f.auxiliaryLimit))

def optionalJoint : Reader (Option JointTree) := fun xs => do
  let (tag, xs) ← natural xs
  if tag = 0 then some (none, xs)
  else if tag = 1 then
    let (tree, xs) ← jointTree 128 xs
    some (some tree, xs)
  else none

def certificate : Reader Certificate := fun xs => do
  let (count, xs) ← natural xs
  let (stars, xs) ← many starCertificate count xs
  let (a, xs) ← optionalJoint xs
  let (b, xs) ← optionalJoint xs
  let (c, xs) ← optionalJoint xs
  let (d, xs) ← optionalJoint xs
  let (outer, xs) ← outerTree 128 xs
  let (auxiliary, xs) ← angleList xs
  some (⟨stars.toArray, ![a, b, c, d], outer, auxiliary⟩, xs)

def decode (text : String) : Option Certificate := do
  let tokens ← (text.splitOn " ").mapM String.toInt?
  let (c, rest) ← certificate tokens
  if rest.isEmpty then some c else none

def check (f : Family) (text : String) : Bool :=
  match decode text with
  | none => false
  | some c => c.check f

theorem sound {f : Family} {text : String} (h : check f text = true) :
    ∃ c : Certificate, c.check f = true := by
  unfold check at h
  cases hc : decode text with
  | none => simp [hc] at h
  | some c => exact ⟨c, by simpa only [hc] using h⟩

end DiskCovering.N27.Lower.Classification.OneDeepFamily
