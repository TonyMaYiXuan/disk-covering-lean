module

public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.Exact.Root.BoxCoordinateMeanValue
public import DiskCovering.Energy.Analytic.TrigonometricQuadratic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

/-!
Coordinatewise Mean Value Theorem centered-form bounds on 1D/2D/3D `FixedIv`
boxes, binary subdivision completeness, exact quadratic elimination on
`ρ ∈ [0, 1]`, and the Eq. (8) midpoint affine minorant for `sin²(d / 2)`.
-/

namespace DiskCovering.N30.Lower.Exact.CoordinateMVT

open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.Exact.Root.BoxCoordinateMeanValue (InBox)
open DiskCovering.Energy.Analytic.TrigonometricQuadratic (affine affine_error)
open scoped BigOperators

/-! ### Computable 1D / 2D / 3D Boxes, Split Trees, and Subdivision Checkers -/

/-- A 1D fixed-point interval box. -/
structure Box1 where
  x : FixedIv
  deriving DecidableEq, Repr

/-- A 2D fixed-point interval box. -/
structure Box2 where
  x : FixedIv
  y : FixedIv
  deriving DecidableEq, Repr

/-- A 3D fixed-point interval box. -/
structure Box3 where
  x : FixedIv
  y : FixedIv
  z : FixedIv
  deriving DecidableEq, Repr

/-- Explicit binary split tree certificate for dimension `d`. -/
inductive BoxTree (d : Nat) where
  | leaf : BoxTree d
  | split (axis : Fin d) (left right : BoxTree d) : BoxTree d
  deriving DecidableEq, Repr

@[inline] def Box1.split (b : Box1) : Box1 × Box1 :=
  let (x1, x2) := b.x.split
  (⟨x1⟩, ⟨x2⟩)

@[inline] def Box2.splitAxis (axis : Fin 2) (b : Box2) : Box2 × Box2 :=
  match axis.val with
  | 0 =>
      let (x1, x2) := b.x.split
      (⟨x1, b.y⟩, ⟨x2, b.y⟩)
  | _ =>
      let (y1, y2) := b.y.split
      (⟨b.x, y1⟩, ⟨b.x, y2⟩)

@[inline] def Box3.splitAxis (axis : Fin 3) (b : Box3) : Box3 × Box3 :=
  match axis.val with
  | 0 =>
      let (x1, x2) := b.x.split
      (⟨x1, b.y, b.z⟩, ⟨x2, b.y, b.z⟩)
  | 1 =>
      let (y1, y2) := b.y.split
      (⟨b.x, y1, b.z⟩, ⟨b.x, y2, b.z⟩)
  | _ =>
      let (z1, z2) := b.z.split
      (⟨b.x, b.y, z1⟩, ⟨b.x, b.y, z2⟩)

/-- Verify a 1D box tree certificate with a leaf predicate. -/
def checkTree1 (leafOk : Box1 → Bool) : BoxTree 1 → Box1 → Bool
  | .leaf, b => leafOk b
  | .split _ l r, b =>
      let (b1, b2) := b.split
      checkTree1 leafOk l b1 && checkTree1 leafOk r b2

/-- Verify a 2D box tree certificate with a leaf predicate. -/
def checkTree2 (leafOk : Box2 → Bool) : BoxTree 2 → Box2 → Bool
  | .leaf, b => leafOk b
  | .split ax l r, b =>
      let (b1, b2) := b.splitAxis ax
      checkTree2 leafOk l b1 && checkTree2 leafOk r b2

/-- Verify a 3D box tree certificate with a leaf predicate. -/
def checkTree3 (leafOk : Box3 → Bool) : BoxTree 3 → Box3 → Bool
  | .leaf, b => leafOk b
  | .split ax l r, b =>
      let (b1, b2) := b.splitAxis ax
      checkTree3 leafOk l b1 && checkTree3 leafOk r b2

/-- Self-contained fuel-bounded adaptive 1D bisection checker. -/
def autoCheck1 (leafOk : Box1 → Bool) : Nat → Box1 → Bool
  | 0, b => leafOk b
  | depth + 1, b =>
      if leafOk b then true
      else
        let (b1, b2) := b.split
        autoCheck1 leafOk depth b1 && autoCheck1 leafOk depth b2

/-- Self-contained fuel-bounded adaptive 2D subdivision checker (splits widest axis). -/
def autoCheck2 (leafOk : Box2 → Bool) : Nat → Box2 → Bool
  | 0, b => leafOk b
  | depth + 1, b =>
      if leafOk b then true
      else
        let wx := b.x.hi - b.x.lo
        let wy := b.y.hi - b.y.lo
        let ax : Fin 2 := if wx ≥ wy then ⟨0, by decide⟩ else ⟨1, by decide⟩
        let (b1, b2) := b.splitAxis ax
        autoCheck2 leafOk depth b1 && autoCheck2 leafOk depth b2

/-- Self-contained fuel-bounded adaptive 3D subdivision checker (splits widest axis). -/
def autoCheck3 (leafOk : Box3 → Bool) : Nat → Box3 → Bool
  | 0, b => leafOk b
  | depth + 1, b =>
      if leafOk b then true
      else
        let wx := b.x.hi - b.x.lo
        let wy := b.y.hi - b.y.lo
        let wz := b.z.hi - b.z.lo
        let ax : Fin 3 :=
          if wx ≥ wy && wx ≥ wz then ⟨0, by decide⟩
          else if wy ≥ wz then ⟨1, by decide⟩
          else ⟨2, by decide⟩
        let (b1, b2) := b.splitAxis ax
        autoCheck3 leafOk depth b1 && autoCheck3 leafOk depth b2

/-- Computable centered-form MVT upper bound on a 1D box. -/
def mvtUpper1 (vm : FixedIv) (gx : FixedIv) (b : Box1) : Int :=
  let rad := FixedIv.mul (FixedIv.point gx.absMax) (FixedIv.point b.x.halfWidth)
  (FixedIv.add vm rad).hi

/-- Computable centered-form MVT upper bound on a 2D box. -/
def mvtUpper2 (vm : FixedIv) (gx gy : FixedIv) (b : Box2) : Int :=
  let rx := FixedIv.mul (FixedIv.point gx.absMax) (FixedIv.point b.x.halfWidth)
  let ry := FixedIv.mul (FixedIv.point gy.absMax) (FixedIv.point b.y.halfWidth)
  (FixedIv.add vm (FixedIv.add rx ry)).hi

/-- Computable centered-form MVT upper bound on a 3D box. -/
def mvtUpper3 (vm : FixedIv) (gx gy gz : FixedIv) (b : Box3) : Int :=
  let rx := FixedIv.mul (FixedIv.point gx.absMax) (FixedIv.point b.x.halfWidth)
  let ry := FixedIv.mul (FixedIv.point gy.absMax) (FixedIv.point b.y.halfWidth)
  let rz := FixedIv.mul (FixedIv.point gz.absMax) (FixedIv.point b.z.halfWidth)
  (FixedIv.add vm (FixedIv.add rx (FixedIv.add ry rz))).hi

/-- Computable outward upper bound on `max_{ρ ∈ [0, 1]} (a ρ² + b ρ)` given
`FixedIv` enclosures `aIv, bIv`. -/
def quadMax01UpperIv (aIv bIv : FixedIv) : Int :=
  let v0 : Int := 0
  let v1 : Int := (FixedIv.add aIv bIv).hi
  let base := max v0 v1
  let needInt := aIv.lo < 0 && 0 < bIv.hi && (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0
  if !needInt then
    base
  else
    let algCap := min (-aIv.lo) (cdivPos bIv.hi 2)
    let intHi :=
      if aIv.hi < 0 then
        match FixedIv.div (FixedIv.sq bIv) (FixedIv.scaleInt (-4) aIv) with
        | some q => min algCap q.hi
        | none => algCap
      else
        algCap
    max base intHi

/-- Computable Eq. (8) single-interval check: certifies `A * d + B0 ≤ sin²(d / 2)`
and `c ≤ sin²(d / 2)` on `[x0, x1]`. -/
def checkEq8Slice (aIv b0Iv cIv : FixedIv) (seg : Box1) : Bool :=
  if seg.x.hi < seg.x.lo then true
  else
    let halfSeg := FixedIv.divPosInt seg.x 2
    let sHalf := FixedIv.sin halfSeg
    let s2Lo := (FixedIv.sq sHalf).lo
    if s2Lo < cIv.hi then false
    else
      let xm := seg.x.midpoint
      let hw := seg.x.halfWidth
      let cm := FixedIv.cosPtRaw xm
      let sm := FixedIv.sinPtRaw xm
      let fm := FixedIv.divPosInt (FixedIv.sub FixedIv.one cm) 2
      let slope := FixedIv.divPosInt sm 2
      let h2over4 := FixedIv.divPosInt (FixedIv.sq (FixedIv.point hw)) 4
      let dx0 := FixedIv.point (seg.x.lo - xm)
      let dx1 := FixedIv.point (seg.x.hi - xm)
      let lhs0 := FixedIv.add (FixedIv.mul aIv (FixedIv.point seg.x.lo)) b0Iv
      let lhs1 := FixedIv.add (FixedIv.mul aIv (FixedIv.point seg.x.hi)) b0Iv
      let rhs0 := FixedIv.sub (FixedIv.add fm (FixedIv.mul slope dx0)) h2over4
      let rhs1 := FixedIv.sub (FixedIv.add fm (FixedIv.mul slope dx1)) h2over4
      lhs0.hi ≤ rhs0.lo && lhs1.hi ≤ rhs1.lo

/-- Fuel-bounded adaptive Eq. (8) interval checker on `[dlo, dhi]`. -/
def checkEq8Interval (aIv b0Iv cIv : FixedIv) (depth : Nat) (seg : Box1) : Bool :=
  autoCheck1 (checkEq8Slice aIv b0Iv cIv) depth seg

/-! ### Real Semantics: Per-Coordinate MVT, Subdivision, Quadratic Elimination, Eq. (8) -/

noncomputable section

/-- Real containment predicates for 1D, 2D, and 3D `FixedIv` boxes. -/
def Box1.Contains (b : Box1) (x : ℝ) : Prop := b.x.Contains x

def Box2.Contains (b : Box2) (x y : ℝ) : Prop := b.x.Contains x ∧ b.y.Contains y

def Box3.Contains (b : Box3) (x y z : ℝ) : Prop :=
  b.x.Contains x ∧ b.y.Contains y ∧ b.z.Contains z

/-- Per-coordinate Mean Value Theorem centered-form on an `n`-dimensional box:
`|f p - f m| ≤ ∑ i, M i * |p i - m i|`. Cleanly generalizes
`BoxCoordinateMeanValue.abs_sub_le` to individual coordinate bounds `M i`. -/
theorem abs_sub_le_sum {n : ℕ} {lo hi : Fin n → ℝ}
    (f : (Fin n → ℝ) → ℝ) (d : Fin n → (Fin n → ℝ) → ℝ)
    (M : Fin n → ℝ)
    (hd : ∀ x, InBox lo hi x → ∀ i, HasDerivAt
      (fun t => f (Function.update x i t)) (d i x) (x i))
    (hb : ∀ x, InBox lo hi x → ∀ i, |d i x| ≤ M i)
    {p m : Fin n → ℝ} (hp : InBox lo hi p) (hm : InBox lo hi m) :
    |f p - f m| ≤ ∑ i : Fin n, M i * |p i - m i| := by
  classical
  let walk (k : ℕ) (i : Fin n) := if i.val < k then m i else p i
  have hwalk (k : ℕ) : InBox lo hi (walk k) := by
    intro i
    by_cases h : i.val < k
    · simpa [walk, h] using hm i
    · simpa [walk, h] using hp i
  have hstep (k : ℕ) (hk : k < n) :
      |f (walk k) - f (walk (k + 1))| ≤ M ⟨k, hk⟩ * |p ⟨k, hk⟩ - m ⟨k, hk⟩| := by
    let i : Fin n := ⟨k, hk⟩
    have hat : walk k i = p i := by simp [walk, i]
    have hup : Function.update (walk k) i (m i) = walk (k + 1) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [walk, i]
      · have hne : j.val ≠ k := fun he => hj (Fin.ext he)
        have hlt : (j.val < k + 1) = (j.val < k) := by
          apply propext
          omega
        simp [Function.update_of_ne hj, walk, hlt]
    have hu (t : ℝ) (ht : t ∈ Set.Icc (lo i) (hi i)) :
        InBox lo hi (Function.update (walk k) i t) := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa using ht
      · simpa [Function.update_of_ne hj] using hwalk k j
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => f (Function.update (walk k) i t))
      (f' := fun t => d i (Function.update (walk k) i t))
      (fun t ht => by
        have h := hd _ (hu t ht) i
        have h' : HasDerivAt (fun u => f (Function.update (walk k) i u))
            (d i (Function.update (walk k) i t)) t := by
          simpa only [Function.update_self, Function.update_idem] using h
        exact h'.hasDerivWithinAt)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hb _ (hu t ht) i)
      (convex_Icc (lo i) (hi i)) (hm i) (hp i)
    have hself : Function.update (walk k) i (p i) = walk k := by
      rw [← hat, Function.update_eq_self]
    simpa only [Real.norm_eq_abs, hself, hup] using hmv
  have hsum (k : ℕ) (hk : k ≤ n) :
      |f (walk 0) - f (walk k)| ≤
        ∑ j ∈ Finset.univ.filter (fun i : Fin n => i.val < k), M j * |p j - m j| := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev := ih (by omega)
      have hnext := hstep k (by omega)
      have htri := _root_.abs_sub_le (f (walk 0)) (f (walk k)) (f (walk (k + 1)))
      let ik : Fin n := ⟨k, by omega⟩
      have hfilt : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
          insert ik (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ik]
        constructor
        · intro hj
          by_cases hjk : j.val = k
          · left; exact Fin.ext hjk
          · right; omega
        · rintro (rfl | hj)
          · simp
          · omega
      have hnotmem : ik ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by
        simp [ik]
      rw [hfilt, Finset.sum_insert hnotmem]
      linarith
  have h0 : walk 0 = p := by funext i; simp [walk]
  have hn : walk n = m := by funext i; simp [walk, i.isLt]
  have huniv : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  simpa only [h0, hn, huniv] using hsum n le_rfl

/-- 1D MVT centered-form bound on a `Box1`. -/
theorem box1_mvt_abs_sub_le {b : Box1} (f f' : ℝ → ℝ) {Mx : ℝ}
    (hd : ∀ x, b.Contains x → HasDerivAt f (f' x) x)
    (hb : ∀ x, b.Contains x → |f' x| ≤ Mx)
    {x m : ℝ} (hx : b.Contains x) (hm : b.Contains m) :
    |f x - f m| ≤ Mx * |x - m| := by
  let lo : Fin 1 → ℝ := fun _ => (b.x.lo : ℝ) / (S : ℝ)
  let hi : Fin 1 → ℝ := fun _ => (b.x.hi : ℝ) / (S : ℝ)
  let F : (Fin 1 → ℝ) → ℝ := fun v => f (v 0)
  let D : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ v => f' (v 0)
  have hbox : ∀ v : Fin 1 → ℝ, InBox lo hi v ↔ b.Contains (v 0) := by
    intro v
    constructor
    · intro hv; exact hv 0
    · intro hv i; rw [Fin.eq_zero i]; exact hv
  have h := abs_sub_le_sum (lo := lo) (hi := hi) F D (fun _ => Mx)
    (fun v hv i => by
      rw [Fin.eq_zero i]
      have heq : (fun t => F (Function.update v 0 t)) = f := by
        funext t; simp [F]
      rw [heq]
      exact hd (v 0) ((hbox v).mp hv))
    (fun v hv i => by
      rw [Fin.eq_zero i]
      exact hb (v 0) ((hbox v).mp hv))
    ((hbox (fun _ => x)).mpr hx) ((hbox (fun _ => m)).mpr hm)
  simpa [F, Fin.sum_univ_one] using h

/-- 2D MVT centered-form bound on a `Box2`. -/
theorem box2_mvt_abs_sub_le {b : Box2} (f fx fy : ℝ → ℝ → ℝ) {Mx My : ℝ}
    (hdx : ∀ x y, b.Contains x y → HasDerivAt (fun t => f t y) (fx x y) x)
    (hdy : ∀ x y, b.Contains x y → HasDerivAt (fun t => f x t) (fy x y) y)
    (hbx : ∀ x y, b.Contains x y → |fx x y| ≤ Mx)
    (hby : ∀ x y, b.Contains x y → |fy x y| ≤ My)
    {x y mx my : ℝ} (hp : b.Contains x y) (hm : b.Contains mx my) :
    |f x y - f mx my| ≤ Mx * |x - mx| + My * |y - my| := by
  let lo : Fin 2 → ℝ := fun i =>
    if i.val = 0 then (b.x.lo : ℝ) / (S : ℝ) else (b.y.lo : ℝ) / (S : ℝ)
  let hi : Fin 2 → ℝ := fun i =>
    if i.val = 0 then (b.x.hi : ℝ) / (S : ℝ) else (b.y.hi : ℝ) / (S : ℝ)
  let F : (Fin 2 → ℝ) → ℝ := fun v => f (v 0) (v 1)
  let D : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i v =>
    if i.val = 0 then fx (v 0) (v 1) else fy (v 0) (v 1)
  let M : Fin 2 → ℝ := fun i => if i.val = 0 then Mx else My
  have hbox : ∀ v : Fin 2 → ℝ, InBox lo hi v ↔ b.Contains (v 0) (v 1) := by
    intro v
    constructor
    · intro hv; exact ⟨hv 0, hv 1⟩
    · intro hv i; fin_cases i
      · exact hv.1
      · exact hv.2
  let p : Fin 2 → ℝ := fun i => if i.val = 0 then x else y
  let m : Fin 2 → ℝ := fun i => if i.val = 0 then mx else my
  have h := abs_sub_le_sum (lo := lo) (hi := hi) F D M
    (fun v hv i => by
      have hv' := (hbox v).mp hv
      fin_cases i
      · dsimp [D]
        have heq : (fun t => F (Function.update v 0 t)) = (fun t => f t (v 1)) := by
          funext t; simp [F]
        change HasDerivAt (fun t => F (Function.update v 0 t)) (fx (v 0) (v 1)) (v 0)
        rw [heq]; exact hdx (v 0) (v 1) hv'
      · dsimp [D]
        have heq : (fun t => F (Function.update v 1 t)) = (fun t => f (v 0) t) := by
          funext t; simp [F]
        change HasDerivAt (fun t => F (Function.update v 1 t)) (fy (v 0) (v 1)) (v 1)
        rw [heq]; exact hdy (v 0) (v 1) hv')
    (fun v hv i => by
      have hv' := (hbox v).mp hv
      fin_cases i
      · exact hbx (v 0) (v 1) hv'
      · exact hby (v 0) (v 1) hv')
    ((hbox p).mpr hp) ((hbox m).mpr hm)
  simpa [F, M, p, m, Fin.sum_univ_two] using h

/-- 3D MVT centered-form bound on a `Box3`. -/
theorem box3_mvt_abs_sub_le {b : Box3} (f fx fy fz : ℝ → ℝ → ℝ → ℝ) {Mx My Mz : ℝ}
    (hdx : ∀ x y z, b.Contains x y z → HasDerivAt (fun t => f t y z) (fx x y z) x)
    (hdy : ∀ x y z, b.Contains x y z → HasDerivAt (fun t => f x t z) (fy x y z) y)
    (hdz : ∀ x y z, b.Contains x y z → HasDerivAt (fun t => f x y t) (fz x y z) z)
    (hbx : ∀ x y z, b.Contains x y z → |fx x y z| ≤ Mx)
    (hby : ∀ x y z, b.Contains x y z → |fy x y z| ≤ My)
    (hbz : ∀ x y z, b.Contains x y z → |fz x y z| ≤ Mz)
    {x y z mx my mz : ℝ} (hp : b.Contains x y z) (hm : b.Contains mx my mz) :
    |f x y z - f mx my mz| ≤ Mx * |x - mx| + My * |y - my| + Mz * |z - mz| := by
  let lo : Fin 3 → ℝ := fun i =>
    if i.val = 0 then (b.x.lo : ℝ) / (S : ℝ)
    else if i.val = 1 then (b.y.lo : ℝ) / (S : ℝ)
    else (b.z.lo : ℝ) / (S : ℝ)
  let hi : Fin 3 → ℝ := fun i =>
    if i.val = 0 then (b.x.hi : ℝ) / (S : ℝ)
    else if i.val = 1 then (b.y.hi : ℝ) / (S : ℝ)
    else (b.z.hi : ℝ) / (S : ℝ)
  let F : (Fin 3 → ℝ) → ℝ := fun v => f (v 0) (v 1) (v 2)
  let D : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i v =>
    if i.val = 0 then fx (v 0) (v 1) (v 2)
    else if i.val = 1 then fy (v 0) (v 1) (v 2)
    else fz (v 0) (v 1) (v 2)
  let M : Fin 3 → ℝ := fun i =>
    if i.val = 0 then Mx else if i.val = 1 then My else Mz
  have hbox : ∀ v : Fin 3 → ℝ, InBox lo hi v ↔ b.Contains (v 0) (v 1) (v 2) := by
    intro v
    constructor
    · intro hv; exact ⟨hv 0, hv 1, hv 2⟩
    · intro hv i; fin_cases i
      · exact hv.1
      · exact hv.2.1
      · exact hv.2.2
  let p : Fin 3 → ℝ := fun i => if i.val = 0 then x else if i.val = 1 then y else z
  let m : Fin 3 → ℝ := fun i => if i.val = 0 then mx else if i.val = 1 then my else mz
  have h := abs_sub_le_sum (lo := lo) (hi := hi) F D M
    (fun v hv i => by
      have hv' := (hbox v).mp hv
      fin_cases i
      · dsimp [D]
        have heq : (fun t => F (Function.update v 0 t)) = (fun t => f t (v 1) (v 2)) := by
          funext t; simp [F]
        change HasDerivAt (fun t => F (Function.update v 0 t)) (fx (v 0) (v 1) (v 2)) (v 0)
        rw [heq]; exact hdx (v 0) (v 1) (v 2) hv'
      · dsimp [D]
        have heq : (fun t => F (Function.update v 1 t)) = (fun t => f (v 0) t (v 2)) := by
          funext t; simp [F]
        change HasDerivAt (fun t => F (Function.update v 1 t)) (fy (v 0) (v 1) (v 2)) (v 1)
        rw [heq]; exact hdy (v 0) (v 1) (v 2) hv'
      · dsimp [D]
        have heq : (fun t => F (Function.update v 2 t)) = (fun t => f (v 0) (v 1) t) := by
          funext t; simp [F]
        change HasDerivAt (fun t => F (Function.update v 2 t)) (fz (v 0) (v 1) (v 2)) (v 2)
        rw [heq]; exact hdz (v 0) (v 1) (v 2) hv')
    (fun v hv i => by
      have hv' := (hbox v).mp hv
      fin_cases i
      · exact hbx (v 0) (v 1) (v 2) hv'
      · exact hby (v 0) (v 1) (v 2) hv'
      · exact hbz (v 0) (v 1) (v 2) hv')
    ((hbox p).mpr hp) ((hbox m).mpr hm)
  simpa [F, M, p, m, Fin.sum_univ_three] using h

/-- Soundness of the computable 1D MVT centered-form upper bound. -/
theorem mvtUpper1_sound {b : Box1} {f f' : ℝ → ℝ} {vm gx : FixedIv}
    (hvm : vm.Contains (f ((b.x.midpoint : ℝ) / (S : ℝ))))
    (hdx : ∀ x, b.Contains x → HasDerivAt f (f' x) x)
    (hgx : ∀ x, b.Contains x → gx.Contains (f' x))
    {x : ℝ} (hx : b.Contains x) :
    f x ≤ (mvtUpper1 vm gx b : ℝ) / (S : ℝ) := by
  have hord : b.x.lo ≤ b.x.hi := by
    have : (b.x.lo : ℝ) ≤ (b.x.hi : ℝ) := by
      have h1 := (contains_iff_mul b.x x).mp hx
      linarith
    exact_mod_cast this
  have hm : b.Contains ((b.x.midpoint : ℝ) / (S : ℝ)) := midpoint_contains hord
  have hmv := box1_mvt_abs_sub_le f f' hdx (fun u hu => absMax_sound (hgx u hu)) hx hm
  have hrad := mul_contains (point_contains gx.absMax) (point_contains b.x.halfWidth)
  have htot := add_contains hvm hrad
  have hdx' := abs_sub_midpoint_le hx
  have hmul : (gx.absMax : ℝ) / (S : ℝ) * |x - (b.x.midpoint : ℝ) / (S : ℝ)| ≤
      (gx.absMax : ℝ) / (S : ℝ) * ((b.x.halfWidth : ℝ) / (S : ℝ)) :=
    mul_le_mul_of_nonneg_left hdx' (absMax_nonneg gx)
  have habs := (abs_le.mp hmv).2
  exact (by linarith : f x ≤ f ((b.x.midpoint : ℝ) / (S : ℝ)) +
    (gx.absMax : ℝ) / (S : ℝ) * ((b.x.halfWidth : ℝ) / (S : ℝ))).trans htot.2

/-- Soundness of the computable 2D MVT centered-form upper bound. -/
theorem mvtUpper2_sound {b : Box2} {f fx fy : ℝ → ℝ → ℝ} {vm gx gy : FixedIv}
    (hvm : vm.Contains (f ((b.x.midpoint : ℝ) / (S : ℝ)) ((b.y.midpoint : ℝ) / (S : ℝ))))
    (hdx : ∀ x y, b.Contains x y → HasDerivAt (fun t => f t y) (fx x y) x)
    (hdy : ∀ x y, b.Contains x y → HasDerivAt (fun t => f x t) (fy x y) y)
    (hgx : ∀ x y, b.Contains x y → gx.Contains (fx x y))
    (hgy : ∀ x y, b.Contains x y → gy.Contains (fy x y))
    {x y : ℝ} (hp : b.Contains x y) :
    f x y ≤ (mvtUpper2 vm gx gy b : ℝ) / (S : ℝ) := by
  have hox : b.x.lo ≤ b.x.hi := by
    have h1 := (contains_iff_mul b.x x).mp hp.1
    exact_mod_cast (by linarith : (b.x.lo : ℝ) ≤ b.x.hi)
  have hoy : b.y.lo ≤ b.y.hi := by
    have h1 := (contains_iff_mul b.y y).mp hp.2
    exact_mod_cast (by linarith : (b.y.lo : ℝ) ≤ b.y.hi)
  have hm : b.Contains ((b.x.midpoint : ℝ) / (S : ℝ)) ((b.y.midpoint : ℝ) / (S : ℝ)) :=
    ⟨midpoint_contains hox, midpoint_contains hoy⟩
  have hmv := box2_mvt_abs_sub_le f fx fy hdx hdy
    (fun u v huv => absMax_sound (hgx u v huv))
    (fun u v huv => absMax_sound (hgy u v huv)) hp hm
  have hrx := mul_contains (point_contains gx.absMax) (point_contains b.x.halfWidth)
  have hry := mul_contains (point_contains gy.absMax) (point_contains b.y.halfWidth)
  have htot := add_contains hvm (add_contains hrx hry)
  have hmx := mul_le_mul_of_nonneg_left (abs_sub_midpoint_le hp.1) (absMax_nonneg gx)
  have hmy := mul_le_mul_of_nonneg_left (abs_sub_midpoint_le hp.2) (absMax_nonneg gy)
  have habs := (abs_le.mp hmv).2
  have hle : f x y ≤ f ((b.x.midpoint : ℝ) / (S : ℝ)) ((b.y.midpoint : ℝ) / (S : ℝ)) +
      ((gx.absMax : ℝ) / (S : ℝ) * ((b.x.halfWidth : ℝ) / (S : ℝ)) +
        (gy.absMax : ℝ) / (S : ℝ) * ((b.y.halfWidth : ℝ) / (S : ℝ))) := by linarith
  exact hle.trans htot.2

/-- Soundness of the computable 3D MVT centered-form upper bound. -/
theorem mvtUpper3_sound {b : Box3} {f fx fy fz : ℝ → ℝ → ℝ → ℝ} {vm gx gy gz : FixedIv}
    (hvm : vm.Contains (f ((b.x.midpoint : ℝ) / (S : ℝ))
      ((b.y.midpoint : ℝ) / (S : ℝ)) ((b.z.midpoint : ℝ) / (S : ℝ))))
    (hdx : ∀ x y z, b.Contains x y z → HasDerivAt (fun t => f t y z) (fx x y z) x)
    (hdy : ∀ x y z, b.Contains x y z → HasDerivAt (fun t => f x t z) (fy x y z) y)
    (hdz : ∀ x y z, b.Contains x y z → HasDerivAt (fun t => f x y t) (fz x y z) z)
    (hgx : ∀ x y z, b.Contains x y z → gx.Contains (fx x y z))
    (hgy : ∀ x y z, b.Contains x y z → gy.Contains (fy x y z))
    (hgz : ∀ x y z, b.Contains x y z → gz.Contains (fz x y z))
    {x y z : ℝ} (hp : b.Contains x y z) :
    f x y z ≤ (mvtUpper3 vm gx gy gz b : ℝ) / (S : ℝ) := by
  have hox : b.x.lo ≤ b.x.hi := by
    have h1 := (contains_iff_mul b.x x).mp hp.1
    exact_mod_cast (by linarith : (b.x.lo : ℝ) ≤ b.x.hi)
  have hoy : b.y.lo ≤ b.y.hi := by
    have h1 := (contains_iff_mul b.y y).mp hp.2.1
    exact_mod_cast (by linarith : (b.y.lo : ℝ) ≤ b.y.hi)
  have hoz : b.z.lo ≤ b.z.hi := by
    have h1 := (contains_iff_mul b.z z).mp hp.2.2
    exact_mod_cast (by linarith : (b.z.lo : ℝ) ≤ b.z.hi)
  have hm : b.Contains ((b.x.midpoint : ℝ) / (S : ℝ))
      ((b.y.midpoint : ℝ) / (S : ℝ)) ((b.z.midpoint : ℝ) / (S : ℝ)) :=
    ⟨midpoint_contains hox, midpoint_contains hoy, midpoint_contains hoz⟩
  have hmv := box3_mvt_abs_sub_le f fx fy fz hdx hdy hdz
    (fun u v w h => absMax_sound (hgx u v w h))
    (fun u v w h => absMax_sound (hgy u v w h))
    (fun u v w h => absMax_sound (hgz u v w h)) hp hm
  have hrx := mul_contains (point_contains gx.absMax) (point_contains b.x.halfWidth)
  have hry := mul_contains (point_contains gy.absMax) (point_contains b.y.halfWidth)
  have hrz := mul_contains (point_contains gz.absMax) (point_contains b.z.halfWidth)
  have htot := add_contains hvm (add_contains hrx (add_contains hry hrz))
  have hmx := mul_le_mul_of_nonneg_left (abs_sub_midpoint_le hp.1) (absMax_nonneg gx)
  have hmy := mul_le_mul_of_nonneg_left (abs_sub_midpoint_le hp.2.1) (absMax_nonneg gy)
  have hmz := mul_le_mul_of_nonneg_left (abs_sub_midpoint_le hp.2.2) (absMax_nonneg gz)
  have habs := (abs_le.mp hmv).2
  have hle : f x y z ≤ f ((b.x.midpoint : ℝ) / (S : ℝ))
      ((b.y.midpoint : ℝ) / (S : ℝ)) ((b.z.midpoint : ℝ) / (S : ℝ)) +
      ((gx.absMax : ℝ) / (S : ℝ) * ((b.x.halfWidth : ℝ) / (S : ℝ)) +
        ((gy.absMax : ℝ) / (S : ℝ) * ((b.y.halfWidth : ℝ) / (S : ℝ)) +
          (gz.absMax : ℝ) / (S : ℝ) * ((b.z.halfWidth : ℝ) / (S : ℝ)))) := by linarith
  exact hle.trans htot.2

/-! ### Subdivision Completeness (`box_split_cover`) -/

theorem box1_split_cover {b : Box1} {x : ℝ} (hx : b.Contains x) :
    (b.split).1.Contains x ∨ (b.split).2.Contains x :=
  FixedIv.split_cover hx

theorem box2_split_cover (ax : Fin 2) {b : Box2} {x y : ℝ} (hp : b.Contains x y) :
    (b.splitAxis ax).1.Contains x y ∨ (b.splitAxis ax).2.Contains x y := by
  fin_cases ax
  · rcases FixedIv.split_cover hp.1 with h | h
    · left; exact ⟨h, hp.2⟩
    · right; exact ⟨h, hp.2⟩
  · rcases FixedIv.split_cover hp.2 with h | h
    · left; exact ⟨hp.1, h⟩
    · right; exact ⟨hp.1, h⟩

theorem box3_split_cover (ax : Fin 3) {b : Box3} {x y z : ℝ} (hp : b.Contains x y z) :
    (b.splitAxis ax).1.Contains x y z ∨ (b.splitAxis ax).2.Contains x y z := by
  fin_cases ax
  · rcases FixedIv.split_cover hp.1 with h | h
    · left; exact ⟨h, hp.2.1, hp.2.2⟩
    · right; exact ⟨h, hp.2.1, hp.2.2⟩
  · rcases FixedIv.split_cover hp.2.1 with h | h
    · left; exact ⟨hp.1, h, hp.2.2⟩
    · right; exact ⟨hp.1, h, hp.2.2⟩
  · rcases FixedIv.split_cover hp.2.2 with h | h
    · left; exact ⟨hp.1, hp.2.1, h⟩
    · right; exact ⟨hp.1, hp.2.1, h⟩

theorem checkTree1_sound {leafOk : Box1 → Bool} {P : ℝ → Prop}
    (hleaf : ∀ b, leafOk b = true → ∀ x, b.Contains x → P x) :
    ∀ t b, checkTree1 leafOk t b = true → ∀ x, b.Contains x → P x := by
  intro t
  induction t with
  | leaf =>
    intro b h x hx
    exact hleaf b h x hx
  | split ax l r ihl ihr =>
    intro b h x hx
    dsimp [checkTree1] at h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    rcases box1_split_cover hx with h1 | h2
    · exact ihl _ hl x h1
    · exact ihr _ hr x h2

theorem checkTree2_sound {leafOk : Box2 → Bool} {P : ℝ → ℝ → Prop}
    (hleaf : ∀ b, leafOk b = true → ∀ x y, b.Contains x y → P x y) :
    ∀ t b, checkTree2 leafOk t b = true → ∀ x y, b.Contains x y → P x y := by
  intro t
  induction t with
  | leaf =>
    intro b h x y hxy
    exact hleaf b h x y hxy
  | split ax l r ihl ihr =>
    intro b h x y hxy
    dsimp [checkTree2] at h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    rcases box2_split_cover ax hxy with h1 | h2
    · exact ihl _ hl x y h1
    · exact ihr _ hr x y h2

theorem checkTree3_sound {leafOk : Box3 → Bool} {P : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ b, leafOk b = true → ∀ x y z, b.Contains x y z → P x y z) :
    ∀ t b, checkTree3 leafOk t b = true → ∀ x y z, b.Contains x y z → P x y z := by
  intro t
  induction t with
  | leaf =>
    intro b h x y z hxyz
    exact hleaf b h x y z hxyz
  | split ax l r ihl ihr =>
    intro b h x y z hxyz
    dsimp [checkTree3] at h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    rcases box3_split_cover ax hxyz with h1 | h2
    · exact ihl _ hl x y z h1
    · exact ihr _ hr x y z h2

theorem autoCheck1_sound {leafOk : Box1 → Bool} {P : ℝ → Prop}
    (hleaf : ∀ b, leafOk b = true → ∀ x, b.Contains x → P x) :
    ∀ depth b, autoCheck1 leafOk depth b = true → ∀ x, b.Contains x → P x := by
  intro depth
  induction depth with
  | zero =>
    intro b h x hx
    exact hleaf b h x hx
  | succ d ih =>
    intro b h x hx
    dsimp [autoCheck1] at h
    by_cases hl : leafOk b = true
    · exact hleaf b hl x hx
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      rcases box1_split_cover hx with h1 | h2
      · exact ih _ h.1 x h1
      · exact ih _ h.2 x h2

theorem autoCheck2_sound {leafOk : Box2 → Bool} {P : ℝ → ℝ → Prop}
    (hleaf : ∀ b, leafOk b = true → ∀ x y, b.Contains x y → P x y) :
    ∀ depth b, autoCheck2 leafOk depth b = true → ∀ x y, b.Contains x y → P x y := by
  intro depth
  induction depth with
  | zero =>
    intro b h x y hxy
    exact hleaf b h x y hxy
  | succ d ih =>
    intro b h x y hxy
    dsimp [autoCheck2] at h
    by_cases hl : leafOk b = true
    · exact hleaf b hl x y hxy
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      let ax : Fin 2 := if b.x.hi - b.x.lo ≥ b.y.hi - b.y.lo then ⟨0, by decide⟩ else ⟨1, by decide⟩
      rcases box2_split_cover ax hxy with h1 | h2
      · exact ih _ h.1 x y h1
      · exact ih _ h.2 x y h2

theorem autoCheck3_sound {leafOk : Box3 → Bool} {P : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ b, leafOk b = true → ∀ x y z, b.Contains x y z → P x y z) :
    ∀ depth b, autoCheck3 leafOk depth b = true → ∀ x y z, b.Contains x y z → P x y z := by
  intro depth
  induction depth with
  | zero =>
    intro b h x y z hxyz
    exact hleaf b h x y z hxyz
  | succ d ih =>
    intro b h x y z hxyz
    dsimp only [autoCheck3] at h
    by_cases hl : leafOk b = true
    · exact hleaf b hl x y z hxyz
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1', h2'⟩ := Bool.and_eq_true_iff.mp h
      set ax : Fin 3 :=
        if b.x.hi - b.x.lo ≥ b.y.hi - b.y.lo && b.x.hi - b.x.lo ≥ b.z.hi - b.z.lo then ⟨0, by decide⟩
        else if b.y.hi - b.y.lo ≥ b.z.hi - b.z.lo then ⟨1, by decide⟩
        else ⟨2, by decide⟩
      rcases box3_split_cover ax hxyz with h1 | h2
      · exact ih _ h1' x y z h1
      · exact ih _ h2' x y z h2

/-! ### Exact Quadratic Elimination on `ρ ∈ [0, 1]` -/

/-- Exact maximum of `ρ ↦ a ρ² + b ρ` over `ρ ∈ [0, 1]`. -/
def quadMax01 (a b : ℝ) : ℝ :=
  max 0 (max (a + b) (if a < 0 ∧ 0 ≤ b ∧ b + 2 * a ≤ 0 then -(b ^ 2) / (4 * a) else 0))

/-- Exact real quadratic upper bound on `ρ ∈ [0, 1]`. -/
theorem quad_le_quadMax01 {a b ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    a * ρ ^ 2 + b * ρ ≤ quadMax01 a b := by
  unfold quadMax01
  by_cases ha : 0 ≤ a
  · have h1 : a * ρ ^ 2 + b * ρ ≤ ρ * (a + b) := by
      have : 0 ≤ a * ρ * (1 - ρ) := by positivity
      nlinarith
    have h2 : ρ * (a + b) ≤ max 0 (a + b) := by
      by_cases hab : 0 ≤ a + b
      · exact (mul_le_of_le_one_left hab hρ1).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hρ0 (le_of_not_ge hab)).trans (le_max_left _ _)
    have h3 : max 0 (a + b) ≤ max 0 (max (a + b)
        (if a < 0 ∧ 0 ≤ b ∧ b + 2 * a ≤ 0 then -(b ^ 2) / (4 * a) else 0)) :=
      max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    exact h1.trans (h2.trans h3)
  · have ha_neg : a < 0 := lt_of_not_ge ha
    by_cases hb0 : b < 0
    · have hle0 : a * ρ ^ 2 + b * ρ ≤ 0 := by nlinarith [sq_nonneg ρ]
      exact hle0.trans (le_max_left _ _)
    · have hb_nn : 0 ≤ b := le_of_not_gt hb0
      by_cases hba : b + 2 * a ≤ 0
      · have hcond : a < 0 ∧ 0 ≤ b ∧ b + 2 * a ≤ 0 := ⟨ha_neg, hb_nn, hba⟩
        simp only [hcond]
        have hcomp : a * ρ ^ 2 + b * ρ ≤ -(b ^ 2) / (4 * a) := by
          have ha_ne : a ≠ 0 := ha_neg.ne
          have hid : -(b ^ 2) / (4 * a) - (a * ρ ^ 2 + b * ρ) =
              (-a) * (ρ + b / (2 * a)) ^ 2 := by
            field_simp [ha_ne]
            ring
          have hnn : 0 ≤ (-a) * (ρ + b / (2 * a)) ^ 2 :=
            mul_nonneg (by linarith) (sq_nonneg _)
          linarith
        exact hcomp.trans ((le_max_right _ _).trans (le_max_right _ _))
      · have hgt : 0 < b + 2 * a := lt_of_not_ge hba
        have hle1 : a * ρ ^ 2 + b * ρ ≤ a + b := by
          have hfac : (a + b) - (a * ρ ^ 2 + b * ρ) = (1 - ρ) * (a * ρ + a + b) := by ring
          have h1 : 0 ≤ 1 - ρ := by linarith
          have h2 : 0 ≤ a * ρ + a + b := by nlinarith
          nlinarith [mul_nonneg h1 h2]
        exact hle1.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- Algebraic upper bounds on the interior vertex `-(b²)/(4a)` when `a < 0`,
`0 ≤ b`, and `b + 2a ≤ 0` (useful when an interval `a_iv` straddles `0`). -/
theorem quad_vertex_le_bounds {a b : ℝ} (ha : a < 0) (hb : 0 ≤ b) (hba : b + 2 * a ≤ 0) :
    -(b ^ 2) / (4 * a) ≤ -a ∧ -(b ^ 2) / (4 * a) ≤ b / 2 := by
  have h4a : 4 * a < 0 := by linarith
  constructor
  · rw [div_le_iff_of_neg h4a]
    nlinarith
  · rw [div_le_iff_of_neg h4a]
    nlinarith

/-- Soundness of the computable `FixedIv` quadratic elimination upper bound. -/
theorem quadMax01UpperIv_sound {aIv bIv : FixedIv} {a b ρ : ℝ}
    (ha : aIv.Contains a) (hb : bIv.Contains b) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    a * ρ ^ 2 + b * ρ ≤ (quadMax01UpperIv aIv bIv : ℝ) / (S : ℝ) := by
  have hq := quad_le_quadMax01 (a := a) (b := b) hρ0 hρ1
  refine hq.trans ?_
  unfold quadMax01 quadMax01UpperIv
  set v1 := (FixedIv.add aIv bIv).hi
  set base := max (0 : Int) v1
  set needInt : Bool := aIv.lo < 0 && 0 < bIv.hi && (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0
  have hv0 : (0 : ℝ) ≤ (base : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast le_max_left (0 : Int) v1) S_pos_real.le
  have hv1 : a + b ≤ (base : ℝ) / (S : ℝ) :=
    (add_contains ha hb).2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0 : Int) v1) S_pos_real.le)
  have hbase_le : ∀ z : Int, (base : ℝ) / (S : ℝ) ≤ ((max base z : Int) : ℝ) / (S : ℝ) := fun z =>
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_left base z) S_pos_real.le
  have hret_ge_base : (base : ℝ) / (S : ℝ) ≤
      ((if !needInt then base
        else max base (if aIv.hi < 0 then
          match FixedIv.div (FixedIv.sq bIv) (FixedIv.scaleInt (-4) aIv) with
          | some q => min (min (-aIv.lo) (cdivPos bIv.hi 2)) q.hi
          | none => min (-aIv.lo) (cdivPos bIv.hi 2)
        else min (-aIv.lo) (cdivPos bIv.hi 2)) : Int) : ℝ) / (S : ℝ) := by
    by_cases hn : needInt = true
    · simp only [hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hbase_le _
    · simp only [hn, Bool.not_false, ↓reduceIte]
      exact le_rfl
  by_cases hcond : a < 0 ∧ 0 ≤ b ∧ b + 2 * a ≤ 0
  · simp only [hcond]
    refine max_le (hv0.trans hret_ge_base) (max_le (hv1.trans hret_ge_base) ?_)
    by_cases hdeg : b = 0 ∨ b + 2 * a = 0
    · rcases hdeg with rfl | hba0
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div]
        exact hv0.trans hret_ge_base
      · have hval : -(b ^ 2) / (4 * a) = a + b := by
          have hb_eq : b = -2 * a := by linarith
          have ha_ne : a ≠ 0 := hcond.1.ne
          rw [hb_eq]; field_simp [ha_ne]; ring
        rw [hval]
        exact hv1.trans hret_ge_base
    · have hb_pos : 0 < b := lt_of_le_of_ne hcond.2.1 (fun h => hdeg (Or.inl h.symm))
      have hba_neg : b + 2 * a < 0 := lt_of_le_of_ne hcond.2.2 (fun h => hdeg (Or.inr h))
      have halo_neg : aIv.lo < 0 := by
        have h1 : (aIv.lo : ℝ) / (S : ℝ) < 0 := lt_of_le_of_lt ha.1 hcond.1
        have h2 : (aIv.lo : ℝ) < 0 := by rw [div_lt_iff₀ S_pos_real] at h1; linarith
        exact_mod_cast h2
      have hbhi_pos : 0 < bIv.hi := by
        have h1 : 0 < (bIv.hi : ℝ) / (S : ℝ) := lt_of_lt_of_le hb_pos hb.2
        have h2 : (0 : ℝ) < (bIv.hi : ℝ) := by rw [lt_div_iff₀ S_pos_real] at h1; linarith
        exact_mod_cast h2
      have hsum_iv := add_contains hb (scaleInt_contains 2 ha)
      have hsum_lo : (FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo < 0 := by
        have h1 : ((FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo : ℝ) / (S : ℝ) < 0 := by
          have hcast : ((2 : Int) : ℝ) * a = 2 * a := by norm_num
          rw [hcast] at hsum_iv
          linarith [hsum_iv.1, hba_neg]
        have h2 : ((FixedIv.add bIv (FixedIv.scaleInt 2 aIv)).lo : ℝ) < 0 := by
          rw [div_lt_iff₀ S_pos_real] at h1; linarith
        exact_mod_cast h2
      have hneed : needInt = true := by
        simp [needInt, halo_neg, hbhi_pos, hsum_lo]
      simp only [hneed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hvb := quad_vertex_le_bounds hcond.1 hcond.2.1 hcond.2.2
      have halg1 : -(b ^ 2) / (4 * a) ≤ ((-aIv.lo : Int) : ℝ) / (S : ℝ) := by
        have h1 : -a ≤ -((aIv.lo : ℝ) / (S : ℝ)) := by linarith [ha.1]
        have h2 : -((aIv.lo : ℝ) / (S : ℝ)) = ((-aIv.lo : Int) : ℝ) / (S : ℝ) := by push_cast; ring
        linarith [hvb.1]
      have halg2 : -(b ^ 2) / (4 * a) ≤ (cdivPos bIv.hi 2 : ℝ) / (S : ℝ) := by
        have hc := real_le_cdivPos bIv.hi 2 (by decide)
        have h1 : b / 2 ≤ ((bIv.hi : ℝ) / 2) / (S : ℝ) := by
          have := hb.2
          calc
            b / 2 ≤ ((bIv.hi : ℝ) / (S : ℝ)) / 2 := by linarith
            _ = ((bIv.hi : ℝ) / 2) / (S : ℝ) := by ring
        have h2 : ((bIv.hi : ℝ) / 2) / (S : ℝ) ≤ (cdivPos bIv.hi 2 : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by simpa using hc) S_pos_real.le
        exact hvb.2.trans (h1.trans h2)
      have halg : -(b ^ 2) / (4 * a) ≤
          ((min (-aIv.lo) (cdivPos bIv.hi 2) : Int) : ℝ) / (S : ℝ) := by
        by_cases hcmp : -aIv.lo ≤ cdivPos bIv.hi 2
        · rw [min_eq_left hcmp]; exact halg1
        · rw [min_eq_right (le_of_not_ge hcmp)]; exact halg2
      set algCap := min (-aIv.lo) (cdivPos bIv.hi 2)
      have hint_le : -(b ^ 2) / (4 * a) ≤
          ((if aIv.hi < 0 then
            match FixedIv.div (FixedIv.sq bIv) (FixedIv.scaleInt (-4) aIv) with
            | some q => min algCap q.hi
            | none => algCap
          else algCap : Int) : ℝ) / (S : ℝ) := by
        split_ifs with hahi
        · cases hdiv : FixedIv.div (FixedIv.sq bIv) (FixedIv.scaleInt (-4) aIv) with
          | none => exact halg
          | some q =>
            have hq_iv := (div_contains hdiv (sq_contains hb) (scaleInt_contains (-4) ha)).1
            have hq_eq : b ^ 2 / (((-4 : Int) : ℝ) * a) = -(b ^ 2) / (4 * a) := by
              push_cast; ring
            rw [hq_eq] at hq_iv
            dsimp only
            by_cases hcmp : algCap ≤ q.hi
            · rw [min_eq_left hcmp]; exact halg
            · rw [min_eq_right (le_of_not_ge hcmp)]; exact hq_iv.2
        · exact halg
      exact hint_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right base _) S_pos_real.le)
  · simp only [hcond, ↓reduceIte]
    exact max_le (hv0.trans hret_ge_base) (max_le (hv1.trans hret_ge_base) (hv0.trans hret_ge_base))

/-! ### Eq. (8) Midpoint Bound for `sin²(d / 2)` -/

/-- The Eq. (8) half-angle squared sine function `d ↦ sin²(d / 2)`. -/
def sinHalfSq (d : ℝ) : ℝ := (Real.sin (d / 2)) ^ 2

theorem sinHalfSq_eq (d : ℝ) : sinHalfSq d = (1 - Real.cos d) / 2 := by
  unfold sinHalfSq
  have h := Real.cos_two_mul (d / 2)
  rw [show 2 * (d / 2) = d by ring] at h
  have hsc := Real.sin_sq_add_cos_sq (d / 2)
  linarith

theorem hasDerivAt_sinHalfSq (d : ℝ) :
    HasDerivAt sinHalfSq (Real.sin d / 2) d := by
  have heq : sinHalfSq = fun x => (1 - Real.cos x) / 2 := funext sinHalfSq_eq
  rw [heq]
  have hd := ((hasDerivAt_const d (1 : ℝ)).sub (Real.hasDerivAt_cos d)).div_const 2
  convert hd using 1
  ring

theorem hasDerivAt_sinHalfSq_deriv (d : ℝ) :
    HasDerivAt (fun x => Real.sin x / 2) (Real.cos d / 2) d := by
  exact (Real.hasDerivAt_sin d).div_const 2

/-- Second derivative bound `|(sin²(d / 2))''| ≤ 1 / 2`. -/
theorem abs_sinHalfSq_second_deriv_le (d : ℝ) : |Real.cos d / 2| ≤ 1 / 2 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [Real.abs_cos_le_one d]

/-- Eq. (8) midpoint approximation error, directly reusing
`TrigonometricQuadratic.affine_error`. -/
theorem sinHalfSq_midpoint_error (c z : ℝ) :
    |sinHalfSq (c + z) - ((1 - Real.cos c) / 2 + (Real.sin c / 2) * z)| ≤ z ^ 2 / 4 := by
  rw [sinHalfSq_eq]
  have ha := affine_error c z
  have hid : (1 - Real.cos (c + z)) / 2 - ((1 - Real.cos c) / 2 + Real.sin c / 2 * z) =
      -(Real.cos (c + z) - affine c z) / 2 := by
    unfold affine; ring
  rw [hid, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
  rw [hsq] at ha
  linarith

/-- Eq. (8) affine minorant on a closed interval `[x0, x1]`: if an affine
function `A * d + B0` lies below the midpoint lower-envelope at BOTH endpoints
`x0` and `x1`, then `A * d + B0 ≤ sin²(d / 2)` for ALL `d ∈ [x0, x1]`. -/
theorem sinHalfSq_affine_minorant {A B0 x0 x1 xm h : ℝ}
    (hx01 : x0 ≤ x1) (_hxm : x0 ≤ xm ∧ xm ≤ x1)
    (hh : |x0 - xm| ≤ h ∧ |x1 - xm| ≤ h)
    (he0 : A * x0 + B0 ≤ (1 - Real.cos xm) / 2 + (Real.sin xm / 2) * (x0 - xm) - h ^ 2 / 4)
    (he1 : A * x1 + B0 ≤ (1 - Real.cos xm) / 2 + (Real.sin xm / 2) * (x1 - xm) - h ^ 2 / 4)
    {d : ℝ} (hd0 : x0 ≤ d) (hd1 : d ≤ x1) :
    A * d + B0 ≤ sinHalfSq d := by
  have hdz : |d - xm| ≤ h := by
    have hh1 := abs_le.mp hh.1
    have hh2 := abs_le.mp hh.2
    rw [abs_le]
    constructor <;> linarith
  have hdz_sq : (d - xm) ^ 2 ≤ h ^ 2 := by
    have h1 := abs_le.mp hdz
    have hh0 : 0 ≤ h := (abs_nonneg _).trans hdz
    nlinarith
  have herr := (abs_le.mp (sinHalfSq_midpoint_error xm (d - xm))).1
  have hsum : xm + (d - xm) = d := by ring
  rw [hsum] at herr
  have hlin : A * d + B0 ≤ (1 - Real.cos xm) / 2 + (Real.sin xm / 2) * (d - xm) - h ^ 2 / 4 := by
    by_cases hlen : x0 = x1
    · have hdx : d = x0 := by linarith
      rw [hdx]; exact he0
    · have hpos : 0 < x1 - x0 := sub_pos.mpr (lt_of_le_of_ne hx01 hlen)
      let t : ℝ := (d - x0) / (x1 - x0)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hd_eq : d = (1 - t) * x0 + t * x1 := by
        dsimp [t]; field_simp [hpos.ne']; ring
      have hcomb := add_le_add
        (mul_le_mul_of_nonneg_left he0 (by linarith : 0 ≤ 1 - t))
        (mul_le_mul_of_nonneg_left he1 ht0)
      rw [hd_eq]
      linarith
  linarith

/-- Soundness of the computable Eq. (8) single-slice checker. -/
theorem checkEq8Slice_sound {aIv b0Iv cIv : FixedIv} {A B0 c : ℝ}
    (hA : aIv.Contains A) (hB0 : b0Iv.Contains B0) (hc : cIv.Contains c)
    (seg : Box1) (h : checkEq8Slice aIv b0Iv cIv seg = true)
    {d : ℝ} (hd : seg.Contains d) :
    A * d + B0 ≤ sinHalfSq d ∧ c ≤ sinHalfSq d := by
  unfold checkEq8Slice at h
  have hord : seg.x.lo ≤ seg.x.hi := by
    have h1 := (contains_iff_mul seg.x d).mp hd
    exact_mod_cast (by linarith : (seg.x.lo : ℝ) ≤ seg.x.hi)
  have hnot_bad : ¬ (seg.x.hi < seg.x.lo) := not_lt.mpr hord
  simp only [hnot_bad, ↓reduceIte] at h
  set halfSeg := FixedIv.divPosInt seg.x 2
  set sHalf := FixedIv.sin halfSeg
  set s2 := FixedIv.sq sHalf
  have hs2 : s2.Contains (sinHalfSq d) := by
    unfold sinHalfSq
    exact sq_contains (sin_contains (divPosInt_contains (by decide : (0 : Int) < 2) hd))
  by_cases hcbad : s2.lo < cIv.hi
  · simp [hcbad] at h
  · simp only [hcbad, ↓reduceIte] at h
    have hc_le : c ≤ sinHalfSq d := by
      have h1 : (cIv.hi : ℝ) / (S : ℝ) ≤ (s2.lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_gt hcbad) S_pos_real.le
      exact hc.2.trans (h1.trans hs2.1)
    obtain ⟨h0, h1⟩ :
        (FixedIv.add (FixedIv.mul aIv (FixedIv.point seg.x.lo)) b0Iv).hi ≤
          (FixedIv.sub (FixedIv.add (FixedIv.divPosInt (FixedIv.sub FixedIv.one (FixedIv.cosPtRaw seg.x.midpoint)) 2)
            (FixedIv.mul (FixedIv.divPosInt (FixedIv.sinPtRaw seg.x.midpoint) 2)
              (FixedIv.point (seg.x.lo - seg.x.midpoint))))
            (FixedIv.divPosInt (FixedIv.sq (FixedIv.point seg.x.halfWidth)) 4)).lo ∧
        (FixedIv.add (FixedIv.mul aIv (FixedIv.point seg.x.hi)) b0Iv).hi ≤
          (FixedIv.sub (FixedIv.add (FixedIv.divPosInt (FixedIv.sub FixedIv.one (FixedIv.cosPtRaw seg.x.midpoint)) 2)
            (FixedIv.mul (FixedIv.divPosInt (FixedIv.sinPtRaw seg.x.midpoint) 2)
              (FixedIv.point (seg.x.hi - seg.x.midpoint))))
            (FixedIv.divPosInt (FixedIv.sq (FixedIv.point seg.x.halfWidth)) 4)).lo := by
      simpa [Bool.and_eq_true] using h
    let x0 : ℝ := (seg.x.lo : ℝ) / (S : ℝ)
    let x1 : ℝ := (seg.x.hi : ℝ) / (S : ℝ)
    let xm : ℝ := (seg.x.midpoint : ℝ) / (S : ℝ)
    let hw : ℝ := (seg.x.halfWidth : ℝ) / (S : ℝ)
    have hxm_in := midpoint_contains hord
    have hdx0_eq : ((seg.x.lo - seg.x.midpoint : Int) : ℝ) / (S : ℝ) = x0 - xm := by
      push_cast [x0, xm]; ring
    have hdx1_eq : ((seg.x.hi - seg.x.midpoint : Int) : ℝ) / (S : ℝ) = x1 - xm := by
      push_cast [x1, xm]; ring
    have hfm : (FixedIv.divPosInt (FixedIv.sub FixedIv.one (FixedIv.cosPtRaw seg.x.midpoint)) 2).Contains
        ((1 - Real.cos xm) / 2) :=
      divPosInt_contains (by decide) (sub_contains one_contains (cosPtRaw_contains seg.x.midpoint))
    have hsl : (FixedIv.divPosInt (FixedIv.sinPtRaw seg.x.midpoint) 2).Contains
        (Real.sin xm / 2) :=
      divPosInt_contains (by decide) (sinPtRaw_contains seg.x.midpoint)
    have hh2 : (FixedIv.divPosInt (FixedIv.sq (FixedIv.point seg.x.halfWidth)) 4).Contains
        (hw ^ 2 / 4) :=
      divPosInt_contains (by decide) (sq_contains (point_contains seg.x.halfWidth))
    have hr0 := sub_contains (add_contains hfm (mul_contains hsl (hdx0_eq ▸ point_contains _))) hh2
    have hr1 := sub_contains (add_contains hfm (mul_contains hsl (hdx1_eq ▸ point_contains _))) hh2
    have hl0 := add_contains (mul_contains hA (point_contains seg.x.lo)) hB0
    have hl1 := add_contains (mul_contains hA (point_contains seg.x.hi)) hB0
    have he0 : A * x0 + B0 ≤ (1 - Real.cos xm) / 2 + Real.sin xm / 2 * (x0 - xm) - hw ^ 2 / 4 :=
      hl0.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast h0) S_pos_real.le).trans hr0.1)
    have he1 : A * x1 + B0 ≤ (1 - Real.cos xm) / 2 + Real.sin xm / 2 * (x1 - xm) - hw ^ 2 / 4 :=
      hl1.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast h1) S_pos_real.le).trans hr1.1)
    have hhw0 : |x0 - xm| ≤ hw := abs_sub_midpoint_le (a := seg.x) ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast hord) S_pos_real.le⟩
    have hhw1 : |x1 - xm| ≤ hw := abs_sub_midpoint_le (a := seg.x) ⟨div_le_div_of_nonneg_right (by exact_mod_cast hord) S_pos_real.le, le_rfl⟩
    have haff := sinHalfSq_affine_minorant
      (div_le_div_of_nonneg_right (by exact_mod_cast hord) S_pos_real.le)
      ⟨hxm_in.1, hxm_in.2⟩ ⟨hhw0, hhw1⟩ he0 he1 hd.1 hd.2
    exact ⟨haff, hc_le⟩

/-- Soundness of the adaptive Eq. (8) interval checker. -/
theorem checkEq8Interval_sound {aIv b0Iv cIv : FixedIv} {A B0 c : ℝ}
    (hA : aIv.Contains A) (hB0 : b0Iv.Contains B0) (hc : cIv.Contains c)
    (depth : Nat) (seg : Box1) (h : checkEq8Interval aIv b0Iv cIv depth seg = true)
    {d : ℝ} (hd : seg.Contains d) :
    A * d + B0 ≤ sinHalfSq d ∧ c ≤ sinHalfSq d :=
  autoCheck1_sound (fun b hb _ hx => checkEq8Slice_sound hA hB0 hc b hb hx) depth seg h d hd

end
end DiskCovering.N30.Lower.Exact.CoordinateMVT
