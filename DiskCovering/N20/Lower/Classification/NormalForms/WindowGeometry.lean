module

public import DiskCovering.N20.Lower.Classification.AngularGeometry
public import DiskCovering.N20.Lower.Classification.NormalForms.Windows
public import DiskCovering.N20.Lower.Classification.NormalForms.Model

@[expose] public section

/-!
The common windows use lifted *actual* responsibility angles.  The lift below
is fixed by one phase vector, including the negative index at owner zero.
The four- and six-rod estimates select the forward short branch only after
the ordinary responsibility budget rules out the complementary long branch.
No successful window check or difference-domain inequality is an input.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry
open Geometry.Basic (length length_le_of_sq_le vsub)

open Geometry.UnitDiskVoronoi Residual.Forest DiskCovering.N20.Lower.Classification.AngularGeometry DiskCovering.N20.Lower.Classification.CoreEnumeration

noncomputable def phase {n : ℕ} (u : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n+1 then fullAngle u ⟨i,h⟩ else 0

theorem phase_fin {n : ℕ} (u : Fin n → ℝ) (i : Fin (n+1)) :
    phase u i.val = fullAngle u i := by simp [phase,i.isLt]

noncomputable def lift {n : ℕ} (u : Fin n → ℝ) (a : ℤ) : ℝ :=
  phase u ((a%(n+1 : ℕ)).toNat) + ((a/(n+1 : ℕ) : ℤ) : ℝ)

theorem boundaryPoint_int_period (a : ℝ) (k : ℤ) :
    boundaryPoint (a+(k : ℝ)) = boundaryPoint a := by
  have hn (b : ℝ) (m : ℕ) : boundaryPoint (b+(m : ℝ)) = boundaryPoint b := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_add,Nat.cast_one,←add_assoc,boundaryPoint_period_one,ih]
  cases k with
  | ofNat m => simpa using hn a m
  | negSucc m =>
    have h := hn (a-((m+1 : ℕ) : ℝ)) (m+1)
    have he : a-((m+1 : ℕ) : ℝ)+((m+1 : ℕ) : ℝ) = a := by ring
    rw [he] at h
    convert h.symm using 1
    push_cast
    ring_nf

theorem boundary_lift {n : ℕ} (u : Fin n → ℝ) (a : ℤ) :
    boundaryPoint (lift u a) =
      boundaryPoint (phase u ((a%(n+1 : ℕ)).toNat)) :=
  boundaryPoint_int_period _ _

theorem residue_lt {n : ℕ} (hn : 11 ≤ n ∧ n ≤ 13) (a : ℤ) :
    (a%(n+1 : ℕ)).toNat < n+1 := by
  rcases hn with ⟨hl,hu⟩
  interval_cases n <;> omega

theorem lift_nat {n : ℕ} (u : Fin n → ℝ) (hn : 11 ≤ n ∧ n ≤ 13)
    (i : ℕ) (hi : i < n+1) :
    lift u i = phase u i := by
  have hm : (i : ℤ)%(n+1 : ℕ) = i := by
    rcases hn with ⟨hl,hh⟩
    interval_cases n <;> omega
  have hd : (i : ℤ)/(n+1 : ℕ) = 0 := by
    rcases hn with ⟨hl,hh⟩
    interval_cases n <;> omega
  unfold lift
  rw [hm,hd]
  simp

theorem lift_period {n : ℕ} (u : Fin n → ℝ) (hn : 11 ≤ n ∧ n ≤ 13) (a : ℤ) :
    lift u (a+(n+1 : ℕ)) = lift u a+1 := by
  have hm : (a+(n+1 : ℕ))%(n+1 : ℕ) = a%(n+1 : ℕ) := by
    rcases hn with ⟨hl,hu⟩
    interval_cases n <;> omega
  have hd : (a+(n+1 : ℕ))/(n+1 : ℕ) = a/(n+1 : ℕ)+1 := by
    rcases hn with ⟨hl,hu⟩
    interval_cases n <;> omega
  simp only [lift,hm,hd,Int.cast_add,Int.cast_one]
  ring

/-- Ordinary local responsibility bounds extend across the fixed cut. -/
theorem lift_step {n : ℕ} (u : Fin n → ℝ) (hn : 11 ≤ n ∧ n ≤ 13)
    (hu : OrderedAngles u) (a : ℤ) :
    0 ≤ lift u (a+1)-lift u a ∧ lift u (a+1)-lift u a ≤ arcUpper := by
  let v := (a%(n+1 : ℕ)).toNat
  have hv : v < n+1 := residue_lt hn a
  by_cases hvn : v < n
  · have hm : ((a+1)%(n+1 : ℕ)).toNat = v+1 := by
      dsimp [v] at hvn ⊢
      rcases hn with ⟨hl,hh⟩
      interval_cases n <;> omega
    have hd : (a+1)/(n+1 : ℕ) = a/(n+1 : ℕ) := by
      dsimp [v] at hvn
      rcases hn with ⟨hl,hh⟩
      interval_cases n <;> omega
    have hgap := hu.successor (⟨v,hvn⟩ : Fin n)
    have hmono := hu.monotone
      (show (⟨v,hvn⟩ : Fin n).castSucc ≤ (⟨v,hvn⟩ : Fin n).succ by
        change v ≤ v+1
        omega)
    have hleft : phase u v = fullAngle u (⟨v,hvn⟩ : Fin n).castSucc :=
      phase_fin u (⟨v,hvn⟩ : Fin n).castSucc
    have hright : phase u (v+1) = fullAngle u (⟨v,hvn⟩ : Fin n).succ :=
      phase_fin u (⟨v,hvn⟩ : Fin n).succ
    unfold lift
    rw [hm,hd]
    change 0 ≤ (phase u (v+1)+_)-(phase u v+_) ∧
      (phase u (v+1)+_)-(phase u v+_) ≤ arcUpper
    rw [hleft,hright]
    constructor <;> linarith
  · have hvn' : v = n := by omega
    have hm : ((a+1)%(n+1 : ℕ)).toNat = 0 := by
      dsimp [v] at hvn'
      rcases hn with ⟨hl,hh⟩
      interval_cases n <;> omega
    have hd : (a+1)/(n+1 : ℕ) = a/(n+1 : ℕ)+1 := by
      dsimp [v] at hvn'
      rcases hn with ⟨hl,hh⟩
      interval_cases n <;> omega
    have hzero : phase u 0 = 0 := by simp [phase,fullAngle]
    have hlast : phase u v = fullAngle u (Fin.last n) := by
      rw [hvn']
      exact phase_fin u (Fin.last n)
    unfold lift
    rw [hm,hd]
    change 0 ≤ (phase u 0+_)-(phase u v+_) ∧
      (phase u 0+_)-(phase u v+_) ≤ arcUpper
    rw [hzero,hlast]
    push_cast
    constructor <;> linarith [hu.last_le_one,hu.closing]

theorem lift_span {n : ℕ} (u : Fin n → ℝ) (hn : 11 ≤ n ∧ n ≤ 13)
    (hu : OrderedAngles u) (a : ℤ) (steps : ℕ) :
    0 ≤ lift u (a+(steps : ℤ))-lift u a ∧
      lift u (a+(steps : ℤ))-lift u a ≤ (steps : ℝ)*arcUpper := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    have hs := lift_step u hn hu (a+(steps : ℤ))
    have he : a+((steps+1 : ℕ) : ℤ) = a+(steps : ℤ)+1 := by omega
    rw [he]
    push_cast
    constructor <;> linarith [ih.1,ih.2,hs.1,hs.2]

theorem lift_mono {n : ℕ} (u : Fin n → ℝ) (hn : 11 ≤ n ∧ n ≤ 13)
    (hu : OrderedAngles u) : Monotone (lift u) := by
  intro a b hab
  have he : a+((b-a).toNat : ℤ) = b := by omega
  have h := (lift_span u hn hu a (b-a).toNat).1
  rw [he] at h
  linarith

theorem lifted_window_budget {n : ℕ} (u : Fin n → ℝ)
    (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u) (p : ℤ) (span : ℕ) :
    lift u (p+(span : ℤ))-lift u (p-1) ≤ (span+1 : ℕ)*arcUpper := by
  have h := (lift_span u hn hu (p-1) (span+1)).2
  have he : p-1+((span+1 : ℕ) : ℤ) = p+(span : ℤ) := by omega
  simpa [he] using h

/-- The distance bound alone has two possible arcs.  This theorem records
the independent budget that is needed to select the forward one. -/
theorem window_short {n : ℕ} (u : Fin n → ℝ)
    (hn : 11 ≤ n ∧ n ≤ 13) (hu : OrderedAngles u)
    (p : ℤ) (span k : ℕ) (r : ℝ) (hk : k ≤ 2)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (hbudget : (span+1 : ℕ)*arcUpper + cap k < 1)
    (hpath : length (vsub (boundaryPoint (lift u (p-1)))
      (boundaryPoint (lift u (p+(span : ℤ))))) ≤ (2*(k+1) : ℕ)*r) :
    lift u (p+(span : ℤ))-lift u (p-1) ≤ cap k := by
  rcases short_chord hk hr hrU hpath with hshort | hlong
  · exact hshort
  · have hupper := lifted_window_budget u hn hu p span
    linarith

theorem window_edge {n : ℕ} (u : Fin n → ℝ) (p : ℤ) (span : ℕ) (c : ℤ)
    (h : lift u (p+(span : ℤ))-lift u (p-1) ≤ (c : ℝ)/(DiskCovering.N20.Lower.Classification.NormalForms.Windows.D : ℝ)) :
    (DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.D : ℝ)*
        (phase u (((p+(span : ℤ))%(n+1 : ℕ)).toNat)-
         phase u (((p-1)%(n+1 : ℕ)).toNat)) ≤
      (c-((p+(span : ℤ))/(n+1 : ℕ)-(p-1)/(n+1 : ℕ))*DiskCovering.N20.Lower.Classification.NormalForms.Windows.D : ℤ) := by
  dsimp [lift] at h
  have hD : (0 : ℝ) < (DiskCovering.N20.Lower.Classification.NormalForms.Windows.D : ℝ) := by norm_num [DiskCovering.N20.Lower.Classification.NormalForms.Windows.D]
  have hh := (le_div_iff₀ hD).mp h
  norm_num [DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.D,DiskCovering.N20.Lower.Classification.NormalForms.Windows.D] at hh ⊢
  nlinarith

/-- Add exactly the signed edge used by the pure common-window filter. -/
theorem add_sound {n : ℕ} (u : Fin n → ℝ) (hn : 11 ≤ n ∧ n ≤ 13)
    (M : RawMatrix) (hsize : M.size = n+1)
    (hM : DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.Realizes (n+1) M (phase u)) (p : ℤ) (span : ℕ) (c : ℤ)
    (hspan : span < n+1) (hc : 0 ≤ c)
    (h : lift u (p+(span : ℤ))-lift u (p-1) ≤ (c : ℝ)/(DiskCovering.N20.Lower.Classification.NormalForms.Windows.D : ℝ)) :
    ∃ out, DiskCovering.N20.Lower.Classification.NormalForms.Windows.add (n+1) M p span c = some out ∧
      DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.Realizes (n+1) out (phase u) ∧ out.size = n+1 := by
  let i := ((p-1)%(n+1 : ℕ)).toNat
  let j := ((p+(span : ℤ))%(n+1 : ℕ)).toNat
  let w := c-((p+(span : ℤ))/(n+1 : ℕ)-(p-1)/(n+1 : ℕ))*DiskCovering.N20.Lower.Classification.NormalForms.Windows.D
  have hi : i < n+1 := residue_lt hn _
  have hj : j < n+1 := residue_lt hn _
  have he : (DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.D : ℝ)*(phase u j-phase u i) ≤ (w : ℝ) :=
    window_edge u p span c h
  obtain ⟨out,hout,hvalid⟩ := DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.closedEdge_sound (n+1) M i j w
    (phase u) hM hi hj he
  have hshape : out.size = n+1 := by
    unfold DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.closedEdge at hout
    split_ifs at hout with hold hnegative
    · cases hout
      exact hsize
    · cases hout
      simp
  refine ⟨out,?_,hvalid,hshape⟩
  simpa [DiskCovering.N20.Lower.Classification.NormalForms.Windows.add,DiskCovering.N20.Lower.Classification.NormalForms.Windows.closedEdge,hsize,show 0 < n+1 by omega,hspan,hc,i,j,w]
    using hout

theorem base_sound {n : ℕ} (u : Fin n → ℝ) (hn : 11 ≤ n ∧ n ≤ 13)
    (hu : OrderedAngles u) :
    ∃ M, DiskCovering.N20.Lower.Classification.NormalForms.Windows.base (n+1) = some M ∧
      DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.Realizes (n+1) M (phase u) ∧ M.size = n+1 := by
  have hbudget : ¬ ((n+1 : ℕ) : ℤ)*DiskCovering.N20.Lower.Classification.NormalForms.Windows.A < DiskCovering.N20.Lower.Classification.NormalForms.Windows.D := by
    rcases hn with ⟨hl,hh⟩
    interval_cases n <;> norm_num [DiskCovering.N20.Lower.Classification.NormalForms.Windows.A,DiskCovering.N20.Lower.Classification.NormalForms.Windows.D]
  let M := Array.ofFn (fun i : Fin (n+1) => Array.ofFn (fun j : Fin (n+1) =>
    if i.val = j.val then 0 else
      min ((((j.val+(n+1)-i.val)%(n+1) : ℕ) : ℤ)*DiskCovering.N20.Lower.Classification.NormalForms.Windows.A) DiskCovering.N20.Lower.Classification.NormalForms.Windows.D -
        (if j.val < i.val then DiskCovering.N20.Lower.Classification.NormalForms.Windows.D else 0)))
  refine ⟨M,by unfold DiskCovering.N20.Lower.Classification.NormalForms.Windows.base; rw [ite_eq_right hbudget],?_,by simp [M]⟩
  intro i hi j hj
  rw [DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.matrixGet_ofFn (n+1) _ i j hi hj]
  by_cases heq : i = j
  · subst j
    simp
  · simp only [heq,ite_false]
    have hi' := hu.bounds (⟨i,hi⟩ : Fin (n+1))
    have hj' := hu.bounds (⟨j,hj⟩ : Fin (n+1))
    have hpi : phase u i = fullAngle u ⟨i,hi⟩ := phase_fin u ⟨i,hi⟩
    have hpj : phase u j = fullAngle u ⟨j,hj⟩ := phase_fin u ⟨j,hj⟩
    rw [hpi,hpj]
    have hA : (DiskCovering.N20.Lower.Classification.NormalForms.Windows.A : ℝ) = (DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.D : ℝ)*arcUpper := by
      norm_num [DiskCovering.N20.Lower.Classification.NormalForms.Windows.A,DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.D,arcUpper,arcUpperQ]
    have hD : (DiskCovering.N20.Lower.Classification.NormalForms.Windows.D : ℝ) = (DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.D : ℝ) := rfl
    have hD0 : (0 : ℝ) ≤ DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.D := by norm_num [DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.D]
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      have hmod : (j+(n+1)-i)%(n+1) = (n+1)-(i-j) := by
        rcases hn with ⟨hl,hh⟩
        interval_cases n <;> omega
      rw [hmod]
      have hb := hu.backward (⟨j,hj⟩ : Fin (n+1)) ⟨i,hi⟩
        (show (⟨j,hj⟩ : Fin (n+1)) ≤ ⟨i,hi⟩ by exact Nat.le_of_lt hji)
      have hm := hu.monotone
        (show (⟨j,hj⟩ : Fin (n+1)) ≤ ⟨i,hi⟩ by exact Nat.le_of_lt hji)
      rw [Int.cast_sub,Int.cast_min,Int.cast_mul]
      apply (le_sub_iff_add_le).2
      apply le_min
      · rw [Int.cast_natCast,hA,hD]
        change 1 - (fullAngle u ⟨i,hi⟩ - fullAngle u ⟨j,hj⟩) ≤
          ((n+1-(i-j) : ℕ) : ℝ)*arcUpper at hb
        nlinarith only [mul_le_mul_of_nonneg_left hb hD0]
      · norm_num [DiskCovering.N20.Lower.Classification.NormalForms.Windows.D,DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.D]
        linarith
    · rw [ite_eq_right hji,sub_zero]
      have hij : i ≤ j := by omega
      have hmod : (j+(n+1)-i)%(n+1) = j-i := by
        rcases hn with ⟨hl,hh⟩
        interval_cases n <;> omega
      rw [hmod,Int.cast_min,Int.cast_mul]
      have hf := hu.forward (⟨i,hi⟩ : Fin (n+1)) ⟨j,hj⟩ hij
      apply le_min
      · rw [Int.cast_natCast,hA]
        change fullAngle u ⟨j,hj⟩ - fullAngle u ⟨i,hi⟩ ≤
          ((j-i : ℕ) : ℝ)*arcUpper at hf
        nlinarith only [mul_le_mul_of_nonneg_left hf hD0]
      · norm_num [DiskCovering.N20.Lower.Classification.NormalForms.Windows.D,DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.D]
        linarith

theorem nat_residue {n : ℕ} (hn : 11 ≤ n ∧ n ≤ 13) (a : ℕ) :
    ((a : ℤ)%(n+1 : ℕ)).toNat = a%(n+1) := by
  rcases hn with ⟨hl,hh⟩
  interval_cases n <;> omega

theorem four_budget {n span : ℕ} (hn : 11 ≤ n ∧ n ≤ 13)
    (hs : span ≤ (n+1)-11) : (span+1 : ℕ)*arcUpper+cap 1 < 1 := by
  have hspan : span ≤ 3 := by omega
  have hsR : (span : ℝ) ≤ 3 := by exact_mod_cast hspan
  push_cast
  norm_num [arcUpper,arcUpperQ,cap,capQ,capNumerator,denominator]
  linarith

theorem adjacent_budget {n span : ℕ} (hn : 11 ≤ n ∧ n ≤ 13)
    (hs : span ≤ 2*((n+1)-11)) : (span+1 : ℕ)*arcUpper+cap 2 < 1 := by
  have hspan : span ≤ 6 := by omega
  have hsR : (span : ℝ) ≤ 6 := by exact_mod_cast hspan
  push_cast
  norm_num [arcUpper,arcUpperQ,cap,capQ,capNumerator,denominator]
  linarith

theorem fan_budget {n span : ℕ} (hn : 11 ≤ n ∧ n ≤ 13)
    (hs : span ≤ (n+1)-9) : (span+1 : ℕ)*arcUpper+cap 2 < 1 := by
  have hspan : span ≤ 5 := by omega
  have hsR : (span : ℝ) ≤ 5 := by exact_mod_cast hspan
  push_cast
  norm_num [arcUpper,arcUpperQ,cap,capQ,capNumerator,denominator]
  linarith

/-- One common real face witness supplies the two rods together. -/
def FaceRealized (center : ℕ → Point) (r : ℝ) (f : Face) : Prop :=
  ∃ w : Point, ∀ v ∈ f, sqDist w (center v) ≤ r^2

theorem face_distance {center : ℕ → Point} {r : ℝ} {f : Face}
    (hr : 0 ≤ r) (hf : FaceRealized center r f) {a b : ℕ}
    (ha : a ∈ f) (hb : b ∈ f) :
    length (vsub (center a) (center b)) ≤ 2*r := by
  obtain ⟨w,hw⟩ := hf
  have hwa := length_le_of_sq_le (p := vsub w (center a)) hr (hw a ha)
  have hwb := length_le_of_sq_le (p := vsub w (center b)) hr (hw b hb)
  have ht := point_distance_triangle (center a) w (center b)
  rw [point_distance_comm (center a) w] at ht
  linarith

/-- This is a physical model: every listed face has a shared witness and all
anchor rods use one center map and one lifted responsibility phase. -/
structure Realized (n k : ℕ) (p : Parameter) (u : Fin n → ℝ) (r : ℝ) where
  center : ℕ → Point
  left : ∀ a : ℤ, length (vsub (boundaryPoint (lift u a))
    (center ((a%(n+1 : ℕ)).toNat))) ≤ r
  right : ∀ a : ℤ, length (vsub (boundaryPoint (lift u a))
    (center (((a+1)%(n+1 : ℕ)).toNat))) ≤ r
  faces : ∀ f ∈ model (n+1) k p, FaceRealized center r f

theorem four_rods {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hr : 0 ≤ r) (a b : ℤ) {f : Face}
    (hf : f ∈ model (n+1) k p)
    (ha : (a%(n+1 : ℕ)).toNat ∈ f) (hb : (b%(n+1 : ℕ)).toNat ∈ f) :
    length (vsub (boundaryPoint (lift u (a-1))) (boundaryPoint (lift u b))) ≤ 4*r := by
  have hl := x.right (a-1)
  have hr' := x.left b
  have hm := face_distance hr (x.faces f hf) ha hb
  have h1 := point_distance_triangle (boundaryPoint (lift u (a-1)))
    (x.center ((a%(n+1 : ℕ)).toNat)) (boundaryPoint (lift u b))
  have h2 := point_distance_triangle (x.center ((a%(n+1 : ℕ)).toNat))
    (x.center ((b%(n+1 : ℕ)).toNat)) (boundaryPoint (lift u b))
  have he : a-1+1 = a := by omega
  rw [he] at hl
  rw [point_distance_comm (x.center ((b%(n+1 : ℕ)).toNat))
    (boundaryPoint (lift u b))] at h2
  linarith

theorem six_rods {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hr : 0 ≤ r) (a b : ℤ) (middle : ℕ)
    {f g : Face} (hf : f ∈ model (n+1) k p) (hg : g ∈ model (n+1) k p)
    (ha : (a%(n+1 : ℕ)).toNat ∈ f) (hmf : middle ∈ f)
    (hmg : middle ∈ g) (hb : (b%(n+1 : ℕ)).toNat ∈ g) :
    length (vsub (boundaryPoint (lift u (a-1))) (boundaryPoint (lift u b))) ≤ 6*r := by
  have hl := x.right (a-1)
  have hr' := x.left b
  have hfirst := face_distance hr (x.faces f hf) ha hmf
  have hlast := face_distance hr (x.faces g hg) hmg hb
  have h1 := point_distance_triangle (boundaryPoint (lift u (a-1)))
    (x.center ((a%(n+1 : ℕ)).toNat)) (boundaryPoint (lift u b))
  have h2 := point_distance_triangle (x.center ((a%(n+1 : ℕ)).toNat))
    (x.center middle) (boundaryPoint (lift u b))
  have h3 := point_distance_triangle (x.center middle)
    (x.center ((b%(n+1 : ℕ)).toNat)) (boundaryPoint (lift u b))
  have he : a-1+1 = a := by omega
  rw [he] at hl
  rw [point_distance_comm (x.center ((b%(n+1 : ℕ)).toNat))
    (boundaryPoint (lift u b))] at h3
  linarith

end DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry
