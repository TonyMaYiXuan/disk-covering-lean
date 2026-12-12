module

public import DiskCovering.Geometry.Basic.SignedAngle



@[expose] public section

/-!
An actual polar lift obtained by summing principal signed edge turns.
Its increment identities are part of the proved construction, so polar
coordinates cannot silently acquire independent integer jumps.  The
integer correction of a nonconsecutive chord is derived from the same
physical endpoints, not supplied as a freely adjustable angle.
-/

namespace DiskCovering.Geometry.Basic.PrincipalAngleLift

open DiskCovering.Geometry.Basic.VectorAngle Wheel.PolarChordDistance FiniteComplex.FiniteSectorPacking DiskCovering.Geometry.Basic.SignedAngle
open scoped BigOperators
noncomputable section

def «prefix» (p : ℕ→Point) (m : ℕ) : ℝ :=
  ∑ i∈Finset.range m,DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (i+1))

@[simp] theorem prefix_zero (p : ℕ→Point) : «prefix» p 0=0 := by simp [«prefix»]

theorem prefix_succ (p : ℕ→Point) (m : ℕ) :
    «prefix» p (m+1)=«prefix» p m+DiskCovering.Geometry.Basic.SignedAngle.turn (p m) (p (m+1)) := by
  exact Finset.sum_range_succ _ _

def phase (p : ℕ→Point) (a : ℝ) (m : ℕ) : ℝ := a+«prefix» p m

theorem phase_increment (p : ℕ→Point) (a : ℝ) (m : ℕ) :
    phase p a (m+1)-phase p a m=DiskCovering.Geometry.Basic.SignedAngle.turn (p m) (p (m+1)) := by
  rw [phase,phase,prefix_succ]
  ring

theorem phase_rep {n : ℕ} (p : ℕ→Point) (a : ℝ)
    (hp : ∀ i,i<n→0<length (p i))
    (hzero : p 0=polarPoint (length (p 0)) (2*Real.pi*a)) :
    ∀ i,i≤n→p i=polarPoint (length (p i)) (2*Real.pi*phase p a i) := by
  intro i
  induction i with
  | zero => intro hi; simpa [phase] using hzero
  | succ i ih =>
    intro hi
    have hprev:=ih (by omega)
    have hnext:=DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase (q := p (i+1)) (hp i (by omega)) hprev
    have hangle : 2*Real.pi*phase p a i+DiskCovering.Geometry.Basic.SignedAngle.value (p i) (p (i+1))=
        2*Real.pi*phase p a (i+1) := by
      rw [phase,phase,prefix_succ,DiskCovering.Geometry.Basic.SignedAngle.turn]
      field_simp [Real.pi_ne_zero]
      ring
    simpa only [Nat.succ_eq_add_one,hangle] using hnext

structure Lift (p : ℕ→Point) (n : ℕ) where
  angle : ℕ→ℝ
  polar : ∀ i,i≤n→p i=polarPoint (length (p i)) (2*Real.pi*angle i)
  principal : ∀ i,i<n→angle (i+1)-angle i=DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (i+1))

/-- Existence is a finite construction on the unchanged actual points. -/
def actual {n : ℕ} (p : ℕ→Point)
    (hp : ∀ i,i≤n→0<length (p i)) : Lift p n := by
  let hex:=FiniteComplex.FiniteSectorPacking.exists_phase (hp 0 (by omega))
  let a:=Classical.choose hex
  have hrep : p 0=polarPoint (length (p 0)) a := (Classical.choose_spec hex).2
  refine ⟨phase p (a/(2*Real.pi)),?_,?_⟩
  · apply phase_rep p _ (fun i hi=>hp i (by omega))
    have he : 2*Real.pi*(a/(2*Real.pi))=a := by
      field_simp [Real.pi_ne_zero]
    simpa only [he] using hrep
  · intro i hi
    exact phase_increment p _ i

theorem Lift.total {n : ℕ} {p : ℕ→Point} (L : Lift p n) :
    L.angle n-L.angle 0=«prefix» p n := by
  have ht : ∀ m,m≤n→L.angle m-L.angle 0=«prefix» p m := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      have hprev:=ih (by omega)
      have hnext:=L.principal m (by omega)
      rw [prefix_succ]
      linarith
  exact ht n le_rfl

theorem Lift.one_turn {n : ℕ} {p : ℕ→Point} (L : Lift p n)
    (htotal : «prefix» p n=1) : L.angle n=L.angle 0+1 := by
  have hh:=L.total
  rw [htotal] at hh
  linarith

theorem polar_phase_difference_integer {p : Point} {a b : ℝ}
    (hp : 0<length p)
    (ha : p=polarPoint (length p) (2*Real.pi*a))
    (hb : p=polarPoint (length p) (2*Real.pi*b)) :
    ∃ k : ℤ,a-b=(k : ℝ) := by
  have he:=ha.symm.trans hb
  have hcos : Real.cos (2*Real.pi*a)=Real.cos (2*Real.pi*b) := by
    exact mul_left_cancel₀ hp.ne' (congrArg Prod.fst he)
  have hsin : Real.sin (2*Real.pi*a)=Real.sin (2*Real.pi*b) := by
    exact mul_left_cancel₀ hp.ne' (congrArg Prod.snd he)
  have hunit : Real.cos (2*Real.pi*(a-b))=1 := by
    rw [mul_sub,Real.cos_sub,hcos,hsin]
    nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi*b)]
  obtain ⟨k,hk⟩:=(Real.cos_eq_one_iff _).mp hunit
  refine ⟨k,?_⟩
  have hm : (2*Real.pi)*(a-b-(k : ℝ))=0 := by nlinarith [hk]
  have hz:=(mul_eq_zero.mp hm).resolve_left (by positivity : 2*Real.pi≠0)
  linarith

/-- A chord correction is forced by the actual principal signed angle.
This supplies the integer in an LP frame without allowing another branch. -/
theorem Lift.chord_integer {n : ℕ} {p : ℕ→Point} (L : Lift p n)
    {i j : ℕ} (hi : i≤n) (hj : j≤n)
    (hpi : 0<length (p i)) (hpj : 0<length (p j)) :
    ∃ k : ℤ,L.angle j-L.angle i+(k : ℝ)=DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p j) := by
  have hnext:=DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase (q := p j) hpi (L.polar i hi)
  have hrep : p j=polarPoint (length (p j))
      (2*Real.pi*(L.angle i+DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p j))) := by
    convert hnext using 1
    unfold DiskCovering.Geometry.Basic.SignedAngle.turn
    field_simp [Real.pi_ne_zero]
  obtain ⟨k,hk⟩:=polar_phase_difference_integer hpj (L.polar j hj) hrep
  refine ⟨-k,?_⟩
  push_cast
  linarith

/-- The same rotation and scalar shift are used for the whole lifted
path.  Relative half-turns and the total turn are preserved exactly. -/
def turnRotation (t : ℝ) : Rotation :=
  ⟨Real.cos (2*Real.pi*t),Real.sin (2*Real.pi*t),by
    nlinarith [Real.sin_sq_add_cos_sq (2*Real.pi*t)]⟩

theorem turnRotation_polar (t R a : ℝ) :
    (turnRotation t).apply (polarPoint R (2*Real.pi*a))=
      polarPoint R (2*Real.pi*(a+t)) := by
  apply Prod.ext <;>
    simp only [turnRotation,DiskCovering.Geometry.Basic.Rotation.apply,polarPoint,mul_add,Real.cos_add,Real.sin_add] <;>
    ring

def Lift.rotate {n : ℕ} {p : ℕ→Point} (L : Lift p n) (t : ℝ) :
    Lift (fun i=>(turnRotation t).apply (p i)) n where
  angle i:=L.angle i+t
  polar i hi:=by
    have he : length ((turnRotation t).apply (p i))=length (p i) := by
      simp only [length,DiskCovering.Geometry.Basic.Rotation.sqNorm_apply]
    rw [he]
    calc
      _ = (turnRotation t).apply
          (polarPoint (length (p i)) (2*Real.pi*L.angle i)) :=
        congrArg (turnRotation t).apply (L.polar i hi)
      _ = _ := turnRotation_polar t (length (p i)) (L.angle i)
  principal i hi:=by
    have he : DiskCovering.Geometry.Basic.SignedAngle.turn ((turnRotation t).apply (p i))
        ((turnRotation t).apply (p (i+1)))=DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (i+1)) := by
      simp only [DiskCovering.Geometry.Basic.SignedAngle.turn,DiskCovering.Geometry.Basic.SignedAngle.rotation_value]
    rw [he]
    have hh:=L.principal i hi
    linarith

theorem mean_gauge {ι : Type*} [Fintype ι] (a b : ι→ℝ) (hne : 0<Fintype.card ι) :
    ∃ t : ℝ,(∑ i,(a i+t))=∑ i,b i := by
  refine ⟨((∑ i,b i)-(∑ i,a i))/(Fintype.card ι : ℝ),?_⟩
  have hn : (Fintype.card ι : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hne)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp [hn]
  ring


end
end DiskCovering.Geometry.Basic.PrincipalAngleLift
