module

public import DiskCovering.N30.Lower.B15.PositiveCells.WindowExclusion
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (cross dot sqNorm)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

def afterPin (i : Fin (original M).val.B) (k : ℕ) : Fin (original M).val.B :=
  (finRotate (original M).val.B)^[k] i

def sweep (i : Fin (original M).val.B) (k : ℕ) : ℝ :=
  ∑ t∈Finset.range k,assignedArc M (afterPin M i t)

def sweptArcs (i : Fin (original M).val.B) (k : ℕ) : Finset (Fin (original M).val.B) :=
  (Finset.range k).image (afterPin M i)

theorem after_step (i : Fin (original M).val.B) (k : ℕ) :
    afterPin M i (k+1)=(original M).val.boundary.next (afterPin M i k) := by
  rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (original M).val.boundary]
  exact Function.iterate_succ_apply' _ _ _

theorem sweep_inj (i : Fin (original M).val.B) (k : ℕ) (hk : k≤(original M).val.B) :
    Set.InjOn (afterPin M i) (Finset.range k : Set ℕ) := by
  intro a ha b hb he
  have ha' : a<k := Finset.mem_range.mp ha
  have hb' : b<k := Finset.mem_range.mp hb
  let x : Fin (original M).val.B := ⟨a,ha'.trans_le hk⟩
  let y : Fin (original M).val.B := ⟨b,hb'.trans_le hk⟩
  have hxy : rotateAt i x=rotateAt i y := he
  exact congrArg Fin.val ((rotateAt_bijective i).1 hxy)

theorem swept_data (i : Fin (original M).val.B) (k : ℕ) (h : k+2≤(original M).val.B) :
    let A:=sweptArcs M i (k+2)
    let j:=afterPin M i (k+2)
    A.card=k+2 ∧ (∑ l∈A,assignedArc M l)=sweep M i (k+2) ∧
      i∈A ∧ previous M j∈A ∧ i≠previous M j := by
  let A:=sweptArcs M i (k+2)
  have hinj:=sweep_inj M i _ h
  have hprev : previous M (afterPin M i (k+2))=afterPin M i (k+1) := by
    rw [after_step M i (k+1),DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (original M).val.boundary]
    exact Equiv.symm_apply_apply _ _
  have hzero : afterPin M i 0=i := rfl
  refine ⟨(Finset.card_image_of_injOn hinj).trans (Finset.card_range _),Finset.sum_image hinj,?_,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),hzero⟩
  · rw [hprev]; exact Finset.mem_image.mpr ⟨k+1,Finset.mem_range.mpr (by omega),rfl⟩
  · rw [hprev,←hzero]
    intro he
    have bad:=hinj (x₁:=0) (Finset.mem_range.mpr (by omega)) (x₂:=k+1) (Finset.mem_range.mpr (by omega)) he
    omega

private theorem gram (p q : Point) :
    dot p q^2+cross p q^2=sqNorm p*sqNorm q := by dsimp [dot,cross,sqNorm]; ring

theorem assigned_sine_any (i : Fin (original M).val.B) :
    let s:=scaled M
    cross (s.q i) (s.q ((original M).val.boundary.next i)) =
      s.Q^2*Real.sin (2*assignedArc M i) := by
  let s:=scaled M
  let j:=(original M).val.boundary.next i
  have hz:=(admissible M).2.2.1 i
  have h:=gram (s.q i) (s.q j)
  rw [(admissible M).2.1 i,(admissible M).2.1 j,assigned_cosine M i] at h
  have hn : 0≤Real.sin (2*assignedArc M i) := Real.sin_nonneg_of_mem_Icc
    ⟨by linarith only [((assigned_budget M).2 i).1],by
      linarith only [((assigned_budget M).2 i).2,Real.arcsin_le_pi_div_two (optimalRadius M.count)]⟩
  have hh : cross (s.q i) (s.q j)^2=(s.Q^2*Real.sin (2*assignedArc M i))^2 := by
    linear_combination h - s.Q^4*(Real.sin_sq_add_cos_sq (2*assignedArc M i))
  exact (sq_eq_sq₀ hz (mul_nonneg (sq_nonneg s.Q) hn)).mp hh

theorem assigned_sine (_hB : M.diagram.B=15) (i : Fin (original M).val.B) :
    let s:=scaled M
    cross (s.q i) (s.q ((original M).val.boundary.next i)) =
      s.Q^2*Real.sin (2*assignedArc M i) :=
  assigned_sine_any M i

/-- Exact accumulated rotation of a fixed interval of original switch labels,
including intervals crossing the arbitrary zero of the frozen indexing. -/
theorem sweep_frame_any (i : Fin (original M).val.B) (k : ℕ) :
    let s:=scaled M
    let j:=afterPin M i k
    let θ:=sweep M i k
    dot (s.q i) (s.q j)=s.Q^2*Real.cos (2*θ) ∧ cross (s.q i) (s.q j)=s.Q^2*Real.sin (2*θ) := by
  let s:=scaled M
  induction k with
  | zero =>
    have hp:=(admissible M).2.1 i
    constructor
    · simpa [afterPin,sweep,dot,sqNorm,pow_two] using hp
    · simp [afterPin,sweep,cross]; ring
  | succ k ih =>
    let j:=afterPin M i k
    let j':=(original M).val.boundary.next j
    let a:=assignedArc M j
    let t:=sweep M i k
    have hstep : sweep M i (k+1)=t+a := Finset.sum_range_succ _ _
    have h1 : dot (s.q i) (s.q j)=s.Q^2*Real.cos (2*t) := ih.1
    have h2 : cross (s.q i) (s.q j)=s.Q^2*Real.sin (2*t) := ih.2
    have h3 : dot (s.q j) (s.q j')=s.Q^2*Real.cos (2*a) := assigned_cosine M j
    have h4 : cross (s.q j) (s.q j')=s.Q^2*Real.sin (2*a) := assigned_sine_any M j
    have hi (x y z : Point) :
        sqNorm y*dot x z=dot x y*dot y z-cross x y*cross y z ∧
        sqNorm y*cross x z=cross x y*dot y z+dot x y*cross y z := by
      constructor <;> dsimp [dot,sqNorm,cross] <;> ring
    obtain ⟨u,v⟩:=hi (s.q i) (s.q j) (s.q j')
    rw [(admissible M).2.1 j,h1,h2,h3,h4] at u v
    rw [after_step M i k]; dsimp only; rw [hstep,mul_add,Real.cos_add,Real.sin_add]
    have hQ : 0<s.Q := zero_lt_one.trans (admissible M).1
    constructor
    · apply mul_left_cancel₀ (sq_pos_of_pos hQ).ne'
      nlinarith only [u]
    · apply mul_left_cancel₀ (sq_pos_of_pos hQ).ne'
      nlinarith only [v]

theorem sweep_frame (_hB : M.diagram.B=15) (i : Fin (original M).val.B) (k : ℕ) :
    let s:=scaled M
    let j:=afterPin M i k
    let θ:=sweep M i k
    dot (s.q i) (s.q j)=s.Q^2*Real.cos (2*θ) ∧ cross (s.q i) (s.q j)=s.Q^2*Real.sin (2*θ) :=
  sweep_frame_any M i k

end
end DiskCovering.N30.Lower.B15.PositiveCells
