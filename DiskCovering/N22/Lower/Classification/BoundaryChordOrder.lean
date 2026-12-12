module

public import DiskCovering.N22.Lower.Classification.BoundaryChordCapacity
public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
meta import DiskCovering.N22.Lower.Classification.BoundaryChordCapacity
meta import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation

@[expose] public section

/-!
The actual BB chord restriction, with a cyclic lift built from the original
responsibility arcs.  The finite checks concern only rotations of thirteen
or fourteen labels.  The chord, common point and arc budget are geometric.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

private theorem boundaryPoint_add_eq {a b : ℝ}
    (h : boundaryPoint a=boundaryPoint b) (t : ℝ) :
    boundaryPoint (a+t)=boundaryPoint (b+t) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp [boundaryPoint] at hx hy
  apply Prod.ext <;>
    simp [boundaryPoint,mul_add,Real.cos_add,Real.sin_add,hx,hy]

/-- These checks merely enumerate the same cyclic labels, with no geometry
or supplied normal-form facts encoded in them. -/
private theorem rotation_period_injective (b : ℕ) (hb : b=13 ∨ b=14)
    (i : Fin b) : Function.Injective (fun k : Fin b => (finRotate b)^[k.val] i) := by
  rcases hb with rfl | rfl
  · have h : ∀ i : Fin 13,
        Function.Injective (fun k : Fin 13 => (finRotate 13)^[k.val] i) := by native_decide
    exact h i
  · have h : ∀ i : Fin 14,
        Function.Injective (fun k : Fin 14 => (finRotate 14)^[k.val] i) := by native_decide
    exact h i

private theorem short_rotation_between (b : ℕ) (hb : b=13 ∨ b=14)
    (i j : Fin b) (hij : i≠j) :
    ∃ d : Fin 8, 0<d.val ∧
      ((finRotate b)^[d.val] i=j ∨ (finRotate b)^[d.val] j=i) := by
  rcases hb with rfl | rfl
  · have h : ∀ i j : Fin 13, i≠j → ∃ d : Fin 8, 0<d.val ∧
        ((finRotate 13)^[d.val] i=j ∨ (finRotate 13)^[d.val] j=i) := by native_decide
    exact h i j hij
  · have h : ∀ i j : Fin 14, i≠j → ∃ d : Fin 8, 0<d.val ∧
        ((finRotate 14)^[d.val] i=j ∨ (finRotate 14)^[d.val] j=i) := by native_decide
    exact h i j hij

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

def ownerAdvance (i : Fin D.B) (k : ℕ) : Fin D.B := (finRotate D.B)^[k] i

theorem boundary_next_eq_rotate (i : Fin D.B) :
    D.boundary.next i=finRotate D.B i := by
  apply Fin.ext
  rw [finRotate_val]
  rfl

@[simp] theorem ownerAdvance_zero (i : Fin D.B) : D.ownerAdvance i 0=i := rfl

theorem ownerAdvance_succ (i : Fin D.B) (k : ℕ) :
    D.ownerAdvance i (k+1)=D.boundary.next (D.ownerAdvance i k) := by
  rw [D.boundary_next_eq_rotate]
  exact Function.iterate_succ_apply' (finRotate D.B) k i

@[simp] theorem ownerAdvance_one (i : Fin D.B) :
    D.ownerAdvance i 1=D.boundary.next i := by
  simpa only [D.ownerAdvance_zero] using D.ownerAdvance_succ i 0

theorem ownerAdvance_two (i : Fin D.B) :
    D.ownerAdvance i 2=D.boundary.next (D.boundary.next i) := by
  simpa only [D.ownerAdvance_one] using D.ownerAdvance_succ i 1

def ownerWindow (i : Fin D.B) (count : ℕ) : Finset (Fin D.B) :=
  Finset.univ.image (fun k : Fin count => D.ownerAdvance i k.val)

def ownerWindowSum (i : Fin D.B) (count : ℕ) : ℝ :=
  ∑ k∈Finset.range count,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.ownerAdvance i k)

def liftedBoundaryTurn (i : Fin D.B) (k : ℕ) : ℝ :=
  D.boundary.turns i.castSucc+D.ownerWindowSum i k

theorem ownerAdvance_injective_before (hb : D.B=13 ∨ D.B=14)
    (i : Fin D.B) {count : ℕ} (hc : count≤D.B) :
    Function.Injective (fun k : Fin count => D.ownerAdvance i k.val) := by
  intro a b hab
  have h : (⟨a.val,lt_of_lt_of_le a.isLt hc⟩ : Fin D.B)=
      ⟨b.val,lt_of_lt_of_le b.isLt hc⟩ :=
    rotation_period_injective D.B hb i hab
  exact Fin.ext (congrArg (fun i : Fin D.B => i.val) h)

theorem ownerWindow_card (hb : D.B=13 ∨ D.B=14)
    (i : Fin D.B) {count : ℕ} (hc : count≤D.B) :
    (D.ownerWindow i count).card=count := by
  rw [ownerWindow,Finset.card_image_of_injective _ (D.ownerAdvance_injective_before hb i hc)]
  simp

theorem ownerWindow_sum_eq (hb : D.B=13 ∨ D.B=14)
    (i : Fin D.B) {count : ℕ} (hc : count≤D.B) :
    (∑ o∈D.ownerWindow i count,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=D.ownerWindowSum i count := by
  rw [ownerWindow,Finset.sum_image]
  · exact Fin.sum_univ_eq_sum_range (fun k => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.ownerAdvance i k)) count
  · intro a _ b _ hab
    exact D.ownerAdvance_injective_before hb i hc hab

theorem ownerWindowSum_nonneg (i : Fin D.B) (count : ℕ) :
    0≤D.ownerWindowSum i count := by
  apply Finset.sum_nonneg
  intro k _
  exact ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le

theorem ownerWindowSum_upper (i : Fin D.B) (count : ℕ) :
    D.ownerWindowSum i count≤(count:ℝ)*(boundaryArcCap:ℝ) := by
  calc
    _ ≤ ∑ _k∈Finset.range count,(boundaryArcCap:ℝ) :=
      Finset.sum_le_sum (fun k _ => (D.arc_lt_cap _).le)
    _ = _ := by simp

theorem ownerWindowSum_lower (hb : D.B=13 ∨ D.B=14)
    (i : Fin D.B) {count : ℕ} (hc : count≤D.B) :
    1-((D.B-count:ℕ):ℝ)*DiskCovering.N22.Lower.Residual.arcCap≤D.ownerWindowSum i count := by
  have h := D.fan_selected_arc_lower (D.ownerWindow i count)
  rw [D.ownerWindow_card hb i hc,D.ownerWindow_sum_eq hb i hc] at h
  exact h

@[simp] theorem liftedBoundaryTurn_zero (i : Fin D.B) :
    D.liftedBoundaryTurn i 0=D.boundary.turns i.castSucc := by
  simp [liftedBoundaryTurn,ownerWindowSum]

theorem liftedBoundaryTurn_succ (i : Fin D.B) (k : ℕ) :
    D.liftedBoundaryTurn i (k+1)=
      D.liftedBoundaryTurn i k+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.ownerAdvance i k) := by
  simp [liftedBoundaryTurn,ownerWindowSum,Finset.sum_range_succ,add_assoc]

theorem liftedBoundaryTurn_point (i : Fin D.B) (k : ℕ) :
    boundaryPoint (D.liftedBoundaryTurn i k)=
      boundaryPoint (D.boundary.turns (D.ownerAdvance i k).castSucc) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [D.liftedBoundaryTurn_succ,D.ownerAdvance_succ]
      have h := boundaryPoint_add_eq ih ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.ownerAdvance i k))
      have he : D.boundary.turns (D.ownerAdvance i k).castSucc+
          (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.ownerAdvance i k)=D.boundary.turns (D.ownerAdvance i k).succ := by
        dsimp [Energy.Analytic.RadialStrictVoronoiCover.arc]
        ring
      rw [he] at h
      exact h.trans (D.boundary.switch_eq_next_start (D.ownerAdvance i k))

theorem liftedBoundaryTurn_end (i : Fin D.B) (k : ℕ) :
    boundaryPoint (D.liftedBoundaryTurn i (k+1))=
      boundaryPoint (D.boundary.turns (D.ownerAdvance i k).succ) := by
  rw [D.liftedBoundaryTurn_succ]
  have h := boundaryPoint_add_eq (D.liftedBoundaryTurn_point i k)
    ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.ownerAdvance i k))
  have he : D.boundary.turns (D.ownerAdvance i k).castSucc+
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.ownerAdvance i k)=D.boundary.turns (D.ownerAdvance i k).succ := by
    dsimp [Energy.Analytic.RadialStrictVoronoiCover.arc]
    ring
  rwa [he] at h

/-- A genuine BB edge bounds the entire short responsibility window from
the first owner's left pin through the last owner's right pin. -/
theorem owner_chord_window_le (i : Fin D.B) (d : ℕ) (hd : d≤7)
    (hedge : voronoiDualGraph D.center (D.boundary.owner i)
      (D.boundary.owner (D.ownerAdvance i d))) :
    D.ownerWindowSum i (d+1)≤(chordArcCap:ℝ) := by
  obtain ⟨hne,p,hp,hq⟩ := hedge
  have hsum := D.ownerWindowSum_upper i (d+1)
  have hcount : ((d+1:ℕ):ℝ)≤8 := by exact_mod_cast (show d+1≤8 by omega)
  have hcap0 : (0:ℝ)≤boundaryArcCap := by norm_num [boundaryArcCap]
  have hm := mul_le_mul_of_nonneg_right hcount hcap0
  have hnonneg := D.ownerWindowSum_nonneg i (d+1)
  have h := D.chord_window_arc_le hp hq
    (lo:=D.boundary.turns i.castSucc) (hi:=D.liftedBoundaryTurn i (d+1))
    rfl (D.liftedBoundaryTurn_end i d)
    (by dsimp [liftedBoundaryTurn]; linarith)
    (by dsimp [liftedBoundaryTurn]; linarith)
  simpa [liftedBoundaryTurn] using h

theorem thirteen_chord_window_steps (hB : D.B=13) (i : Fin D.B)
    (d : ℕ) (hd : d≤7)
    (hedge : voronoiDualGraph D.center (D.boundary.owner i)
      (D.boundary.owner (D.ownerAdvance i d))) : d≤1 := by
  by_contra! hbad
  have hu := D.owner_chord_window_le i d hd hedge
  have hl := D.ownerWindowSum_lower (Or.inl hB) i (show d+1≤D.B by omega)
  have hrest : D.B-(d+1)≤10 := by omega
  have hrestR : ((D.B-(d+1):ℕ):ℝ)≤10 := by exact_mod_cast hrest
  have hm := mul_le_mul_of_nonneg_right hrestR
    (show 0≤DiskCovering.N22.Lower.Residual.arcCap by norm_num [DiskCovering.N22.Lower.Residual.arcCap])
  norm_num [DiskCovering.N22.Lower.Residual.arcCap,chordArcCap] at hu hl hm
  linarith

theorem fourteen_chord_window_steps (hB : D.B=14) (i : Fin D.B)
    (d : ℕ) (hd : d≤7)
    (hedge : voronoiDualGraph D.center (D.boundary.owner i)
      (D.boundary.owner (D.ownerAdvance i d))) : d≤2 := by
  by_contra! hbad
  have hu := D.owner_chord_window_le i d hd hedge
  have hl := D.ownerWindowSum_lower (Or.inr hB) i (show d+1≤D.B by omega)
  have hrest : D.B-(d+1)≤10 := by omega
  have hrestR : ((D.B-(d+1):ℕ):ℝ)≤10 := by exact_mod_cast hrest
  have hm := mul_le_mul_of_nonneg_right hrestR
    (show 0≤DiskCovering.N22.Lower.Residual.arcCap by norm_num [DiskCovering.N22.Lower.Residual.arcCap])
  norm_num [DiskCovering.N22.Lower.Residual.arcCap,chordArcCap] at hu hl hm
  linarith

/-- B=13 has no nonboundary owner-owner chord. -/
theorem thirteen_owner_edge_adjacent (hB : D.B=13) (i j : Fin D.B)
    (hedge : voronoiDualGraph D.center (D.boundary.owner i) (D.boundary.owner j)) :
    D.boundary.next i=j ∨ D.boundary.next j=i := by
  have hij : i≠j := fun h => hedge.1 (congrArg D.boundary.owner h)
  obtain ⟨d,hd,hforward | hback⟩ := short_rotation_between D.B (Or.inl hB) i j hij
  · change D.ownerAdvance i d.val=j at hforward
    have hedge' : voronoiDualGraph D.center (D.boundary.owner i)
        (D.boundary.owner (D.ownerAdvance i d.val)) := by simpa only [hforward] using hedge
    have hsmall := D.thirteen_chord_window_steps hB i d.val (by omega) hedge'
    have hd1 : d.val=1 := by omega
    left
    simpa [hd1,D.ownerAdvance_one] using hforward
  · change D.ownerAdvance j d.val=i at hback
    have hedge' : voronoiDualGraph D.center (D.boundary.owner j)
        (D.boundary.owner (D.ownerAdvance j d.val)) := by
      simpa only [hback] using voronoiDualGraph_symmetric D.center hedge
    have hsmall := D.thirteen_chord_window_steps hB j d.val (by omega) hedge'
    have hd1 : d.val=1 := by omega
    right
    simpa [hd1,D.ownerAdvance_one] using hback

/-- B=14 permits only a boundary edge or a chord skipping one owner. -/
theorem fourteen_owner_edge_short (hB : D.B=14) (i j : Fin D.B)
    (hedge : voronoiDualGraph D.center (D.boundary.owner i) (D.boundary.owner j)) :
    D.boundary.next i=j ∨ D.boundary.next j=i ∨
      D.boundary.next (D.boundary.next i)=j ∨
      D.boundary.next (D.boundary.next j)=i := by
  have hij : i≠j := fun h => hedge.1 (congrArg D.boundary.owner h)
  obtain ⟨d,hd,hforward | hback⟩ := short_rotation_between D.B (Or.inr hB) i j hij
  · change D.ownerAdvance i d.val=j at hforward
    have hedge' : voronoiDualGraph D.center (D.boundary.owner i)
        (D.boundary.owner (D.ownerAdvance i d.val)) := by simpa only [hforward] using hedge
    have hsmall := D.fourteen_chord_window_steps hB i d.val (by omega) hedge'
    have hd12 : d.val=1 ∨ d.val=2 := by omega
    rcases hd12 with hd1 | hd2
    · exact Or.inl (by simpa [hd1,D.ownerAdvance_one] using hforward)
    · exact Or.inr (Or.inr (Or.inl (by
        simpa [hd2,D.ownerAdvance_two] using hforward)))
  · change D.ownerAdvance j d.val=i at hback
    have hedge' : voronoiDualGraph D.center (D.boundary.owner j)
        (D.boundary.owner (D.ownerAdvance j d.val)) := by
      simpa only [hback] using voronoiDualGraph_symmetric D.center hedge
    have hsmall := D.fourteen_chord_window_steps hB j d.val (by omega) hedge'
    have hd12 : d.val=1 ∨ d.val=2 := by omega
    rcases hd12 with hd1 | hd2
    · exact Or.inr (Or.inl (by simpa [hd1,D.ownerAdvance_one] using hback))
    · exact Or.inr (Or.inr (Or.inr (by
        simpa [hd2,D.ownerAdvance_two] using hback)))

end StrictVoronoiCover


end
end DiskCovering.N22.Lower.Classification
