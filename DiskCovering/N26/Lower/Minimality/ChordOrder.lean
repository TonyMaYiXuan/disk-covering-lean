module

public import DiskCovering.N26.Lower.Minimality.EarRows
public import DiskCovering.N26.Lower.Geometry.RadialBoundarySwitches
public import DiskCovering.Geometry.Basic.PrincipalAngleLift
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling
meta import DiskCovering.N26.Lower.Minimality.EarRows
meta import DiskCovering.N26.Lower.Geometry.RadialBoundarySwitches
meta import DiskCovering.Geometry.Basic.PrincipalAngleLift
meta import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqDist_eq)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open DiskCovering.N26.Lower.Minimality.EndpointPrices DiskCovering.N26.Lower.Minimality.EarRows DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.Wheel.PolarChordDistance
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices Energy.SupportCapacity.SupportCapacityGeometry
open scoped Classical BigOperators
noncomputable section

def shift {b : ℕ} (i : Fin b) (k : ℕ) := (finRotate b)^[k] i

def segment {b : ℕ} (i : Fin b) (k : ℕ) : Finset (Fin b) := (Finset.range k).image (shift i)

private theorem shift_inj {b : ℕ} {i : Fin b} {k : ℕ} (hk : k ≤ b) :
    Set.InjOn (shift i) (↑(Finset.range k) : Set ℕ) := by
  intro a ha v hv eqv
  have ha' : a<b := lt_of_lt_of_le (Finset.mem_range.mp ha) hk
  have hv' : v<b := lt_of_lt_of_le (Finset.mem_range.mp hv) hk
  have he : rotateAt i (⟨a,ha'⟩ : Fin b) = rotateAt i (⟨v,hv'⟩ : Fin b) := eqv
  exact congrArg Fin.val ((rotateAt_bijective i).1 he)

theorem segment_card {b : ℕ} (i : Fin b) (k : ℕ) (hk : k≤b) : (segment i k).card=k := by
  rw [segment,Finset.card_image_of_injOn (shift_inj hk),Finset.card_range]

theorem segment_sum {b : ℕ} (v : Fin b → ℝ) (i : Fin b) (k : ℕ) (hk : k≤b) :
    (∑ j ∈ segment i k,v j)=∑ l ∈ Finset.range k,v (shift i l) :=
  Finset.sum_image (shift_inj hk)

theorem shift_succ {n : ℕ} {d : Fin n → Point} (B : BoundaryCycle d) (i : Fin B.count) (k : ℕ) :
    shift i (k+1) = B.next (shift i k) := by
  rw [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate B)]
  exact Function.iterate_succ_apply' _ _ _

theorem normalized_chord_from_positive {n : ℕ} {d : Fin n → Point} (B : BoundaryCycle d)
    (positive : ∀ j,0<length (d (B.owner j))) (i : Fin B.count) {k : ℕ} (hk : k≤B.count) :
    let δ := ∑ j ∈ segment i k, θ B j
    sqDist (d (B.owner i)) (d (B.owner (shift i k)))/workingUpper^2 =
      (r B i)^2+(r B (shift i k))^2 - 2*r B i*r B (shift i k)*Real.cos δ := by
  let p := fun t => d (B.owner (shift i t))
  have hp (t : ℕ) : 0 < length (p t) := positive (shift i t)
  let L := DiskCovering.Geometry.Basic.PrincipalAngleLift.actual (n := k) p (fun t _ => hp t)
  have hsum := L.total
  have hδ : 2*Real.pi*(L.angle k-L.angle 0) = ∑ j ∈ segment i k, θ B j := by
    rw [hsum,segment_sum _ _ _ hk]
    unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix»
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [p,DiskCovering.Geometry.Basic.SignedAngle.turn,θ]
    rw [shift_succ B]
    field_simp [Real.pi_ne_zero]
  let u := length (p 0)
  let v := length (p k)
  have hdist : sqDist (p 0) (p k)=u^2+v^2-2*(u*v*Real.cos (∑ j ∈ segment i k,θ B j)) := by
    have hx := L.polar 0 (Nat.zero_le _)
    have hy := L.polar k le_rfl
    rw [sqDist_eq,hx,hy,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,←mul_sub,hδ]
  change sqDist (p 0) (p k)/workingUpper^2 = (u/workingUpper)^2+(v/workingUpper)^2-
    2*(u/workingUpper)*(v/workingUpper)*Real.cos (∑ j ∈ segment i k,θ B j)
  rw [hdist]
  field_simp [workingUpper_pos.ne']

theorem normalized_chord_eq {n : ℕ} {d : Fin n → Point} (B : BoundaryCycle d)
    (h : NormalizedCover d workingUpper) (i : Fin B.count) {k : ℕ} (hk : k≤B.count) :
    let δ := ∑ j ∈ segment i k, θ B j
    sqDist (d (B.owner i)) (d (B.owner (shift i k)))/workingUpper^2 =
      (r B i)^2+(r B (shift i k))^2 - 2*r B i*r B (shift i k)*Real.cos δ := by
  apply normalized_chord_from_positive B _ i hk
  intro t
  exact lt_of_lt_of_le (by norm_num [workingUpper])
    (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far h.covering ((B.owner_range _).2 ⟨t,rfl⟩))

theorem face_chord_le {n : ℕ} {d : Fin n → Point} (h : NormalizedCover d workingUpper)
    (f : VoronoiFace d) {i j : Fin n} (hi : i∈f.val) (hj : j∈f.val) :
    sqDist (d i) (d j)/workingUpper^2≤4 := by
  have bounds (v) (hv : v∈f.val) := cell_distance_le h.covering (f.witness_mem h.no_three_collinear v hv)
  have hh := edgeLength_le_of_common_disk workingUpper_pos.le (bounds i hi) (bounds j hj)
  have hs := mul_self_le_mul_self (length_nonneg _) hh
  have eq : (edgeLength (d i) (d j))^2 = sqDist (d i) (d j) := length_sq _
  apply (div_le_iff₀ (sq_pos_of_pos workingUpper_pos)).2
  rw [←eq,pow_two]
  exact hs.trans_eq (by ring)

/-- Any two original boundary labels that meet in an actual Voronoi triangle
are separated by no more than two original edges in one cyclic direction. -/
theorem two_steps_from_resources {n : ℕ} {d : Fin n → Point} (B : BoundaryCycle d)
    (total : (∑ i,θ B i)=2*Real.pi) (nonneg : ∀ i,0≤θ B i)
    (positive : ∀ i,0<length (d (B.owner i))) (bounds : ∀ i,(q:ℝ)-1≤r B i)
    (smallSegment : ∀ S : Finset (Fin B.count), (∑ j∈S,θ B j)≤63/100 → S.card≤2)
    (i : Fin B.count) {k : ℕ} (hk : k≤B.count)
    (short : sqDist (d (B.owner i)) (d (B.owner (shift i k)))/workingUpper^2≤4) :
    k≤2 ∨ B.count-k≤2 := by
  let S := segment i k
  let T := Finset.univ \ S
  let P := fun j => θ B j
  let δ := ∑ j∈S,P j
  let η := ∑ j∈T,P j
  have hpositive : 0 ≤ δ := Finset.sum_nonneg (fun j _ => nonneg j)
  have epositive : 0 ≤ η := Finset.sum_nonneg (fun j _ => nonneg j)
  have ht : η+δ=2*Real.pi := (Finset.sum_sdiff (f := P) (Finset.subset_univ S)).trans total
  have dist : (r B i)^2+(r B (shift i k))^2-2*r B i*r B (shift i k)*Real.cos δ ≤ 4 := by
    rw [←normalized_chord_from_positive B positive i hk]
    exact short
  have uu := bounds i
  have vv := bounds (shift i k)
  by_cases hd : δ ≤ Real.pi
  · left
    have small := chord_short_span uu vv ⟨hpositive,hd⟩ dist
    simpa only [S,segment_card i k hk] using smallSegment S small
  · right
    have he : Real.cos η = Real.cos δ := by
      rw [show η=2*Real.pi-δ by linarith,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
      ring
    rw [←he] at dist
    have small := chord_short_span uu vv ⟨epositive,(by linarith : η≤Real.pi)⟩ dist
    have hh := smallSegment T small
    change (Finset.univ \ S).card ≤ 2 at hh
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin] at hh
    exact segment_card i k hk ▸ hh

theorem two_steps_of_segment_budget {n : ℕ} {d : Fin n → Point} (B : BoundaryCycle d)
    (h : NormalizedCover d workingUpper)
    (smallSegment : ∀ S : Finset (Fin B.count), (∑ j∈S,θ B j)≤63/100 → S.card≤2)
    (i : Fin B.count) {k : ℕ} (hk : k≤B.count)
    (short : sqDist (d (B.owner i)) (d (B.owner (shift i k)))/workingUpper^2≤4) :
    k≤2 ∨ B.count-k≤2 := by
  apply two_steps_from_resources B (sum_actual_angles B h) (θ_nonneg B h) _ (fun j => (r_mem B h j).1)
    smallSegment i hk short
  intro j
  exact lt_of_lt_of_le (by norm_num [workingUpper])
    (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far h.covering ((B.owner_range _).2 ⟨j,rfl⟩))

/-- Any two original boundary labels that meet in an actual Voronoi triangle
are separated by no more than two original edges in one cyclic direction. -/
theorem face_chord_two_steps {n : ℕ} {d : Fin n → Point} (B : BoundaryCycle d)
    (h : NormalizedCover d workingUpper) (hn : n≤25) (hb : B.count=15 ∨ B.count=16)
    (f : VoronoiFace d) (i : Fin B.count) {k : ℕ} (hk : k≤B.count)
    (hi : B.owner i∈f.val) (hj : B.owner (shift i k)∈f.val) :
    k≤2 ∨ B.count-k≤2 := by
  exact two_steps_of_segment_budget B h (at_most_two_small B h hn hb) i hk (face_chord_le h f hi hj)

def inTwo {b : ℕ} (i j : Fin b) : Prop :=
  (j.val+b-i.val)%b ≤ 2 ∨ b-(j.val+b-i.val)%b ≤ 2

instance decidableInTwo {b : ℕ} (i j : Fin b) : Decidable (inTwo i j) := by
  unfold inTwo
  infer_instance

private theorem two_iff {n : ℕ} {d : Fin n → Point} (B : BoundaryCycle d)
    (h : NormalizedCover d workingUpper) (hn : n≤25) (hb : B.count=15 ∨ B.count=16)
    (f : VoronoiFace d) (i j : Fin B.count) (hi : B.owner i∈f.val) (hj : B.owner j∈f.val) : inTwo i j := by
  let k := (j.val+B.count-i.val)%B.count
  have hk : k<B.count := Nat.mod_lt _ B.count_pos
  have hs : shift i k=j := by
    apply Fin.ext
    rw [shift,finRotate_iterate_val]
    dsimp only [k]
    rw [Nat.add_mod_mod]
    have he : i.val+(j.val+B.count-i.val)=B.count+j.val := by have := i.isLt; omega
    rw [he,Nat.add_mod]
    simp [Nat.mod_eq_of_lt j.isLt]
  apply face_chord_two_steps B h hn hb f i hk.le hi
  rwa [hs]

private theorem triangle15 :
    ∀ i j k : Fin 15, i ≠ j → i ≠ k → j ≠ k →
      inTwo i j → inTwo j k → inTwo k i →
      ∃ a : Fin 15, {i,j,k} = ({a,finRotate 15 a,finRotate 15 (finRotate 15 a)} : Finset (Fin 15)) := by
  native_decide

private theorem triangle16 :
    ∀ i j k : Fin 16, i ≠ j → i ≠ k → j ≠ k →
      inTwo i j → inTwo j k → inTwo k i →
      ∃ a : Fin 16, {i,j,k} = ({a,finRotate 16 a,finRotate 16 (finRotate 16 a)} : Finset (Fin 16)) := by
  native_decide

private theorem triangle14 :
    ∀ i j k : Fin 14, i ≠ j → i ≠ k → j ≠ k →
      inTwo i j → inTwo j k → inTwo k i →
      ∃ a : Fin 14, {i,j,k} = ({a,finRotate 14 a,finRotate 14 (finRotate 14 a)} : Finset (Fin 14)) := by
  native_decide

/-- Every remaining actual owner-only face is literally a single original
three-consecutive-owner ear, even if other ears exist. -/
theorem owner_face_is_single_ear_of_span {n : ℕ} {d : Fin n → Point} (B : BoundaryCycle d)
    (hb : B.count=14 ∨ B.count=15 ∨ B.count=16)
    (f : VoronoiFace d) (hf : ∀ z∈f.val,z∈unitBoundaryCells d)
    (span : ∀ i j, B.owner i∈f.val → B.owner j∈f.val → inTwo i j) :
    ∃ i, f.val={B.owner i,B.owner (B.next i),B.owner (B.next (B.next i))} := by
  let idx := fun k : Fin 3 => ((B.owner_range (f.labels k)).mp (hf _ (f.labels_mem k))).choose
  have eq (k : Fin 3) : B.owner (idx k)=f.labels k := ((B.owner_range _).mp (hf _ (f.labels_mem k))).choose_spec
  have distinct : Function.Injective idx := by
    intro i j h
    exact f.labels.injective (by rw [←eq i,←eq j,h])
  have mem (k : Fin 3) : B.owner (idx k)∈f.val := by rw [eq k]; exact f.labels_mem k
  have ht (i j : Fin 3) := span (idx i) (idx j) (mem i) (mem j)
  have finite {b : ℕ} (H : b=14 ∨ b=15 ∨ b=16) (i j k : Fin b) :
      i ≠ j → i ≠ k → j ≠ k → inTwo i j → inTwo j k → inTwo k i →
      ∃ a, {i,j,k}=({a,finRotate b a,finRotate b (finRotate b a)} : Finset (Fin b)) := by
    rcases H with rfl|rfl|rfl
    · exact triangle14 i j k
    · exact triangle15 i j k
    · exact triangle16 i j k
  obtain ⟨a,rows⟩ := finite hb (idx 0) (idx 1) (idx 2) (distinct.ne (by decide))
    (distinct.ne (by decide)) (distinct.ne (by decide)) (ht 0 1) (ht 1 2) (ht 2 0)
  refine ⟨a,?_⟩
  have id : f.val={B.owner (idx 0),B.owner (idx 1),B.owner (idx 2)} := by
    rw [eq,eq,eq]
    ext z
    simpa only [Finset.mem_insert,Finset.mem_singleton] using f.mem_iff_labels z
  have outer := congrArg (Finset.image B.owner) rows
  simp only [Finset.image_insert,Finset.image_singleton] at outer
  simpa only [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate B)] using id.trans outer

/-- Every remaining actual owner-only face is literally a single original
three-consecutive-owner ear, even if other ears exist. -/
theorem owner_face_is_single_ear {n : ℕ} {d : Fin n → Point} (B : BoundaryCycle d)
    (h : NormalizedCover d workingUpper) (hn : n≤25) (hb : B.count=15 ∨ B.count=16)
    (f : VoronoiFace d) (hf : ∀ z∈f.val,z∈unitBoundaryCells d) :
    ∃ i, f.val={B.owner i,B.owner (B.next i),B.owner (B.next (B.next i))} := by
  exact owner_face_is_single_ear_of_span B (Or.inr hb) f hf (two_iff B h hn hb f)

end
end DiskCovering.N26.Lower.Minimality
