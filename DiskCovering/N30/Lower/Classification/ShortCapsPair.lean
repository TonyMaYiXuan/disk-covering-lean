module

public import DiskCovering.N30.Lower.Classification.ShortCapsPrice

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.ShortSeparator
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- A span-one bridge cuts an original single Voronoi face. The original irredundant
cover excludes any site in the interior of that triangle. -/
theorem one_step_face {i : Fin D.B} (P : Bridge D i (path D i 1)) :
    ∃ f : D.Face, f.val = {D.boundary.owner i, D.boundary.owner (path D i 1), P.middle} := by
  have h : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i 1)) := by
    rw [show path D i 1 = D.boundary.next i from path_step D i 0]
    exact (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent D.boundary)
      ((by decide : 2 ≤ 7).trans (D.boundary.seven_le_count D.normalizedCover D.rho_half)) i
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
    D.prepared.private_points h P.right.symm P.left.symm

def steps (i : Fin D.B) (k : ℕ) : Finset (Fin D.B) := (Finset.range k).image (path D i)

theorem path_injOn (i : Fin D.B) {k : ℕ} (hk : k ≤ D.B) :
    Set.InjOn (path D i) (Finset.range k : Finset ℕ) := by
  let _ := i.neZero
  have shift (j : Fin D.B) : path D i j.val = j+i := by
    apply Fin.ext
    rw [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_add,Nat.add_comm i.val]
  intro a ha b hb he
  let u : Fin D.B := ⟨a,(Finset.mem_range.mp ha).trans_le hk⟩
  let v : Fin D.B := ⟨b,(Finset.mem_range.mp hb).trans_le hk⟩
  have hc : u+i = v+i := (shift u).symm.trans (he.trans (shift v))
  exact congrArg Fin.val (add_right_cancel hc)

theorem steps_card (i : Fin D.B) {k : ℕ} (hk : k ≤ D.B) : (steps D i k).card = k := by
  rw [steps,Finset.card_image_of_injOn (path_injOn D i hk),Finset.card_range]

def edgeTurn (j : Fin D.B) := DiskCovering.Geometry.Basic.SignedAngle.value (D.center (D.boundary.owner j))
  (D.center (D.boundary.owner (D.boundary.next j)))

def edgeCross (j : Fin D.B) := cross (D.center (D.boundary.owner j))
  (D.center (D.boundary.owner (D.boundary.next j)))

theorem steps_turn {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) (hB : k ≤ D.B)
    (hk : k ≤ 11) (hU : D.rho < upperRadius) :
    (∑ j ∈ steps D i k, edgeTurn D j) = DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i k) := by
  have h := no_jump D hU hk P
  unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» DiskCovering.Geometry.Basic.SignedAngle.turn at h
  rw [←Finset.sum_div] at h
  have h' := (div_left_inj₀ (by positivity : 2*Real.pi ≠ 0)).mp h
  rw [steps,Finset.sum_image (path_injOn D i hB)]
  simpa only [point,path_step,edgeTurn] using h'

def outsidePair (i j : Fin D.B) (a b : ℕ) : Finset (Fin D.B) :=
  Finset.univ \ (steps D i a ∪ steps D j b)

/-- The same two-endpoint payment with the actual number of residual owner
edges retained. Its area credit increases when fewer than ten edges remain. -/
theorem double_floor {i j : Fin D.B} {a b : ℕ} (P : Bridge D i (path D i a))
    (Q : Bridge D j (path D j b)) (ha : a≤D.B ∧ a≤11) (hb : b≤D.B ∧ b≤11)
    (hdis : Disjoint (steps D i a) (steps D j b)) (hU : D.rho<upperRadius) :
    32*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)+(10-((outsidePair D i j a b).card:ℝ))*0.2479 <
      (∑ t ∈ outsidePair D i j a b, edgeCross D t) +
        (cross (point D i 0) (D.center P.middle) + cross (D.center P.middle) (point D i a)) +
        (cross (point D j 0) (D.center Q.middle) + cross (D.center Q.middle) (point D j b)) := by
  let S:=outsidePair D i j a b
  have h₀ := DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ t,edgeTurn D t/(2*Real.pi))=1 at h₀
  rw [←Finset.sum_div] at h₀
  have hfull : ∑ t,edgeTurn D t=2*Real.pi := by
    simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi ≠ 0)).mp h₀
  have hpartition := Finset.sum_sdiff (Finset.subset_univ (steps D i a ∪ steps D j b)) (f:=edgeTurn D)
  rw [Finset.sum_union hdis,steps_turn D P ha.1 ha.2 hU,
    steps_turn D Q hb.1 hb.2 hU,hfull] at hpartition
  change (∑ t∈S,edgeTurn D t) +
    (DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i a)+DiskCovering.Geometry.Basic.SignedAngle.value (point D j 0) (point D j b)) =
    2*Real.pi at hpartition
  have hcheck : DiskCovering.N30.Lower.Classification.AngleSupport.check Price.double.slope Price.double.intercept 16 0 (1/2) = true := by
    have hw := (Bool.and_eq_true_iff.mp Price.double_accepted).1
    exact (Bool.and_eq_true_iff.mp hw).2
  have heach (v : Fin D.B) : (1.39:ℝ)*edgeTurn D v ≤ edgeCross D v + 0.2479 := by
    obtain ⟨hg,hh,h1,hgeo,hcross⟩ := switch_angle_budget D hU v
    have h := DiskCovering.N30.Lower.Classification.AngleSupport.affine_support hcheck (by norm_num [Price.double])
      (by norm_num [Price.double]) hg hh h1 hgeo
    rw [←hcross] at h
    norm_num [Price.double,edgeCross,edgeTurn] at h ⊢
    exact h
  have hsum := Finset.sum_le_sum (s:=S) (fun v _ => heach v)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  have hp := Price.endpoint_floor D P hU Price.double_accepted
  have hq := Price.endpoint_floor D Q hU Price.double_accepted
  change (Price.double.faces:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) < ((Price.double.slope:ℝ)*
    (2*Real.pi*(Price.double.turnShare:ℝ)-DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i a))) -
    (Price.double.edges:ℝ)*(Price.double.intercept:ℝ) + cross (point D i 0) (D.center P.middle) +
    cross (D.center P.middle) (point D i a) at hp
  change (Price.double.faces:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) < ((Price.double.slope:ℝ)*
    (2*Real.pi*(Price.double.turnShare:ℝ)-DiskCovering.Geometry.Basic.SignedAngle.value (point D j 0) (point D j b))) -
    (Price.double.edges:ℝ)*(Price.double.intercept:ℝ) + cross (point D j 0) (D.center Q.middle) +
    cross (D.center Q.middle) (point D j b) at hq
  norm_num [Price.double] at hp hq
  change 32*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)+(10-(S.card:ℝ))*0.2479 < (∑ t∈S,edgeCross D t) + _ + _
  linarith only [hp,hq,hsum,hpartition]

/-- Price two disjoint span-three arcs on one actual sixteen-owner cycle. The intermediate
nonowners and endpoint gaps may be different, and the outer arcs may share endpoints. -/
theorem two_three_price {i j : Fin D.B} (P : Bridge D i (path D i 3))
    (Q : Bridge D j (path D j 3)) (hB : D.B=16)
    (hdis : Disjoint (steps D i 3) (steps D j 3)) (hU : D.rho < upperRadius) :
    32*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) <
      (∑ t ∈ outsidePair D i j 3 3, edgeCross D t) +
        (cross (point D i 0) (D.center P.middle) + cross (D.center P.middle) (point D i 3)) +
        (cross (point D j 0) (D.center Q.middle) + cross (D.center Q.middle) (point D j 3)) := by
  let S := outsidePair D i j 3 3
  have hk : 3 ≤ D.B := by omega
  have hcard : S.card=10 := by
    dsimp only [S,outsidePair]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint hdis,steps_card D i hk,steps_card D j hk,hB]
  have paid:=double_floor D P Q ⟨hk,by decide⟩ ⟨hk,by decide⟩ hdis hU
  change 32*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)+(10-(S.card:ℝ))*0.2479 < _ at paid
  simpa only [hcard,Nat.cast_ofNat,sub_self,zero_mul,add_zero] using paid

end
end DiskCovering.N30.Lower.Classification.ShortCaps
