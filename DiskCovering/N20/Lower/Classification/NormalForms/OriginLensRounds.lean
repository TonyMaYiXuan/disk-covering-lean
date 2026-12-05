module

public import DiskCovering.N20.Lower.Classification.NormalForms.OriginLensPropagation

meta import DiskCovering.Basic
meta import DiskCovering.Energy.Graph.Force
meta import DiskCovering.Geometry.Wheel.DirectArcArea
meta import DiskCovering.Geometry.Wheel.TwoDiskArcCalculus
meta import DiskCovering.Geometry.Wheel.TwoDiskViewCalculus
meta import DiskCovering.Geometry.Wheel.WheelAnchor
meta import DiskCovering.Geometry.Wheel.WheelArcCalculus
meta import DiskCovering.Geometry.Wheel.WheelAreaCalculus
meta import DiskCovering.Geometry.Wheel.WheelPriceSupport
meta import DiskCovering.Geometry.Wheel.WheelScalarAlgebra
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Geometry.Basic.CoverStability
meta import DiskCovering.Geometry.Basic.GeneralPosition
meta import DiskCovering.Geometry.Basic.Irredundant
meta import DiskCovering.Geometry.Basic.Normalization
meta import DiskCovering.Geometry.Basic.Planar
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.Geometry.Basic.PreparedCover
meta import DiskCovering.Geometry.Basic.Projection
meta import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.Geometry.Basic.VectorAngle
meta import DiskCovering.Geometry.CentralPatch.StarBoundaryCover
meta import DiskCovering.Geometry.Circle.CircleArcConvexity
meta import DiskCovering.Geometry.Circle.CircleCenterBranch
meta import DiskCovering.Geometry.Circle.CircleSampleCount
meta import DiskCovering.Geometry.Circle.CircleTriangleSine
meta import DiskCovering.Geometry.Circle.CircularCap
meta import DiskCovering.Geometry.Circle.ClippedChord
meta import DiskCovering.Geometry.Circle.ThreeNeighborDisks
meta import DiskCovering.Geometry.FiniteComplex.FiniteConvexEuler
meta import DiskCovering.Geometry.FiniteComplex.FiniteConvexValuation
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking
meta import DiskCovering.Geometry.Radial.BoundaryArcCapacity
meta import DiskCovering.Geometry.Radial.BoundaryDirectionCap
meta import DiskCovering.Geometry.Radial.RadialArcCapacity
meta import DiskCovering.Geometry.Radial.RadialBoundaryArc
meta import DiskCovering.Geometry.Radial.RadialBoundaryCycle
meta import DiskCovering.Geometry.Radial.RadialBoundaryPartition
meta import DiskCovering.Geometry.Radial.RadialBoundaryRegularity
meta import DiskCovering.Geometry.Radial.RadialBoundaryVertices
meta import DiskCovering.Geometry.Radial.RadialCapCore
meta import DiskCovering.Geometry.Radial.RadialCycleNeighbors
meta import DiskCovering.Geometry.Radial.RadialFaceExtension
meta import DiskCovering.Geometry.Radial.RadialNormalization
meta import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
meta import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
meta import DiskCovering.Geometry.UnitDiskVoronoi.Cells
meta import DiskCovering.Geometry.UnitDiskVoronoi.Circle
meta import DiskCovering.Geometry.UnitDiskVoronoi.Edges
meta import DiskCovering.Geometry.UnitDiskVoronoi.Euler
meta import DiskCovering.Geometry.UnitDiskVoronoi.Faces
meta import DiskCovering.Geometry.UnitDiskVoronoi.Graph
meta import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
meta import DiskCovering.Geometry.UnitDiskVoronoi.OwnerIntervals
meta import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi
meta import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
meta import DiskCovering.Geometry.Wheel.TouchingTwoDiskArc
meta import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
meta import DiskCovering.Geometry.Wheel.UnitArcView
meta import DiskCovering.Geometry.Wheel.WheelTriangleGeometry
meta import DiskCovering.N20.Lower.Classification.ActualEntrance
meta import DiskCovering.N20.Lower.Classification.CentralSix
meta import DiskCovering.N20.Lower.Classification.LiteralTransport
meta import DiskCovering.N20.Lower.Classification.NormalForms.OriginLens
meta import DiskCovering.N20.Lower.Classification.NormalForms.OriginLensPropagation
meta import DiskCovering.N20.Lower.Forest.ArcCaps
meta import DiskCovering.N20.Lower.Forest.Domain
meta import DiskCovering.N20.Lower.Forest.ForceBuilder
meta import DiskCovering.N20.Lower.Forest.ForceCertificate
meta import DiskCovering.N20.Lower.Forest.ForceSoundness
meta import DiskCovering.N20.Lower.Forest.Network
meta import DiskCovering.N20.Lower.Forest.RawData
meta import DiskCovering.N20.Lower.Forest.RawTreeAdapter
meta import DiskCovering.N20.Lower.Forest.Transport
meta import DiskCovering.N20.Lower.Forest.Tree
meta import DiskCovering.N20.Lower.Forest.WeightedForce

@[expose] public section

/-! Soundness of every original endpoint-cap and common-origin propagation
round.  All matrices bound the same actual phase vector. Integer lifts of
its endpoints refer to one common origin-disk phase, so a short/long choice
is justified geometrically before an edge is added to the difference graph.
-/

namespace DiskCovering.N20.Classification.NormalForms.OriginLens

open Forest
noncomputable section

def width (B : ℕ) (theta : ℕ → ℝ) (o : ℕ) : ℝ :=
  theta o-theta (previous B o)+(if o=0 then 1 else 0)

theorem previous_lt {B : ℕ} (hB : 0 < B) (o : ℕ) : previous B o < B :=
  Nat.mod_lt _ hB

theorem mem_anchorList_iff {B i : ℕ} {ns : List ℕ} :
    i ∈ anchorList B ns ↔ i < B ∧ ∃ o ∈ ns,i=previous B o ∨ i=o := by
  simp [anchorList,List.any_eq_true]

/-- Genuine geometric inequalities retained throughout propagation. The
fields name one phase and the actual endpoint lifts; they contain neither
a successful filter result nor a difference-domain conclusion. -/
structure RoundGeometry (B : ℕ) (ns : List ℕ) (theta : ℕ → ℝ) where
  phase : ℝ
  lift : ℕ → ℝ
  owner_lt : ∀ o ∈ ns,o < B
  ordered : ∀ i,i < B → ∀ j,j < B → i ≤ j →
    0 ≤ theta j-theta i ∧ theta j-theta i ≤ 1
  lift_int : ∀ i ∈ anchorList B ns,∃ k : ℤ,lift i=theta i+(k : ℝ)
  cone : ∀ i ∈ anchorList B ns,2*(D : ℝ)*|lift i-phase| ≤ (CO : ℝ)
  line : ∀ o ∈ ns,∀ i,i=previous B o ∨ i=o → ∀ j : Fin 10,
    2*(D : ℝ)*|lift i-phase|+
      (slopes.getD j.val 0 : ℝ)/1000000*((D : ℝ)*width B theta o) ≤
      10*(intercepts.getD j.val 0 : ℝ)

theorem slopes_nonnegative : ∀ j : Fin 10,0 ≤ slopes.getD j.val 0 := by native_decide

theorem arcLower_sound (B : ℕ) (hB : 0 < B) (M : RawMatrix)
    (theta : ℕ → ℝ) (hM : Realizes B M theta) (o : ℕ) (ho : o < B) :
    (arcLower B M o : ℝ) ≤ (D : ℝ)*width B theta o := by
  have h := hM o ho (previous B o) (previous_lt hB o)
  unfold arcLower width
  by_cases hz : o=0
  · subst o
    simp only [ite_true]
    push_cast
    linarith
  · simp only [hz,ite_false]
    push_cast
    linarith

private theorem le_foldl_min (L : ℝ) (indices : List ℕ) (f : ℕ → ℤ)
    (start : ℤ) (hstart : L ≤ (start : ℝ))
    (hindex : ∀ j ∈ indices,L ≤ (f j : ℝ)) :
    L ≤ (indices.foldl (fun c j => min c (f j)) start : ℤ) := by
  induction indices generalizing start with
  | nil => exact hstart
  | cons j rest ih =>
    apply ih (min start (f j))
    · by_cases hs : start ≤ f j
      · simpa only [min_eq_left hs] using hstart
      · simpa only [min_eq_right (le_of_not_ge hs)] using hindex j (by simp)
    · intro k hk
      exact hindex k (by simp [hk])

theorem endpointCap_sound {B : ℕ} (hB : 0 < B) {ns : List ℕ}
    {theta : ℕ → ℝ} (G : RoundGeometry B ns theta)
    (M : RawMatrix) (hM : Realizes B M theta)
    (o : ℕ) (ho : o ∈ ns) (i : ℕ) (hi : i=previous B o ∨ i=o) :
    2*(D : ℝ)*|G.lift i-G.phase| ≤ (endpointCap (arcLower B M o) : ℝ) := by
  have hoi := G.owner_lt o ho
  have hiB : i < B := by
    rcases hi with rfl | rfl
    · exact previous_lt hB o
    · exact hoi
  have hanchor : i ∈ anchorList B ns := mem_anchorList_iff.mpr ⟨hiB,o,ho,hi⟩
  unfold endpointCap
  apply le_foldl_min _ _ _ _ (G.cone i hanchor)
  intro j hj
  have hj10 : j < 10 := List.mem_range.mp hj
  let k : Fin 10 := ⟨j,hj10⟩
  have hline := G.line o ho i hi k
  have hlower := arcLower_sound B hB M theta hM o hoi
  have hq : (0 : ℝ) ≤ (slopes.getD j 0 : ℝ) := by
    exact_mod_cast slopes_nonnegative k
  have hprod := mul_le_mul_of_nonneg_left hlower hq
  let z : ℤ := intercepts.getD j 0*D-slopes.getD j 0*arcLower B M o
  have hround : z ≤ 1000000*((z+999999)/1000000) := by omega
  have hroundR : (z : ℝ) ≤ 1000000*(((z+999999)/1000000 : ℤ) : ℝ) := by
    exact_mod_cast hround
  have hscaled : 1000000*(2*(D : ℝ)*|G.lift i-G.phase|) ≤ (z : ℝ) := by
    dsimp [z]
    push_cast
    dsimp [k] at hline
    norm_num [D] at hline hprod ⊢
    nlinarith
  have hfinal : 2*(D : ℝ)*|G.lift i-G.phase| ≤
      (((z+999999)/1000000 : ℤ) : ℝ) := by linarith
  exact hfinal

theorem endpointCap_nonnegative {B : ℕ} (hB : 0 < B) {ns : List ℕ}
    {theta : ℕ → ℝ} (G : RoundGeometry B ns theta)
    (M : RawMatrix) (hM : Realizes B M theta) (o : ℕ) (ho : o ∈ ns) :
    0 ≤ endpointCap (arcLower B M o) := by
  have h := endpointCap_sound hB G M hM o ho o (Or.inr rfl)
  have h0 : (0 : ℝ) ≤ 2*(D : ℝ)*|G.lift o-G.phase| := by norm_num [D]
  exact_mod_cast h0.trans h

private theorem endpointCaps_fold_bound (B : ℕ) (M : RawMatrix) (i : ℕ)
    (L : ℝ) (owners : List ℕ) (start : ℤ)
    (hstart : L ≤ (start : ℝ) ∧ start ≤ CO)
    (howners : ∀ o ∈ owners,i=previous B o ∨ i=o →
      L ≤ (endpointCap (arcLower B M o) : ℝ)) :
    L ≤ (owners.foldl (fun c o => if i=previous B o ∨ i=o then
        min c (endpointCap (arcLower B M o)) else c) start : ℤ) ∧
      owners.foldl (fun c o => if i=previous B o ∨ i=o then
        min c (endpointCap (arcLower B M o)) else c) start ≤ CO := by
  induction owners generalizing start with
  | nil => exact hstart
  | cons o rest ih =>
    by_cases hi : i=previous B o ∨ i=o
    · simp only [List.foldl_cons,ite_eq_left hi]
      apply ih (min start (endpointCap (arcLower B M o)))
      · constructor
        · by_cases hs : start ≤ endpointCap (arcLower B M o)
          · simpa only [min_eq_left hs] using hstart.1
          · simpa only [min_eq_right (le_of_not_ge hs)] using howners o (by simp) hi
        · exact (min_le_left _ _).trans hstart.2
      · intro p hp hpi
        exact howners p (by simp [hp]) hpi
    · simp only [List.foldl_cons,ite_eq_right hi]
      exact ih start hstart (fun p hp hpi => howners p (by simp [hp]) hpi)

theorem endpointCaps_sound {B : ℕ} (hB : 0 < B) {ns : List ℕ}
    {theta : ℕ → ℝ} (G : RoundGeometry B ns theta)
    (M : RawMatrix) (hM : Realizes B M theta)
    (i : ℕ) (hi : i ∈ anchorList B ns) :
    2*(D : ℝ)*|G.lift i-G.phase| ≤ (endpointCaps B ns M i : ℝ) ∧
      0 ≤ endpointCaps B ns M i ∧ endpointCaps B ns M i ≤ CO := by
  have h := endpointCaps_fold_bound B M i (2*(D : ℝ)*|G.lift i-G.phase|)
    ns CO ⟨G.cone i hi,le_rfl⟩ (fun o ho hio => endpointCap_sound hB G M hM o ho i hio)
  have hzero : (0 : ℝ) ≤ 2*(D : ℝ)*|G.lift i-G.phase| := by norm_num [D]
  exact ⟨h.1,by exact_mod_cast hzero.trans h.1,h.2⟩

theorem tighteningPairs_mem {anchors : List ℕ} {i j : ℕ}
    (hp : anchors.Pairwise (· < ·)) (h : (i,j) ∈ tighteningPairs anchors) :
    i ∈ anchors ∧ j ∈ anchors ∧ i < j := by
  induction anchors with
  | nil => simp [tighteningPairs] at h
  | cons a tail ih =>
    obtain ⟨hfirst,htail⟩ := List.pairwise_cons.mp hp
    simp only [tighteningPairs,List.mem_append,List.mem_map] at h
    rcases h with ⟨b,hb,he⟩ | h
    · have ha : a=i := congrArg Prod.fst he
      have hb' : b=j := congrArg Prod.snd he
      subst i
      subst j
      exact ⟨by simp,by simp [hb],hfirst b hb⟩
    · obtain ⟨hi,hj,hij⟩ := ih htail h
      exact ⟨by simp [hi],by simp [hj],hij⟩

theorem anchorList_pairwise (B : ℕ) (ns : List ℕ) :
    (anchorList B ns).Pairwise (· < ·) := by
  exact (List.pairwise_lt_range (n := B)).filter _

/-- The two alternatives come from integral lifts of the same endpoints.
The lower and upper branches are therefore alternatives for one physical
phase difference, not independent interval selections. -/
theorem endpoint_pair_alternative {theta : ℕ → ℝ} {lift : ℕ → ℝ} {z : ℝ}
    {i j : ℕ} {ci cj : ℤ}
    (hi : ∃ k : ℤ,lift i=theta i+(k : ℝ))
    (hj : ∃ k : ℤ,lift j=theta j+(k : ℝ))
    (hci : 2*(D : ℝ)*|lift i-z| ≤ (ci : ℝ))
    (hcj : 2*(D : ℝ)*|lift j-z| ≤ (cj : ℝ)) :
    (D : ℝ)*(theta j-theta i) ≤ (((ci+cj+1)/2 : ℤ) : ℝ) ∨
      (D : ℝ)*(1-(theta j-theta i)) ≤ (((ci+cj+1)/2 : ℤ) : ℝ) := by
  obtain ⟨ki,hki⟩ := hi
  obtain ⟨kj,hkj⟩ := hj
  let c : ℤ := (ci+cj+1)/2
  have hr : ci+cj ≤ 2*c := by dsimp [c]; omega
  have hrR : (ci : ℝ)+(cj : ℝ) ≤ 2*(c : ℝ) := by exact_mod_cast hr
  have htri := abs_sub_le (lift j) z (lift i)
  rw [abs_sub_comm z (lift i)] at htri
  have hscaled : (D : ℝ)*|lift j-lift i| ≤ (c : ℝ) := by
    have hD : (0 : ℝ) < (D : ℝ) := by norm_num [D]
    nlinarith [hci,hcj,hrR,htri]
  have hlo : -(c : ℝ) ≤ (D : ℝ)*(lift j-lift i) := by
    have h := neg_abs_le (lift j-lift i)
    have hm := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (D : ℝ) by norm_num [D])
    linarith
  have hhi : (D : ℝ)*(lift j-lift i) ≤ (c : ℝ) := by
    have h := le_abs_self (lift j-lift i)
    have hm := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (D : ℝ) by norm_num [D])
    linarith
  rw [hki,hkj] at hlo hhi
  by_cases hk : ki ≤ kj
  · left
    have hkR : (ki : ℝ) ≤ (kj : ℝ) := by exact_mod_cast hk
    norm_num [D] at hhi ⊢
    linarith
  · right
    have hkR : (kj : ℝ)+1 ≤ (ki : ℝ) := by exact_mod_cast (by omega : kj+1 ≤ ki)
    norm_num [D] at hlo ⊢
    linarith

theorem pairEdges_sound {B : ℕ} (hB : 0 < B) {ns : List ℕ}
    {theta : ℕ → ℝ} (G : RoundGeometry B ns theta)
    (M : RawMatrix) (hM : Realizes B M theta)
    (i j : ℕ) (hi : i ∈ anchorList B ns) (hj : j ∈ anchorList B ns) :
    ∃ edges,pairEdges M (endpointCaps B ns M) (i,j)=some edges ∧
      ∀ e ∈ edges,EdgeSound B theta e := by
  have hiB := (mem_anchorList_iff.mp hi).1
  have hjB := (mem_anchorList_iff.mp hj).1
  obtain ⟨hci,_,_⟩ := endpointCaps_sound hB G M hM i hi
  obtain ⟨hcj,_,_⟩ := endpointCaps_sound hB G M hM j hj
  let c : ℤ := (endpointCaps B ns M i+endpointCaps B ns M j+1)/2
  have halt := endpoint_pair_alternative (G.lift_int i hi) (G.lift_int j hj) hci hcj
  change (D : ℝ)*(theta j-theta i) ≤ (c : ℝ) ∨
    (D : ℝ)*(1-(theta j-theta i)) ≤ (c : ℝ) at halt
  have hfw (h : matrixGet M i j < D-c) :
      (D : ℝ)*(theta j-theta i) ≤ (c : ℝ) := by
    have hbound := hM i hiB j hjB
    have hR : (matrixGet M i j : ℝ) < (D : ℝ)-(c : ℝ) := by exact_mod_cast h
    rcases halt with hh | hh
    · exact hh
    · exfalso
      linarith
  have hbw (h : matrixGet M j i+D < D-c) :
      (D : ℝ)*(theta i-theta j) ≤ ((c-D : ℤ) : ℝ) := by
    have hbound := hM j hjB i hiB
    have hR : (matrixGet M j i : ℝ)+(D : ℝ) < (D : ℝ)-(c : ℝ) := by exact_mod_cast h
    rcases halt with hh | hh
    · exfalso
      linarith
    · push_cast
      linarith
  have hno : ¬ (matrixGet M i j < D-c ∧ matrixGet M j i+D < D-c) := by
    rintro ⟨hf,hb⟩
    have hbound := hfw hf
    have hm := hM j hjB i hiB
    have hbR : (matrixGet M j i : ℝ)+(D : ℝ) < (D : ℝ)-(c : ℝ) := by exact_mod_cast hb
    linarith
  let edges := (if matrixGet M i j < D-c then [(i,j,c)] else []) ++
    (if matrixGet M j i+D < D-c then [(j,i,c-D)] else [])
  refine ⟨edges,by simp [pairEdges,c,edges,hno],?_⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · by_cases hf : matrixGet M i j < D-c
    · have heq : e=(i,j,c) := by simpa [hf] using he
      subst e
      exact ⟨hiB,hjB,hfw hf⟩
    · simp [hf] at he
  · by_cases hb : matrixGet M j i+D < D-c
    · have heq : e=(j,i,c-D) := by simpa [hb] using he
      subst e
      exact ⟨hjB,hiB,hbw hb⟩
    · simp [hb] at he

theorem tighteningEdges_sound {B : ℕ} (hB : 0 < B) {ns : List ℕ}
    {theta : ℕ → ℝ} (G : RoundGeometry B ns theta)
    (M : RawMatrix) (hM : Realizes B M theta) (pairs : List (ℕ×ℕ))
    (hpairs : ∀ ij ∈ pairs,ij.1 ∈ anchorList B ns ∧ ij.2 ∈ anchorList B ns) :
    ∃ edges,tighteningEdges M (endpointCaps B ns M) pairs=some edges ∧
      ∀ e ∈ edges,EdgeSound B theta e := by
  induction pairs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons ij rest ih =>
    have hpair := hpairs ij (by simp)
    obtain ⟨first,hfirst,hfirstSound⟩ := pairEdges_sound hB G M hM ij.1 ij.2 hpair.1 hpair.2
    obtain ⟨tail,htail,htailSound⟩ := ih (fun e he => hpairs e (by simp [he]))
    refine ⟨first++tail,by simp [tighteningEdges,hfirst,htail],?_⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hfirstSound e he
    · exact htailSound e he

theorem tightenRound_sound {B : ℕ} (hB : 0 < B) {ns : List ℕ}
    {theta : ℕ → ℝ} (G : RoundGeometry B ns theta)
    (M : RawMatrix) (hM : Realizes B M theta) :
    ∃ out,tightenRound B ns (anchorList B ns) M=some out ∧ Realizes B out theta := by
  have hnegative : ns.any (fun o => decide (endpointCap (arcLower B M o)<0))=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨o,ho,hbad⟩ := List.any_eq_true.mp h
    exact not_lt_of_ge (endpointCap_nonnegative hB G M hM o ho) (of_decide_eq_true hbad)
  obtain ⟨edges,hedges,hsound⟩ := tighteningEdges_sound hB G M hM
    (tighteningPairs (anchorList B ns)) (by
      intro ij hij
      have h := tighteningPairs_mem (anchorList_pairwise B ns) hij
      exact ⟨h.1,h.2.1⟩)
  obtain ⟨out,hout,hreal⟩ := addEdges_sound B M edges theta hM hsound
  exact ⟨out,by simp [tightenRound,hnegative,hedges,hout],hreal⟩

theorem tightenRound_shape (B : ℕ) (ns anchors : List ℕ) (M : RawMatrix)
    (hshape : MatrixShape B M) {out : RawMatrix}
    (hout : tightenRound B ns anchors M=some out) : MatrixShape B out := by
  unfold tightenRound at hout
  split_ifs at hout
  cases he : tighteningEdges M (endpointCaps B ns M) (tighteningPairs anchors) with
  | none => simp [he] at hout
  | some edges =>
    exact addEdges_shape B M edges hshape (by simpa [he] using hout)

/-- Every requested number of rounds, including the original twelve,
preserves one and the same real phase witness. -/
theorem tightenRounds_sound {B : ℕ} (hB : 0 < B) {ns : List ℕ}
    {theta : ℕ → ℝ} (G : RoundGeometry B ns theta)
    (rounds : ℕ) (M : RawMatrix) (hM : Realizes B M theta) :
    ∃ out,tightenRounds B ns (anchorList B ns) rounds M=some out ∧ Realizes B out theta := by
  induction rounds generalizing M with
  | zero => exact ⟨M,rfl,hM⟩
  | succ rounds ih =>
    obtain ⟨next,hn,hreal⟩ := tightenRound_sound hB G M hM
    by_cases fixed : next = M
    · exact ⟨M, by simp [tightenRounds, hn, fixed], hM⟩
    · obtain ⟨out,ho,hout⟩ := ih next hreal
      exact ⟨out, by simp [tightenRounds, hn, fixed, ho], hout⟩

theorem tightenRounds_shape (B : ℕ) (ns anchors : List ℕ) (rounds : ℕ)
    (M : RawMatrix) (hshape : MatrixShape B M) {out : RawMatrix}
    (hout : tightenRounds B ns anchors rounds M=some out) : MatrixShape B out := by
  induction rounds generalizing M with
  | zero =>
    have hm : M=out := by simpa [tightenRounds] using hout
    simpa [← hm] using hshape
  | succ rounds ih =>
    cases hn : tightenRound B ns anchors M with
    | none => simp [tightenRounds,hn] at hout
    | some next =>
      by_cases fixed : next = M
      · have he : M = out := by simpa [tightenRounds, hn, fixed] using hout
        exact he ▸ hshape
      · exact ih next (tightenRound_shape B ns anchors M hshape hn)
          (by simpa [tightenRounds, hn, fixed] using hout)

end
end DiskCovering.N20.Classification.NormalForms.OriginLens
