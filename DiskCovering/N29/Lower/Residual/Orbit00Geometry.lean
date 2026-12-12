module

public import DiskCovering.N29.Lower.Residual.Orbit00
public import DiskCovering.N29.Lower.Classification.ArcLength
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver00
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Function
open scoped BigOperators Classical
noncomputable section

private theorem next_cycle : ∀ i : Anchor, next i = cycleNext i := by decide +kernel

def ownerSlot (i : Anchor) : Fin 29 := ⟨12+i.val,by omega⟩

/-- Index i is the handover from owner i to owner i+1. Moving to the
next handover traverses the arc of owner i+1. -/
def switchAngle (t : TurnBox 17) (i : Anchor) : ℝ := 2*Real.pi*arcGap t (next i)

theorem ordered_switches {n : ℕ} {o : Anchor → Fin n} {d : Fin n → Point}
    {t : TurnBox 17} (H : StrictArcFamily o d t) :
    OrderedAnchors (switchPoint t) (switchAngle t) := by
  let g := arcGap t
  have hs : ∑ i,g (next i) = ∑ i,g i := Equiv.sum_comp (Equiv.addRight (1 : Anchor)) g
  refine ⟨fun i => boundaryPoint_sqNorm _,fun i => mul_nonneg (by positivity) (H.gap_positive _).le,
    ?_,?_,?_⟩
  · intro i
    exact mul_le_mul_of_nonneg_left (H.gap_capped (next i)).le (by positivity)
  · change ∑ i,2*Real.pi*g (next i) = _
    rw [← Finset.mul_sum,hs]
    change 2*Real.pi*(∑ i,arcGap t i) = _
    rw [H.degree_one,mul_one]
  · intro i
    change switchPoint t (next i) = rotatePoint (arcGap t (next i)) (switchPoint t i)
    rw [H.closed_arcs.switch_next (next i),H.closed_arcs.switch_next i,← next_cycle i]
    exact H.closed_arcs.arc_transport (next i)

theorem shifted {b n : ℕ} {d : Fin n→Point} {o : Fin b→Fin n} {t : TurnBox b}
    (hb : b=17) (D : StrictArcFamily o d t) (s : Anchor) :
    ∃ g,OrderedAnchors (fun i : Anchor => switchPoint t (finCongr hb.symm (s+i))) g := by
  subst b
  have H := Receiver00.ordered_switches D
  let G := switchAngle t
  refine ⟨fun i => G (s+i),fun i => H.unit_length _,fun i => H.nonnegative _,fun i => H.capped _,?_,?_⟩
  · exact (Equiv.sum_comp (Equiv.addLeft s) G).trans H.degree_one
  · intro i
    have eq := (by decide : ∀ s i : Anchor,next (s+i)=s+next i) s i
    simpa only [eq, finCongr_apply, Fin.cast_eq_self, G] using H.transport (s+i)

/-- A classified branch consists of a single injective labeling of actual
sites, its directed owner cycle, and membership of the source triangles in
the retained face set. No metric quantity is part of the matching. -/
def mappedTableFace {n : ℕ} (table : Vector (Fin 29 × Fin 29 × Fin 29) 39)
    (label : Fin 29 ↪ Fin n) (f : Fin 39) : Finset (Fin n) :=
  Finset.univ.image (fun k : Fin 3 => label (faceVertex table f k))

def mappedFace {n : ℕ} (row : Fin 3) (label : Fin 29 ↪ Fin n) (f : Fin 39) : Finset (Fin n) :=
  mappedTableFace (orbitFaces row) label f

structure LabelMatch {n : ℕ} (row : Fin 3) (K : DiagramLabels n)
    (owner : Anchor → Fin n) (label : Fin 29 ↪ Fin n) : Prop where
  boundary : ∀ i, label (ownerSlot i) = owner i
  triangles : ∀ f, mappedFace row label f ∈ K.1

def pointsOf {n : ℕ} (d : Fin n → Point) (label : Fin 29 ↪ Fin n)
    (q : Anchor → Point) (w : Fin 39 → Point) (v : Node) : Point :=
  if h : v.val<17 then q ⟨v.val,h⟩
  else if h' : v.val<46 then d (label ⟨v.val-17,by omega⟩)
  else w ⟨v.val-46,by omega⟩

theorem points_anchor {n : ℕ} (d : Fin n → Point) (label : Fin 29 ↪ Fin n)
    (q : Anchor → Point) (w : Fin 39 → Point) (i : Anchor) :
    pointsOf d label q w (anchor i) = q i := by simp [pointsOf,anchor,i.isLt]

theorem points_center {n : ℕ} (d : Fin n → Point) (label : Fin 29 ↪ Fin n)
    (q : Anchor → Point) (w : Fin 39 → Point) (v : Fin 29) :
    pointsOf d label q w (centerNode v) = d (label v) := by
  have h : 17+v.val < 46 := by omega
  simp [pointsOf,centerNode,h]

private theorem points_face {n : ℕ} (d : Fin n → Point) (label : Fin 29 ↪ Fin n)
    (q : Anchor → Point) (w : Fin 39 → Point) (f : Fin 39) :
    pointsOf d label q w (faceNode f) = w f := by
  have h : ¬46+f.val < 17 := by omega
  have h' : ¬46+f.val < 46 := by omega
  simp [pointsOf,faceNode,h,h']

private theorem owner_node (j : Anchor) : (⟨29+j.val,by omega⟩ : Node) = centerNode (ownerSlot j) := by
  apply Fin.ext
  dsimp [centerNode,ownerSlot]
  omega

/-- The 117 center-to-face rods and 34 switch-to-owner rods follow from
the original closed Voronoi cells, with one shared witness for each face. -/
theorem table_rods_of {n : ℕ} {d : Fin n → Point} {r : ℝ} {K : DiagramLabels n}
    {mark : Fin n → Rim} (freq : Recurs d mark r K) (hc : covers n d r)
    {table : Vector (Fin 29 × Fin 29 × Fin 29) 39} {label : Fin 29 ↪ Fin n} (q : Anchor → Point)
    (hfaces : ∀ f, mappedTableFace table label f ∈ K.1)
    (hrim : ∀ i, sqDist (q i) (d (label (ownerSlot i))) ≤ r^2 ∧
      sqDist (q i) (d (label (ownerSlot (next i)))) ≤ r^2) :
    ∃ w : Fin 39 → Point, ∀ rod : Rod, let edge := edgeOfFaces table rod
      sqDist (pointsOf d label q w edge.1) (pointsOf d label q w edge.2) ≤ r^2 := by
  have has (f : Fin 39) : ∃ q, inUnitDisk q ∧
      ∀ k : Fin 3, VoronoiCell d (label (faceVertex table f k)) q := by
    obtain ⟨_,q,hq,hnear⟩ := freq.face_incidences (hfaces f)
    exact ⟨q,hq,fun k => ⟨hq,hnear _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)⟩⟩
  choose w _hw hw using has
  refine ⟨w,?_⟩
  intro rod
  by_cases hi : rod.val<117
  · simp only [edgeOfFaces,dite_eq_left hi,points_center,points_face]
    rw [sqDist_swap]
    exact cell_distance_le hc (hw _ _)
  · let i : Anchor := ⟨(rod.val-117)/2,by omega⟩
    let j : Anchor := if (rod.val-117)%2 = 0 then i else next i
    change sqDist (pointsOf d label q w (edgeOfFaces table rod).1)
      (pointsOf d label q w (edgeOfFaces table rod).2) ≤ _
    simp only [edgeOfFaces,dite_eq_right hi]
    change sqDist (pointsOf d label q w ⟨29+j.val,by omega⟩) (pointsOf d label q w (anchor i)) ≤ _
    rw [owner_node,points_center,points_anchor,sqDist_swap]
    dsimp [j]
    split_ifs
    · exact (hrim i).1
    · exact (hrim i).2

def points {n : ℕ} (d : Fin n → Point) (label : Fin 29 ↪ Fin n)
    (t : TurnBox 17) (w : Fin 39 → Point) : Node → Point :=
  pointsOf d label (switchPoint t) w

theorem original_rods {n : ℕ} {d : Fin n → Point} {r : ℝ} {K : DiagramLabels n}
    {mark : Fin n → Rim} (freq : Recurs d mark r K) (hc : covers n d r)
    {o : Anchor → Fin n} {t : TurnBox 17} (H : ArcFamily o d t)
    {row : Fin 3} {label : Fin 29 ↪ Fin n} (hm : LabelMatch row K o label) :
    ∃ w : Fin 39 → Point, ∀ rod : Rod, let edge := edgeOfFaces (orbitFaces row) rod
      sqDist (points d label t w edge.1) (points d label t w edge.2) ≤ r^2 := by
  apply table_rods_of freq hc _ hm.triangles
  intro i
  obtain ⟨hl,hr⟩ := H.switch_cells i
  rw [hm.boundary i,hm.boundary (next i),next_cycle]
  exact ⟨cell_distance_le hc hl,cell_distance_le hc hr⟩

/-- Geometric consumer for the source orbit and both rotated fibers.
Only the discrete branch identification remains upstream. -/
theorem exclude_classified {n : ℕ} {d : Fin n → Point} {r : ℝ} {K : DiagramLabels n}
    {mark : Fin n → Rim} (freq : Recurs d mark r K) (hc : covers n d r) (hU : r ≤ (Root.cap : ℝ))
    {o : Anchor → Fin n} {t : TurnBox 17} (H : StrictArcFamily o d t)
    {row : Fin 3} {label : Fin 29 ↪ Fin n} (hm : LabelMatch row K o label) : False := by
  obtain ⟨w,hw⟩ := original_rods freq hc H.closed_arcs hm
  have hpoints : (fun i => points d label t w (anchor i)) = switchPoint t :=
    funext (points_anchor d label (switchPoint t) w)
  refine exclude_rotations row (z := points d label t w) (g := switchAngle t)
    hc.1 (by simpa only [endpoint,Root.cap] using hU) ?_ hw
  rw [hpoints]
  exact ordered_switches H

private theorem strict_arcs_at {n b : ℕ} {d : Fin n → Point} {r : ℝ}
    {K : DiagramLabels n} {mark : Fin n → Rim} (freq : Recurs d mark r K)
    (hc : covers n d r) (hU : r ≤ (Root.cap : ℝ)) (hb : (positiveOwners d).card = b) :
    ∃ (o : Fin b → Fin n) (t : TurnBox b), Listed (positiveOwners d) K.2 o ∧ StrictArcFamily o d t := by
  let statement (k : ℕ) :=
    ∃ (o : Fin k → Fin n) (t : TurnBox k), Listed (positiveOwners d) K.2 o ∧ StrictArcFamily o d t
  exact (congrArg statement hb).mp (freq.strict_arcs hc hU)

/-- Entry from the original recurring diagram. The topology classifier may
choose its labeling and orbit separately for each possible listed cyclic order. -/
theorem exclude_original {n : ℕ} {d : Fin n → Point} {r : ℝ} {K : DiagramLabels n}
    {mark : Fin n → Rim} (freq : Recurs d mark r K) (hc : covers n d r)
    (hU : r ≤ (Root.cap : ℝ)) (h17 : (positiveOwners d).card = 17)
    (hmatch : ∀ o : Anchor → Fin n, Listed (positiveOwners d) K.2 o →
      ∃ (row : Fin 3) (label : Fin 29 ↪ Fin n), LabelMatch row K o label) : False := by
  obtain ⟨o,t,hl,H⟩ := strict_arcs_at freq hc hU h17
  obtain ⟨row,label,hm⟩ := hmatch o hl
  exact exclude_classified freq hc hU H hm

/-- Only checked discrete incidences are requested. Listing rotations and
the starting handover are recovered from the directed retained rim edges. -/
structure IncidenceMatch {n : ℕ} (row : Fin 3) (K : DiagramLabels n)
    (label : Fin 29 ↪ Fin n) : Prop where
  rim : ∀ i, (label (ownerSlot i),label (ownerSlot (next i))) ∈ K.2
  triangles : ∀ f, mappedFace row label f ∈ K.1

theorem align_rim {n b : ℕ} {d : Fin n → Point} {K : DiagramLabels n}
    {o : Fin b → Fin n} (hl : Listed (positiveOwners d) K.2 o)
    {label : Fin 29 ↪ Fin n}
    (rim : ∀ i,(label (ownerSlot i),label (ownerSlot (next i))) ∈ K.2) :
    ∃ σ : Anchor ≃ Fin b, (∀ i,o (σ i) = label (ownerSlot i)) ∧
      ∀ i,σ (next i) = cycleNext (σ i) := by
  have hedge (i : Anchor) : ∃ j, o j = label (ownerSlot i) ∧
      o (cycleNext j) = label (ownerSlot (next i)) := by
    have h := rim i
    rw [← hl.2.2] at h
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact ⟨j,h₁,h₂⟩
  choose f hf hn using hedge
  have hi : Function.Injective f := by
    intro i j he
    have hslot : ownerSlot i = ownerSlot j := label.injective ((hf i).symm.trans ((congrArg o he).trans (hf j)))
    have hv := congrArg Fin.val hslot
    apply Fin.ext
    dsimp [ownerSlot] at hv
    omega
  have hcomm (i : Anchor) : f (next i) = cycleNext (f i) :=
    hl.1 ((hf (next i)).trans (hn i).symm)
  have reach (k : ℕ) : ∃ i, f i = (finRotate b)^[k] (f 0) := by
    induction k with
    | zero => exact ⟨0,rfl⟩
    | succ k ih =>
      obtain ⟨i,hi⟩ := ih
      refine ⟨next i,?_⟩
      rw [Function.iterate_succ_apply',← hi,hcomm]
      exact Fin.ext (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (f i)).symm
  have surj : Function.Surjective f := by
    intro j
    let k := b-(f 0).val+j.val
    have hv : (f 0).val+k = b+j.val := by dsimp [k]; have := (f 0).isLt; omega
    have atj : (finRotate b)^[k] (f 0) = j := by
      apply Fin.ext
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hv]
      simp [Nat.mod_eq_of_lt j.isLt]
    obtain ⟨i,hi⟩ := reach k
    exact ⟨i,hi.trans atj⟩
  exact ⟨Equiv.ofBijective f ⟨hi,surj⟩,hf,hcomm⟩

/-- A single mapping of 29 physical labels and membership of 39 faces and
17 directed boundary edges suffice. The chosen origin of turn coordinates
and the indexing of the stabilized cyclic family need not agree. -/
theorem exclude_by_labelled_sets {n : ℕ} {d : Fin n → Point} {r : ℝ} {K : DiagramLabels n}
    {mark : Fin n → Rim} (freq : Recurs d mark r K) (hc : covers n d r)
    (hU : r ≤ (Root.cap : ℝ)) (h17 : (positiveOwners d).card = 17)
    {row : Fin 3} {label : Fin 29 ↪ Fin n} (hm : IncidenceMatch row K label) : False := by
  obtain ⟨o,t,hl,H⟩ := strict_arcs_at freq hc hU h17
  obtain ⟨σ,ho,hnc⟩ := align_rim hl hm.rim
  have hn (i) : σ (next i) = next (σ i) := by simpa only [next_cycle] using hnc i
  let q := fun i => switchPoint t (σ i)
  let g := fun i => switchAngle t (σ i)
  have physical := ordered_switches H
  have hg : OrderedAnchors q g := by
    refine ⟨fun i => physical.unit_length _,fun i => physical.nonnegative _,
      fun i => physical.capped _,(Equiv.sum_comp σ (switchAngle t)).trans physical.degree_one,?_⟩
    intro i
    simpa only [q,g,hn] using physical.transport (σ i)
  have rim (i) : sqDist (q i) (d (label (ownerSlot i))) ≤ r^2 ∧
      sqDist (q i) (d (label (ownerSlot (next i)))) ≤ r^2 := by
    obtain ⟨ha,hb⟩ := H.closed_arcs.switch_cells (σ i)
    rw [← ho i,← ho (next i), hn i,next_cycle (σ i)]
    exact ⟨cell_distance_le hc ha,cell_distance_le hc hb⟩
  obtain ⟨w,hw⟩ := table_rods_of freq hc q hm.triangles rim
  refine exclude_rotations row (z := pointsOf d label q w) (g := g) hc.1
    (by simpa only [endpoint,Root.cap] using hU) ?_ hw
  simpa only [points_anchor] using hg

/-- A closed oriented 17-cycle on distinct labels exhausts the actual
boundary cycle: its image is closed under successor and meets every listed
index by iterating from the first source label. -/
theorem IncidenceMatch.owner_count {n : ℕ} {d : Fin n → Point} {r : ℝ}
    {mark : Fin n → Rim} {K : DiagramLabels n} {row : Fin 3} {label : Fin 29 ↪ Fin n}
    (hm : IncidenceMatch row K label) (freq : Recurs d mark r K) :
    (positiveOwners d).card = 17 := by
  obtain ⟨o,t,hl,_⟩ := freq.ordered_boundary
  obtain ⟨σ,_,_⟩ := align_rim hl hm.rim
  simpa using Fintype.card_congr σ.symm

theorem exclude_by_incidence {n : ℕ} {d : Fin n → Point} {r : ℝ} {K : DiagramLabels n}
    {mark : Fin n → Rim} (freq : Recurs d mark r K) (hc : covers n d r)
    (hU : r ≤ (Root.cap : ℝ)) {row : Fin 3} {label : Fin 29 ↪ Fin n}
    (hm : IncidenceMatch row K label) : False :=
  exclude_by_labelled_sets freq hc hU (hm.owner_count freq) hm

end
end DiskCovering.N29.Lower.Residual.Receiver00
