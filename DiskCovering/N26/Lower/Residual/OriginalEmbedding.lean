module

public import DiskCovering.N26.Lower.Combinatorics.FiniteLabels
public import DiskCovering.N26.Lower.Geometry.RadialBoundarySwitches
public import DiskCovering.N26.Lower.Residual.FanDecode

@[expose] public section

namespace DiskCovering.N26.Lower.Residual
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (cross sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R)

/-- Each end of a rod comes from the same actual normalized cover. -/
inductive OriginalNode where
  | pin (i : Fin D.B)
  | ownerSite (j : Fin D.m)
  | faceWitness (f : D.Face)

namespace OriginalNode

def point : OriginalNode D → Point
  | .pin i => D.boundary.switch i
  | .ownerSite j => D.center j
  | .faceWitness f => D.witness f

inductive Incidence : OriginalNode D → OriginalNode D → Prop where
  | left (i : Fin D.B) : Incidence (.pin i) (.ownerSite (D.boundary.owner i))
  | right (i : Fin D.B) : Incidence (.pin i) (.ownerSite (D.boundary.owner (D.boundary.next i)))
  | corner (f : D.Face) (j : Fin D.m) (hj : j ∈ f.val) : Incidence (.faceWitness f) (.ownerSite j)

theorem incidence_sq {a b : OriginalNode D} (h : Incidence D a b) :
    sqDist (point D a) (point D b) ≤ D.rho^2 := by
  cases h with
  | left i => exact cell_distance_le D.covering (D.boundary.switch_cells i).1
  | right i => exact cell_distance_le D.covering (D.boundary.switch_cells i).2
  | corner f j hj => exact D.witness_rods f hj

end OriginalNode

def endpoints {α β : Type*} (p : α → β) (e : α × α) : β × β := (p e.1,p e.2)

def pinEdges : List (OriginalNode D × OriginalNode D) :=
  List.ofFn fun i : Fin D.B => (.pin i,.pin (D.boundary.next i))

def siteEdges (edges : Finset (Fin D.m × Fin D.m)) : List (OriginalNode D × OriginalNode D) :=
  (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members edges).map (endpoints (OriginalNode.ownerSite (D := D)))

def faceEdges (F : Finset D.Face) : List (OriginalNode D × OriginalNode D) :=
  (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members F).flatMap fun f => siteEdges D (directedEdges (positiveTriangle f))

private def value (p : Point → Point → ℝ) (e : OriginalNode D × OriginalNode D) : ℝ :=
  p (e.1.point D) (e.2.point D)

private def wedge (a b : Point) : ℝ := cross a b / 2
private def quarterChord (a b : Point) : ℝ := sqDist a b / 4

private theorem sum_sites (edges : Finset (Fin D.m × Fin D.m)) :
    ((siteEdges D edges).map (value D wedge)).sum =
    ∑ e ∈ edges, cross (D.center e.1) (D.center e.2)/2 := by
  simp only [siteEdges,List.map_map]
  change ((DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members edges).map (fun e => cross (D.center e.1) (D.center e.2)/2)).sum = _
  rw [← List.sum_toFinset _ (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.nodup_members edges), DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members_toFinset]

private theorem sum_faces (F : Finset D.Face) :
    ((faceEdges D F).map (value D wedge)).sum = ∑ f ∈ F, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f := by
  have fold (fs : List D.Face) :
      ((fs.flatMap fun f => siteEdges D (directedEdges (positiveTriangle f))).map (value D wedge)).sum =
      (fs.map DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area).sum := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        sum_sites,ih,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area,Finset.sum_div]
  rw [faceEdges,fold,← List.sum_toFinset _ (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.nodup_members F),DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members_toFinset]

private theorem switch_sum (p : Point → Point → ℝ) :
    ((pinEdges D).map (value D p)).sum =
      ∑ i, p (startPin D i) (startPin D (D.boundary.next i)) := by
  simp only [pinEdges,List.map_ofFn,List.sum_ofFn,Function.comp_apply,value,OriginalNode.point]
  simp_rw [D.boundary.switch_eq_next_start]
  change (∑ i, (fun j => p (startPin D j) (startPin D (D.boundary.next j))) (D.boundary.next i)) = _
  simp_rw [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)]
  exact Equiv.sum_comp (finRotate D.B) (fun j => p (startPin D j) (startPin D (finRotate D.B j)))

def orientPair {α : Type*} (rev : Bool) (e : α × α) : α × α :=
  if rev then (e.2,e.1) else e

def planePoint (rev : Bool) (p : Point) : Point := if rev then (p.1,-p.2) else p

private theorem plane_sqDist (rev : Bool) (p q : Point) :
    sqDist (planePoint rev p) (planePoint rev q) = sqDist p q := by
  cases rev
  · rfl
  · simp [planePoint,sqDist]
    ring

private theorem plane_norm (rev : Bool) (p : Point) :
    sqNorm (planePoint rev p) = sqNorm p := by cases rev <;> simp [planePoint,sqNorm]

def RespectsOrientation (p : Point → Point → ℝ) : Prop :=
  ∀ (rev : Bool) (a b : Point), p (planePoint rev a) (planePoint rev b) =
    p (orientPair rev (a,b)).1 (orientPair rev (a,b)).2

private theorem wedge_respects : RespectsOrientation wedge := by
  intro rev a b
  cases rev
  · rfl
  · dsimp [wedge,planePoint,orientPair,cross]
    ring

private theorem chord_respects : RespectsOrientation quarterChord := by
  intro rev a b
  cases rev
  · rfl
  · dsimp [quarterChord,planePoint,orientPair,sqDist]
    ring

/-- These hypotheses only name vertices, oriented edges, distinct faces and
    incidences. They contain no radius estimates, energy or area inequalities. -/
structure Embedding {n : ℕ} (packet : FanPacket n) where
  reverse : Bool
  node : Fin n → OriginalNode D
  faces : Finset D.Face
  pins : ((packet.source.pins).map (orientPair reverse ∘ endpoints node)).Perm (pinEdges D)
  owners : ((packet.source.owners).map (orientPair reverse ∘ endpoints node)).Perm
    (siteEdges D (DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary))
  selected : ((packet.source.selected).map (orientPair reverse ∘ endpoints node)).Perm (faceEdges D faces)
  total : packet.source.totalCount = 50-D.B
  remaining : packet.source.remainingCount = 50-D.B-faces.card
  incident : ∀ e ∈ packet.prices, match e.2 with
    | .rod i j => OriginalNode.Incidence D (node i) (node j) ∨ OriginalNode.Incidence D (node j) (node i)
    | .pinUnit i _ => ∃ k, node i = .pin k
    | .allFaces | .remainingFaces => True

namespace Embedding

variable {D} {n : ℕ} {packet : FanPacket n} (E : Embedding D packet)

private theorem sum_perm {xs : List (Fin n × Fin n)} {ys : List (OriginalNode D × OriginalNode D)}
    (h : (xs.map (orientPair E.reverse ∘ endpoints E.node)).Perm ys)
    (p : Point → Point → ℝ) (ok : RespectsOrientation p) :
    (xs.map (fun e => p (planePoint E.reverse ((E.node e.1).point D))
      (planePoint E.reverse ((E.node e.2).point D)))).sum =
      (ys.map (value D p)).sum := by
  have move (e : Fin n × Fin n) :
      p (planePoint E.reverse ((E.node e.1).point D)) (planePoint E.reverse ((E.node e.2).point D)) =
      value D p (orientPair E.reverse (endpoints E.node e)) := by
    rw [ok]
    cases h : E.reverse <;> rfl
  simpa only [List.map_map,Function.comp_def,move] using (h.map (value D p)).sum_eq

def areaMap : AreaMap D packet.source where
  z := fun i => planePoint E.reverse ((E.node i).point D)
  original := E.faces
  owner_area := by exact (E.sum_perm E.owners wedge wedge_respects).trans (sum_sites D _)
  selected_area := by exact (E.sum_perm E.selected wedge wedge_respects).trans (sum_faces D _)
  total := E.total
  remaining := E.remaining

theorem charged (e) (he : e ∈ packet.prices) : Serves E.areaMap.z D.rho e.2 := by
  have hh := E.incident e he
  cases hc : e.2 with
  | rod i j =>
    rw [hc] at hh
    change sqDist (planePoint E.reverse ((E.node i).point D)) (planePoint E.reverse ((E.node j).point D)) ≤ _
    rw [plane_sqDist]
    rcases hh with h | h
    · exact DiskCovering.N26.Lower.Residual.OriginalNode.incidence_sq D h
    · have hs := DiskCovering.N26.Lower.Residual.OriginalNode.incidence_sq D h
      change sqDist ((E.node i).point D) ((E.node j).point D) ≤ _
      convert hs using 1
      dsimp [sqDist,sqNorm,vsub]
      ring
  | pinUnit i negative =>
    rw [hc] at hh
    obtain ⟨k,hk⟩ := hh
    change sqNorm (planePoint E.reverse ((E.node i).point D)) = 1
    rw [plane_norm,hk]
    exact D.boundary.switch_unit k
  | allFaces | remainingFaces => trivial

theorem pin_sum_pair :
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area E.areaMap.z packet.source.pins =
      (∑ i, cross (startPin D i) (startPin D (D.boundary.next i))/2) ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordSum E.areaMap.z packet.source.pins =
      (∑ i, sqDist (startPin D i) (startPin D (D.boundary.next i))/4) :=
  ⟨(E.sum_perm E.pins wedge wedge_respects).trans (switch_sum D wedge),
    (E.sum_perm E.pins quarterChord chord_respects).trans (switch_sum D quarterChord)⟩

theorem pin_objective :
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area E.areaMap.z packet.source.pins + DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordSum E.areaMap.z packet.source.pins =
      pinObjective D := by
  have ha := (E.sum_perm E.pins wedge wedge_respects).trans (switch_sum D wedge)
  have hq := (E.sum_perm E.pins quarterChord chord_respects).trans (switch_sum D quarterChord)
  change _ + _ = Energy.Analytic.CircleAnchorArea.area D.boundary.next (startPin D) + _
  rw [show DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area E.areaMap.z packet.source.pins = _ from ha,
      show DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.chordSum E.areaMap.z packet.source.pins = _ from hq]
  unfold wedge quarterChord Energy.Analytic.CircleAnchorArea.area
  rw [← Finset.sum_div,← Finset.sum_div]
  ring

include E in
theorem excludes (hm : D.m = 26) (cap : R ≤ workingUpper) (hb : D.B = 14)
    (verified : DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check packet.source 100000000 1 (37304/10000) packet.prices = true) : False :=
  fourteen_window_excludes E.areaMap hm cap hb packet.prices _ verified E.charged E.pin_objective

end Embedding
end
end DiskCovering.N26.Lower.Residual
