module

public import DiskCovering.N23.Lower.Candidate.Lower
public import DiskCovering.N23.Lower.Candidate.RootStress
public import DiskCovering.N23.Lower.Classification.CentralWheel
public import DiskCovering.N23.Lower.Classification.FanPaths
public import DiskCovering.N23.Lower.Classification.B15Fans
public import DiskCovering.N23.Lower.Classification.PhysicalFrame
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.N23.Lower.Candidate.Lower
meta import DiskCovering.N23.Lower.Classification.CentralWheel
meta import DiskCovering.N23.Lower.Classification.FanPaths
meta import DiskCovering.N23.Lower.Classification.PhysicalFrame
meta import DiskCovering.N23.Lower.Classification.B15Fans

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! Physical binding of the B=15, seven-spoke, min-fan-two wheel.

The seven shallow labels are [2,4,1,7,5,0,3], and the deep label is 6.
The unique three-face fan starts at outer label 13.  Consequently the
common boundary frame starts at its second successor, outer label 0.
The 23 selected faces are seven wheel faces, seven rim faces, and nine
specified fan faces. They are actual faces of the original Voronoi cover.
-/
namespace DiskCovering.N23.Lower.Candidate.ActualWheel
open Root (boundary candidateAngleCap gapCap realization)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq vsub)
open scoped BigOperators Classical
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Candidate.Network
open Function DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
noncomputable section

def pattern (i : Fin 7) : ℕ := if i = 0 then 3 else 2
def «prefix» : Fin 7 → ℕ := ![0,3,5,7,9,11,13]
def start : Fin 7 → Fin 15 := ![13,1,3,5,7,9,11]
def outerAt (i : Fin 7) (k : ℕ) : Fin 15 :=
  ⟨((start i).val+k)%15,Nat.mod_lt _ (by decide)⟩
def finish (i : Fin 7) : Fin 15 := outerAt i (pattern i)
def rotate7 (base i : Fin 7) : Fin 7 := ⟨(base.val+i.val)%7,Nat.mod_lt _ (by decide)⟩

theorem rotate7_zero (base : Fin 7) : rotate7 base 0 = base := by
  apply Fin.ext
  simp [rotate7,Nat.mod_eq_of_lt base.isLt]
theorem rotate7_injective (base : Fin 7) : Function.Injective (rotate7 base) := by
  have h : ∀ base : Fin 7, Function.Injective (rotate7 base) := by decide +kernel
  exact h base
theorem rotate7_next (base i : Fin 7) :
    finRotate 7 (rotate7 base i) = rotate7 base (finRotate 7 i) := by
  have h : ∀ base i : Fin 7, finRotate 7 (rotate7 base i) = rotate7 base (finRotate 7 i) := by
    decide +kernel
  exact h base i
theorem prefix_step (i : Fin 6) : «prefix» i.succ = pattern i.castSucc+«prefix» i.castSucc := by
  fin_cases i <;> norm_num [«prefix»,pattern]

/-- A fixed modular-index law, not a graph enumeration. -/
theorem frame_index (first : Fin 15) (i : Fin 7) (k : Fin (pattern i+1)) :
    (first.val+(«prefix» i+k.val))%15 =
      (((first.val+2)%15)+(outerAt i k.val).val)%15 := by
  have h : ∀ first : Fin 15, ∀ i : Fin 7, ∀ k : Fin (pattern i+1),
      (first.val+(«prefix» i+k.val))%15 =
        (((first.val+2)%15)+(outerAt i k.val).val)%15 := by decide +kernel
  exact h first i k

theorem unique_long_fan (f : Fin 7 → ℕ) (hlower : ∀ i, 2 ≤ f i) (hsum : ∑ i, f i = 15) :
    ∃ i, f i = 3 ∧ ∀ j, j ≠ i → f j = 2 := by
  have hupper (i : Fin 7) : f i ≤ 3 := by
    have hb : (∑ j : Fin 7, if j = i then f i else 2) ≤ ∑ j, f j := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j = i <;> simp [h,hlower j]
    have he : (∑ j : Fin 7, if j = i then f i else 2) = f i+12 := by
      have h : (∑ j : Fin 7, if j=i then f i else 2) =
          (∑ j : Fin 7, (2+(if j=i then f i-2 else 0))) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j=i
        · simp only [h,ite_true]
          have hlo := hlower i
          omega
        · simp [h]
      rw [h,Finset.sum_add_distrib]
      simp
      have hlo := hlower i
      omega
    rw [he,hsum] at hb
    omega
  have hex : ∃ i, f i = 3 := by
    by_contra hn
    push Not at hn
    have he : ∀ i, f i = 2 := fun i => by have h := hupper i; have hl := hlower i; have hh := hn i; omega
    simp [he] at hsum
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,hi,?_⟩
  intro j hji
  by_contra hj
  have hj3 : f j = 3 := by have hu := hupper j; have hl := hlower j; omega
  have hbaseline : (∑ k : Fin 7, (2+(if k = i then 1 else 0)+(if k = j then 1 else 0))) ≤ ∑ k, f k := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hki : k = i
    · subst k
      simp [hi,Ne.symm hji]
    · by_cases hkj : k = j
      · subst k
        simp [hj3,hji]
      · simp [hki,hkj,hlower k]
  simp only [Finset.sum_add_distrib] at hbaseline
  simp [hsum] at hbaseline

/-- These hypotheses describe the actual classified branch. They contain
no source-label map, graph-isomorphism claim, or metric conclusion. -/
structure Shape (D : StrictVoronoiCover) : Prop where
  boundary : D.B = 15
  rim : D.centralBoundary.size = 7
  deep : D.centralDeep.card = 1
  outside : D.outsideCentral.card = 0
  caps : D.capCount = 0
  degree : D.rootDegree = 7
  fan_min : ∀ i, 2 ≤ D.fanLength i

namespace Shape
variable {D : StrictVoronoiCover} (P : Shape D)

theorem long_exists : ∃ b : Fin 7,
    D.fanLength (Fin.cast P.rim.symm b) = 3 ∧
      ∀ j : Fin 7, j ≠ b → D.fanLength (Fin.cast P.rim.symm j) = 2 := by
  apply unique_long_fan (fun i => D.fanLength (Fin.cast P.rim.symm i))
    (fun i => P.fan_min _)
  have hs := D.fanLength_sum P.outside P.caps
  have he := Equiv.sum_comp (finCongr P.rim.symm) D.fanLength
  rw [P.boundary] at hs
  exact he.trans hs

def base : Fin 7 := Classical.choose P.long_exists
theorem base_spec : D.fanLength (Fin.cast P.rim.symm P.base) = 3 ∧
    ∀ j : Fin 7, j ≠ P.base → D.fanLength (Fin.cast P.rim.symm j) = 2 :=
  Classical.choose_spec P.long_exists

def rimIndex (i : Fin 7) : Fin D.centralBoundary.size :=
  Fin.cast P.rim.symm (rotate7 P.base i)

theorem rimIndex_next (i : Fin 7) :
    finRotate D.centralBoundary.size (P.rimIndex i) = P.rimIndex (finRotate 7 i) := by
  apply Fin.ext
  have h := congrArg Fin.val (rotate7_next P.base i)
  rw [finRotate_val] at h ⊢
  simpa only [rimIndex,Fin.val_cast,P.rim] using h

theorem rimIndex_succ (i : Fin 6) :
    P.rimIndex i.succ = finRotate D.centralBoundary.size (P.rimIndex i.castSucc) := by
  rw [P.rimIndex_next]
  congr 1
  apply Fin.ext
  rw [finRotate_val]
  exact (Nat.mod_eq_of_lt (show i.val+1 < 7 by omega)).symm

theorem fan_pattern (i : Fin 7) : D.fanLength (P.rimIndex i) = pattern i := by
  by_cases hi : i = 0
  · subst i
    simpa [rimIndex,rotate7_zero,pattern] using P.base_spec.1
  · have hn : rotate7 P.base i ≠ P.base := by
      intro h
      apply hi
      exact rotate7_injective P.base (h.trans (rotate7_zero P.base).symm)
    simpa only [rimIndex,pattern,ite_eq_right hi] using P.base_spec.2 _ hn

theorem fanOwner_iterate (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1)) :
    D.fanOwner P.outside i k = (finRotate D.B)^[k.val] (D.fanOwner P.outside i 0) := by
  exact D.fanOwner_iterate P.outside P.caps i k

def firstOwner : Fin D.B := D.fanOwner P.outside (P.rimIndex 0) 0

theorem fan_start_next (i : Fin 6) :
    D.fanOwner P.outside (P.rimIndex i.succ) 0 =
      (finRotate D.B)^[pattern i.castSucc] (D.fanOwner P.outside (P.rimIndex i.castSucc) 0) := by
  rw [D.fanOwner_first,P.rimIndex_succ,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply,
    ← D.fanOwner_last P.outside (P.rimIndex i.castSucc),P.fanOwner_iterate]
  simp only [Fin.val_last,P.fan_pattern]

theorem fan_start_prefix (i : Fin 7) :
    D.fanOwner P.outside (P.rimIndex i) 0 = (finRotate D.B)^[«prefix» i] P.firstOwner := by
  refine Fin.induction ?_ ?_ i
  · rfl
  · intro j ih
    rw [P.fan_start_next,ih,← Function.iterate_add_apply,prefix_step]

theorem fan_owner_prefix (i : Fin 7) (k : Fin (D.fanLength (P.rimIndex i)+1)) :
    D.fanOwner P.outside (P.rimIndex i) k = (finRotate D.B)^[«prefix» i+k.val] P.firstOwner := by
  rw [P.fanOwner_iterate,P.fan_start_prefix,← Function.iterate_add_apply,Nat.add_comm]

def frame : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap D.B := ⟨(finRotate D.B)^[2] P.firstOwner,false⟩
def outerIndex (j : Fin 15) : Fin D.B := Classification.PhysicalFrame.owner P.frame (Fin.cast P.boundary.symm j)

theorem outerIndex_val (j : Fin 15) :
    (P.outerIndex j).val = (((P.firstOwner.val+2)%D.B)+j.val)%D.B := by
  simp only [outerIndex,Classification.PhysicalFrame.owner,frame,Bool.false_eq_true,ite_false,
    Classification.PhysicalFrame.anchor,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,Fin.val_mk,Fin.val_cast]
  rw [finRotate_iterate_val]

theorem fan_owner_outer (i : Fin 7) (k : Fin (D.fanLength (P.rimIndex i)+1)) :
    D.fanOwner P.outside (P.rimIndex i) k = P.outerIndex (outerAt i k.val) := by
  rw [P.fan_owner_prefix]
  apply Fin.ext
  rw [finRotate_iterate_val,P.outerIndex_val]
  simp only [P.boundary]
  exact frame_index ⟨P.firstOwner.val,by simpa [P.boundary] using P.firstOwner.isLt⟩ i
    ⟨k.val,by have h := k.isLt; simpa only [P.fan_pattern] using h⟩

theorem support_outer (i : Fin 7) : D.supportOwner (P.rimIndex i) = P.outerIndex (finish i) := by
  rw [← D.fanOwner_last P.outside (P.rimIndex i),P.fan_owner_outer]
  simp only [Fin.val_last,P.fan_pattern,finish]

include P in
theorem degree_eq_shell : D.rootDegree = D.centralShell.card := by
  have h := D.centralBoundary_size
  have hd := P.degree
  rw [P.rim] at h
  omega

end Shape

inductive Slot
  | outer : Fin 15 → Slot
  | shallow : Fin 7 → Slot
  | deep : Slot
  deriving DecidableEq, Repr

def centerSlot : Fin 23 → Slot :=
  fun i =>
  match i.val with
  | 0 => .shallow 5
  | 1 => .shallow 2
  | 2 => .shallow 0
  | 3 => .shallow 6
  | 4 => .shallow 1
  | 5 => .shallow 4
  | 6 => .deep
  | 7 => .shallow 3
  | 8 => .outer 1
  | 9 => .outer 13
  | 10 => .outer 5
  | 11 => .outer 2
  | 12 => .outer 10
  | 13 => .outer 12
  | 14 => .outer 9
  | 15 => .outer 3
  | 16 => .outer 11
  | 17 => .outer 4
  | 18 => .outer 0
  | 19 => .outer 14
  | 20 => .outer 8
  | 21 => .outer 6
  | _ => .outer 7

inductive FaceKind
  | wheel : Fin 7 → FaceKind
  | rim : Fin 7 → FaceKind
  | fan : (i : Fin 7) → Fin (pattern i) → FaceKind

def faceKind : Fin 23 → FaceKind :=
  fun i =>
  match i.val with
  | 0 => .wheel 1
  | 1 => .wheel 0
  | 2 => .rim 0
  | 3 => .fan 0 ⟨1, by decide +kernel⟩
  | 4 => .fan 5 ⟨0, by decide +kernel⟩
  | 5 => .wheel 4
  | 6 => .fan 4 ⟨0, by decide +kernel⟩
  | 7 => .fan 4 ⟨1, by decide +kernel⟩
  | 8 => .rim 4
  | 9 => .fan 2 ⟨1, by decide +kernel⟩
  | 10 => .fan 1 ⟨1, by decide +kernel⟩
  | 11 => .rim 1
  | 12 => .rim 6
  | 13 => .rim 5
  | 14 => .wheel 5
  | 15 => .wheel 6
  | 16 => .fan 6 ⟨0, by decide +kernel⟩
  | 17 => .fan 3 ⟨0, by decide +kernel⟩
  | 18 => .rim 2
  | 19 => .fan 3 ⟨1, by decide +kernel⟩
  | 20 => .rim 3
  | 21 => .wheel 2
  | _ => .wheel 3

def kindSlots : FaceKind → Finset Slot
  | .wheel i => {.deep,.shallow i,.shallow (finRotate 7 i)}
  | .rim i => {.shallow i,.shallow (finRotate 7 i),.outer (finish i)}
  | .fan i k => {.shallow i,.outer (outerAt i k.val),.outer (outerAt i (k.val+1))}

theorem source_faces (f : Fin 23) :
    kindSlots (faceKind f) = {centerSlot (DiskCovering.N23.Lower.Candidate.ContactMechanics.faceOwner f 0),
      centerSlot (DiskCovering.N23.Lower.Candidate.ContactMechanics.faceOwner f 1),centerSlot (DiskCovering.N23.Lower.Candidate.ContactMechanics.faceOwner f 2)} := by
  have h : ∀ f : Fin 23, kindSlots (faceKind f) =
      {centerSlot (DiskCovering.N23.Lower.Candidate.ContactMechanics.faceOwner f 0),centerSlot (DiskCovering.N23.Lower.Candidate.ContactMechanics.faceOwner f 1),
        centerSlot (DiskCovering.N23.Lower.Candidate.ContactMechanics.faceOwner f 2)} := by native_decide
  exact h f

theorem source_boundary (b : Fin 15) : centerSlot (DiskCovering.N23.Lower.Candidate.Input.boundaryCenters[b.val]!) = Slot.outer b := by
  have h : ∀ b : Fin 15, centerSlot (DiskCovering.N23.Lower.Candidate.Input.boundaryCenters[b.val]!) = Slot.outer b := by native_decide
  exact h b

namespace Shape
variable {D : StrictVoronoiCover} (P : Shape D)

def site : Slot → Fin D.m
  | .outer j => D.boundary.owner (P.outerIndex j)
  | .shallow i => D.centralBoundary.vertex (P.rimIndex i)
  | .deep => D.centralRoot.val
def centerSite (i : Fin 23) : Fin D.m := P.site (centerSlot i)
def kindFace : FaceKind → D.Face
  | .wheel i => D.centralBoundary.insideFace (P.rimIndex i)
  | .rim i => D.centralBoundary.outsideFace (P.rimIndex i)
  | .fan i k => D.fanFace (P.rimIndex i) ⟨k.val,by simp [P.fan_pattern]⟩
def face (f : Fin 23) : D.Face := P.kindFace (faceKind f)

theorem kindFace_vertices (k : FaceKind) : (P.kindFace k).val = (kindSlots k).image P.site := by
  cases k with
  | wheel i =>
    rw [kindFace,D.wheel_insideFace_vertices P.deep P.degree_eq_shell]
    simp [kindSlots,site,P.rimIndex_next]
  | rim i =>
    rw [kindFace,D.support_face_vertices,P.rimIndex_next,P.support_outer]
    simp [kindSlots,site]
  | fan i k =>
    rw [kindFace,D.fanFace_vertices P.outside,P.fan_owner_outer,P.fan_owner_outer]
    simp [kindSlots,site]

theorem face_members (f : Fin 23) (j : Fin 3) :
    P.centerSite (DiskCovering.N23.Lower.Candidate.ContactMechanics.faceOwner f j) ∈ (P.face f).val := by
  rw [face,P.kindFace_vertices,source_faces]
  apply Finset.mem_image.mpr
  refine ⟨centerSlot (DiskCovering.N23.Lower.Candidate.ContactMechanics.faceOwner f j),?_,rfl⟩
  fin_cases j <;> simp

def chart : Classification.CyclicLift.Chart 15 (gapCap : ℝ) := (D.framedChart P.frame).cast P.boundary

theorem chart_point (i : Anchor) : P.chart.point i = D.framedAnchor P.frame (Fin.cast P.boundary.symm i) := by
  rw [chart,Classification.CyclicLift.Chart.cast_point,D.framedAnchor_eq]

def point (v : Vertex) : Point :=
  if h : v.val < 23 then D.framedPoint P.frame (D.center (P.centerSite ⟨v.val,h⟩))
  else if h : v.val < 46 then D.framedPoint P.frame (D.witness (P.face ⟨v.val-23,by omega⟩))
  else P.chart.point ⟨v.val-46,by omega⟩

theorem point_center (i : Fin 23) : P.point (rawCenter i) = D.framedPoint P.frame (D.center (P.centerSite i)) := by
  simp [point,rawCenter,i.isLt]
theorem point_face (f : Fin 23) : P.point (rawFace f) = D.framedPoint P.frame (D.witness (P.face f)) := by
  have h0 : ¬23+f.val < 23 := by omega
  have h1 : 23+f.val < 46 := by omega
  simp [point,rawFace,h0,h1]
theorem point_anchor (b : Anchor) : P.point (rawAnchor b) = P.chart.point b := by
  have h0 : ¬46+b.val < 23 := by omega
  have h1 : ¬46+b.val < 46 := by omega
  simp [point,rawAnchor,h0,h1]

theorem center_boundary (b : Anchor) :
    P.centerSite (DiskCovering.N23.Lower.Candidate.Input.boundaryCenters[b.val]!) = D.framedOwner P.frame (Fin.cast P.boundary.symm b) := by
  rw [centerSite,source_boundary]
  rfl

theorem face_rod (f : Fin 23) (j : Fin 3) :
    sqDist (P.point (rawCenter (DiskCovering.N23.Lower.Candidate.ContactMechanics.faceOwner f j))) (P.point (rawFace f)) ≤ D.rho^2 := by
  rw [P.point_center,P.point_face,sqDist_swap]
  exact D.framed_face_rod P.frame (P.face f) (P.face_members f j)

theorem anchor_rod (b : Anchor) (j : Fin 2) :
    sqDist (P.point (rawCenter (DiskCovering.N23.Lower.Candidate.ContactMechanics.boundaryOwner b j))) (P.point (rawAnchor b)) ≤ D.rho^2 := by
  have h := D.framed_anchor_rods P.frame (Fin.cast P.boundary.symm b)
  have hn : Fin.cast P.boundary.symm (finRotate 15 b) = finRotate D.B (Fin.cast P.boundary.symm b) := by
    apply Fin.ext
    simp only [Fin.val_cast,finRotate_val,P.boundary]
  rcases (show ∀ j : Fin 2, j=0 ∨ j=1 by decide +kernel) j with rfl | rfl
  · rw [P.point_center,P.point_anchor,P.chart_point,sqDist_swap]
    rw [show DiskCovering.N23.Lower.Candidate.ContactMechanics.boundaryOwner b 0=DiskCovering.N23.Lower.Candidate.Input.boundaryCenters[b.val]! from rfl,
      P.center_boundary]
    exact h.1
  · rw [P.point_center,P.point_anchor,P.chart_point,sqDist_swap]
    have hsite := P.center_boundary (finRotate 15 b)
    rw [hn] at hsite
    have ho : DiskCovering.N23.Lower.Candidate.ContactMechanics.boundaryOwner b 1 =
        DiskCovering.N23.Lower.Candidate.Input.boundaryCenters[(finRotate 15 b).val]! := by
      change DiskCovering.N23.Lower.Candidate.Input.boundaryCenters[(b.val+1)%15]! = DiskCovering.N23.Lower.Candidate.Input.boundaryCenters[(finRotate 15 b).val]!
      rw [finRotate_val b]
    rw [ho,hsite]
    exact h.2

theorem rod_bound (e : Rod) : length (vsub (P.point (rawEdge e).1) (P.point (rawEdge e).2)) ≤ D.rho := by
  have hs : sqDist (P.point (rawEdge e).1) (P.point (rawEdge e).2) ≤ D.rho^2 := by
    obtain ⟨s,rfl⟩ := DiskCovering.N23.Lower.Candidate.RootStress.rodEquiv.surjective e
    rcases s with ⟨f,j⟩ | ⟨b,j⟩
    · rw [show DiskCovering.N23.Lower.Candidate.RootStress.rodEquiv (Sum.inl (f,j)) = DiskCovering.N23.Lower.Candidate.RootStress.encode (Sum.inl (f,j)) from rfl,
        DiskCovering.N23.Lower.Candidate.RootStress.rawEdge_face]
      exact P.face_rod f j
    · rw [show DiskCovering.N23.Lower.Candidate.RootStress.rodEquiv (Sum.inr (b,j)) = DiskCovering.N23.Lower.Candidate.RootStress.encode (Sum.inr (b,j)) from rfl,
        DiskCovering.N23.Lower.Candidate.RootStress.rawEdge_outer]
      exact P.anchor_rod b j
  have hl := length_sq (vsub (P.point (rawEdge e).1) (P.point (rawEdge e).2))
  change _ = sqDist _ _ at hl
  nlinarith [length_nonneg (vsub (P.point (rawEdge e).1) (P.point (rawEdge e).2)),D.radius_nonneg]

def gap (i : Anchor) : ℝ := P.chart.turn i.succ-P.chart.turn i.castSucc

theorem gap_nonneg (i : Anchor) : 0 ≤ P.gap i := (P.chart.adjacent i).1
theorem gap_le (i : Anchor) : P.gap i ≤ (candidateAngleCap : ℝ) := by
  exact (P.chart.adjacent i).2.trans (by norm_num [gapCap,candidateAngleCap])

theorem gap_sum : (∑ i, P.gap i) = 1 := by
  have h := DiskCovering.N23.Lower.Candidate.AngleSimplex.lifted_gaps_sum P.chart.naturalTurn P.chart.naturalTurn_period
  simpa only [gap,← P.chart.naturalTurn_fin,Fin.val_succ,Fin.val_castSucc] using h

theorem anchor_gap (i : Anchor) : P.point (rawAnchor i) =
    (Real.cos (2*Real.pi*(∑ j : Anchor, if j < i then P.gap j else 0)),
     Real.sin (2*Real.pi*(∑ j : Anchor, if j < i then P.gap j else 0))) := by
  have hp := DiskCovering.N23.Lower.Candidate.AngleSimplex.lifted_prefix P.chart.naturalTurn i
  have h0 : P.chart.naturalTurn 0 = 0 :=
    (P.chart.naturalTurn_fin 0).trans P.chart.initial
  have hi : P.chart.naturalTurn i.val = P.chart.turn i.castSucc := P.chart.naturalTurn_fin i.castSucc
  simp only [h0,sub_zero,hi] at hp
  have hprefix : (∑ j : Anchor, if j < i then P.gap j else 0) = P.chart.turn i.castSucc := by
    simpa only [gap,← P.chart.naturalTurn_fin,Fin.val_succ,Fin.val_castSucc] using hp
  rw [P.point_anchor,hprefix]
  rfl

/-- The original candidate network, physically labeled on the actual
cover, with a single common circle frame and its original witnesses. -/
def realization : DiskCovering.N23.Lower.Candidate.Network.GappedRealization D.rho where
  point := P.point
  gap := P.gap
  gap_nonneg := P.gap_nonneg
  gap_le := P.gap_le
  gap_sum := P.gap_sum
  anchor := P.anchor_gap
  rods := P.rod_bound

include P in
theorem radius_le : radius ≤ D.rho := DiskCovering.N23.Lower.Candidate.radius_le_of_realization P.realization

end Shape

theorem radius_le_of_m7 (D : StrictVoronoiCover)
    (hB : D.B = 15) (hS : D.centralBoundary.size = 7) (hz : D.centralDeep.card = 1)
    (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) (hm : D.rootDegree = 7)
    (hf : ∀ i, 2 ≤ D.fanLength i) : radius ≤ D.rho :=
  (Shape.mk hB hS hz hq hc hm hf).radius_le

end
end DiskCovering.N23.Lower.Candidate.ActualWheel
