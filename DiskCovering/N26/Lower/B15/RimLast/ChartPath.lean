module

public import DiskCovering.N26.Lower.B15.RimLast.ActualChartTurns
public import DiskCovering.N26.Lower.B15.Macro.Paths
public import DiskCovering.N26.Lower.Minimality.FanTransport

@[expose] public section

namespace DiskCovering.N26.Lower.B15.RimLast.Residual.B15RimLast.ChartPath
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.N26.Lower.Residual (OriginalNode index planePoint)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical Macro.Residual.B15Macro.Angles
open DiskCovering.N26.Lower.Residual.FanTopology (Face Faces Label)
open Exact.Certificate.CompactStream

structure Segment where
  first : Fin 15
  last : Fin 15
  nextNodes : List Nat

structure Route where
  word : List (List Nat)
  first : Fin 15
  segments : List Segment

def label (k v : Nat) : Label :=
  if v<15 then .pin v else if v<30+k then .site (v-15) else .witness (v-(30+k))

def walk (k : Nat) (fs : Faces) (last : Nat) : Nat → List Nat → Bool
  | a,[] => decide (a=last)
  | a,b::bs =>
    (allowed fs (label k a) (label k b) || allowed fs (label k b) (label k a)) &&
      walk k fs last b bs

def Segment.checked (k : Nat) (fs : Faces) (s : Segment) : Bool :=
  let n := s.nextNodes.length
  decide ((n=2 ∨ n=4 ∨ n=6 ∨ n=8) ∧ (relative s.first s.last).val≤7) &&
    walk k fs s.last.val s.first.val s.nextNodes

def Segment.fee (s : Segment) : ℚ :=
  Macro.Residual.B15Macro.Paths.limit s.nextNodes.length - (if s.last<s.first then 1 else 0)

def chain (first : Fin 15) : Fin 15 → List Segment → Bool
  | a,[] => decide (a=first)
  | a,s::ss => decide (s.first=a) && chain first s.last ss

def Route.faces (r : Route) : Faces := Minimality.FanAddress.outside r.word

def Route.checked (r : Route) : Bool :=
  r.segments.all (Segment.checked r.word.length r.faces) &&
    (chain r.first r.first r.segments && decide ((r.segments.map Segment.fee).sum<0))

def readSegment : Reader Segment := fun c => do
  let (a,c) ← Macro.Residual.B15Macro.index 15 c
  let (b,c) ← Macro.Residual.B15Macro.index 15 c
  let (ns,c) ← readList readNat c
  return (⟨a,b,ns⟩,c)

def readRoute : Reader Route := fun c => do
  let (w,c) ← readList (readList readNat) c
  let (a,c) ← Macro.Residual.B15Macro.index 15 c
  let (ss,c) ← readList readSegment c
  return (⟨w,a,ss⟩,c)

def routes (d : Payload) := (parse d (readList readRoute)).getD []

def verified (d : Payload) : Bool :=
  match parse d (readList readRoute) with
  | some rs => rs.all Route.checked
  | none => false

theorem route_verified {d : Payload} (ok : verified d=true) {r : Route} (hit : r∈routes d) :
    r.checked=true := by
  cases e : parse d (readList readRoute) with
  | none => simp [verified,e] at ok
  | some rs =>
    simp only [verified,e] at ok
    simp only [routes,e,Option.getD_some] at hit
    exact List.all_eq_true.mp ok r hit

private theorem telescope (x : Fin 15 → ℝ) (first a : Fin 15) (ss : List Segment)
    (join : chain first a ss=true)
    (step : ∀ s∈ss, x s.last-x s.first≤(s.fee:ℝ)) :
    x first-x a ≤ ((ss.map Segment.fee).sum:ℝ) := by
  induction ss generalizing a with
  | nil =>
    have e : a=first := of_decide_eq_true join
    simp [e]
  | cons s ss ih =>
    obtain ⟨h,tail⟩ := Bool.and_eq_true_iff.mp join
    have e : s.first=a := of_decide_eq_true h
    have head := step s (.head _)
    have rest := ih s.last tail (fun t ht => step t (.tail _ ht))
    rw [e] at head
    simp only [List.map_cons,List.sum_cons,Rat.cast_add]
    linarith only [head,rest]

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces} (T : DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart D fs)

def point (k v : Nat) : Point :=
  planePoint T.reverse ((T.node (label k v)).point D)

theorem at_pin (k : Nat) (i : Fin 15) : point T k i.val=chartPin T i := by
  have e : label k i.val=.pin i.val := by simp [label,i.isLt]
  rw [point,e]
  change planePoint T.reverse (D.boundary.switch (T.pin ⟨i.val%15,by omega⟩))=_
  have idx : (⟨i.val%15,by omega⟩ : Fin 15)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [idx]
  rfl

theorem edge (k a b : Nat) (hR : R≤workingUpper)
    (ok : allowed fs (label k a) (label k b)=true) :
    length (vsub (point T k a) (point T k b))≤workingUpper := by
  have inc := T.realization.rods _ _ ok
  have raw := DiskCovering.N26.Lower.Residual.OriginalNode.incidence_sq D inc
  have iso (p q : Point) : sqDist (planePoint T.reverse p) (planePoint T.reverse q) = sqDist p q := by
    cases T.reverse with
    | false => rfl
    | true => simp [planePoint,sqDist]; ring
  apply length_le_of_sq_le workingUpper_pos.le
  change sqDist (planePoint T.reverse ((T.node (label k a)).point D))
    (planePoint T.reverse ((T.node (label k b)).point D))≤workingUpper^2
  rw [iso]
  exact raw.trans (by simpa only [pow_two] using mul_self_le_mul_self D.radius_nonneg (D.rho_lt.trans_le hR).le)

theorem walk_length (k last : Nat) (hR : R≤workingUpper)
    (a : Nat) (xs : List Nat) (h : walk k fs last a xs=true) :
    length (vsub (point T k a) (point T k last)) ≤ xs.length*workingUpper := by
  induction xs generalizing a with
  | nil =>
    have e : a=last := of_decide_eq_true h
    simp [e,vsub,sqNorm,length]
  | cons b bs ih =>
    obtain ⟨yes,tail⟩ := Bool.and_eq_true_iff.mp h
    have head : length (vsub (point T k a) (point T k b))≤workingUpper := by
      rcases Bool.or_eq_true_iff.mp yes with f|g
      · exact edge T k a b hR f
      · rw [length_vsub_swap]
        exact edge T k b a hR g
    have rest := ih b tail
    have tri := length_vsub_triangle (point T k a) (point T k b) (point T k last)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [head,rest,tri]

theorem Segment.upper (s : Segment) (hR : R≤workingUpper) (k : Nat)
    (ok : s.checked k fs=true) (θ : Fin 15 → ℝ) (geom : PhysicalGaps θ)
    (switches : ∀ i,chartPin T i=DiskCovering.N26.Lower.Candidate.unitAt (θ i)) :
    θ s.last/(2*Real.pi)-θ s.first/(2*Real.pi)≤(s.fee:ℝ) := by
  obtain ⟨kl,path⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨kind,span⟩ := of_decide_eq_true kl
  have dist := walk_length T k s.last.val hR s.first.val s.nextNodes path
  rw [at_pin,at_pin,switches,switches] at dist
  have cast : (((if s.last<s.first then 1 else 0):ℚ):ℝ)=(if s.last<s.first then 1 else 0) := by
    split_ifs <;> norm_num
  unfold Segment.fee
  rw [Rat.cast_sub,cast]
  exact Macro.Residual.B15Macro.Paths.physical_step geom s.first s.last s.nextNodes.length kind span dist

theorem excludes_chart (r : Route) (ok : r.checked=true)
    (T : DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart D r.faces) (hR : R≤workingUpper) : False := by
  obtain ⟨valid,tree⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨join,bad⟩ := Bool.and_eq_true_iff.mp tree
  obtain ⟨θ,geom,switches⟩ := chart_angles T hR
  have result := telescope (fun a => θ a/(2*Real.pi)) r.first r.first r.segments join (by
    intro s hs
    exact s.upper T hR r.word.length (List.all_eq_true.mp valid s hs) θ geom switches)
  have ne : (r.segments.map Segment.fee).sum<0 := of_decide_eq_true bad
  have neg : (((r.segments.map Segment.fee).sum:ℚ):ℝ)<0 := by exact_mod_cast ne
  linarith only [result,neg]

end
end DiskCovering.N26.Lower.B15.RimLast.Residual.B15RimLast.ChartPath
