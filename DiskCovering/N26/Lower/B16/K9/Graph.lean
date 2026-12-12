module

public import DiskCovering.N26.Lower.B16.K9.Screen
public import DiskCovering.Exact.Root.IntegerDifferenceClosure

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open Uniform.Residual.B16Uniform Uniform.Residual.B16Uniform.Census DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Candidate Candidate.Response
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock Classification.ActualCentral DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators

abbrev Node := Anchor ⊕ Label

def nodeList : List Node := (List.finRange 16).map Sum.inl ++ (List.finRange 10).map Sum.inr

def touches (p : Shell → Anchor) (a : Anchor) (v : Label) : Bool :=
  if h : v.val<9 then decide (a∈guards p ⟨v.val,h⟩) else false

def edge (p : Shell → Anchor) (c : Nat) : Node → Node → Bool
  | .inl a,.inl b => decide (a=b ∨ finRotate 16 a=b ∨ finRotate 16 b=a)
  | .inl a,.inr v | .inr v,.inl a => touches p a v
  | .inr i,.inr j => decide (i=j) || (List.finRange 120).any (fun f =>
      c.testBit f.val && decide (i∈triple f ∧ j∈triple f))

def reachable (p : Shell → Anchor) (c : Nat) : Nat → Node → Node → Bool
  | 0,a,b => decide (a=b)
  | k+1,a,b => nodeList.any fun j => edge p c a j && reachable p c k j b

def endpoints (a : Anchor) : List Node := [.inl a,.inl (finRotate 16 a)]

def path (p : Shell → Anchor) (c n : Nat) (a b : Anchor) : Bool :=
  (endpoints a).any fun i => (endpoints b).any fun j => reachable p c n i j

def millis (i : Fin 4) : Nat := ![76,156,249,389] i

def price (p : Shell → Anchor) (c : Nat) (i j : Anchor) : Nat :=
  let span := (relative i j).val
  let base := min 1000 (span*76)
  if span≤8 then
    ((List.finRange 4).filter (fun h => path p c h.val i j)).foldl (fun init h => min init (millis h)) base
  else base

def gapMatrix (p : Shell → Anchor) (c : Nat) := DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixOfFn (B:=16) (fun i j =>
  (price p c i j : ℤ)-(if j < i then 1000 else 0))

def consistent (p : Shell → Anchor) (c : Nat) : Bool :=
  let M := DiskCovering.Exact.Root.IntegerDifferenceClosure.closeFrom 16 1000 (gapMatrix p c)
  (List.finRange 16).all (fun k => decide (0≤DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet 1000 M k k))

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary) (s9 : A.rim.size=9)

private def atNode (hb : D.B=16) : Node → Fin D.m
  | .inl a => outerSite A s9 hb a
  | .inr v => label A s9 v

private theorem common_rod (t : D.Face) {a b : Fin D.m} (ha : a∈t.val) (hb : b∈t.val) :
    length (vsub (D.center a) (D.center b))≤2*D.rho :=
  Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods t ha) (D.witness_rods t hb)

private theorem cross_rod (hb : D.B=16) (a : Anchor) (v : Label) (hit : touches (position A s9 hb) a v=true) :
    length (vsub (D.center (outerSite A s9 hb a)) (D.center (label A s9 v)))≤2*D.rho := by
  by_cases h : v.val<9
  · have hg : a∈guards (position A s9 hb) ⟨v.val,h⟩ := of_decide_eq_true (by simpa [touches,h] using hit)
    obtain ⟨t,hu,hv⟩ := endpoint A s9 hb _ hg
    apply common_rod t hu
    simpa [label,h,physicalSite] using hv
  · simp [touches,h] at hit

private theorem adjacent_owner (hb : D.B=16) (i : Anchor) :
    length (vsub (D.center (outerSite A s9 hb i)) (D.center (outerSite A s9 hb (finRotate 16 i))))≤2*D.rho := by
  have h := D.boundary.switch_cells (pinMap A s9 hb i)
  unfold outerSite
  rw [pinMap_forward A s9 hb i]
  exact Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (cell_distance_le D.covering h.1) (cell_distance_le D.covering h.2)

private theorem edge_length (hb : D.B=16) (a b : Node)
    (yes : edge (position A s9 hb) (code (actualFaces A s9)) a b=true) :
    length (vsub (D.center (atNode A s9 hb a)) (D.center (atNode A s9 hb b)))≤2*D.rho := by
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      have h : x=y ∨ finRotate 16 x=y ∨ finRotate 16 y=x := of_decide_eq_true yes
      rcases h with rfl|rfl|rfl
      · simp [vsub,length,sqNorm,D.radius_nonneg]
      · exact adjacent_owner A s9 hb x
      · rw [length_vsub_swap]; exact adjacent_owner A s9 hb y
    | inr v => exact cross_rod A s9 hb x v yes
  | inr x =>
    cases b with
    | inl a => rw [length_vsub_swap]; exact cross_rod A s9 hb a x yes
    | inr y =>
      rcases Bool.or_eq_true_iff.mp yes with equal|hface
      · obtain rfl := of_decide_eq_true equal; simp [vsub,length,sqNorm,D.radius_nonneg]
      obtain ⟨f,_,h⟩ := List.any_eq_true.mp hface
      obtain ⟨bit,sites⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hx,hy⟩ := of_decide_eq_true sites
      have source := (Finset.mem_filter.mp ((bit_faces _ _).mp bit)).2
      let t : D.Face := ⟨(triple f).image (label A s9),(Finset.mem_filter.mp source).1⟩
      exact common_rod t (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)

private theorem reached (hb : D.B=16) (n : Nat) (a b : Node)
    (h : reachable (position A s9 hb) (code (actualFaces A s9)) n a b=true) :
    length (vsub (D.center (atNode A s9 hb a)) (D.center (atNode A s9 hb b)))≤(2*n:Nat)*D.rho := by
  induction n generalizing a with
  | zero =>
    obtain rfl := of_decide_eq_true h
    simp [vsub,length,sqNorm]
  | succ n ih =>
    obtain ⟨w,_,hw⟩ := List.any_eq_true.mp h
    obtain ⟨edge,rest⟩ := Bool.and_eq_true_iff.mp hw
    have dx := edge_length A s9 hb a w edge
    have dy := ih w rest
    have tri := length_vsub_triangle (D.center (atNode A s9 hb a)) (D.center (atNode A s9 hb w))
      (D.center (atNode A s9 hb b))
    push_cast at dy ⊢
    linarith only [tri,dx,dy]

private theorem boundary_end (hb : D.B=16) {a : Anchor} {v : Node} (hv : v∈endpoints a) :
    length (vsub (actualPin A s9 hb a) (D.center (atNode A s9 hb v)))≤D.rho := by
  have both := D.boundary.switch_cells (pinMap A s9 hb a)
  simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl
  · exact length_le_radius_of_sqDist_le D.radius_nonneg (cell_distance_le D.covering both.1)
  · simp only [atNode,actualPin,outerSite]
    rw [pinMap_forward A s9 hb a]
    exact length_le_radius_of_sqDist_le D.radius_nonneg (cell_distance_le D.covering both.2)

theorem physical_path (hb : D.B=16) (n : Nat) (a b : Anchor)
    (h : path (position A s9 hb) (code (actualFaces A s9)) n a b=true) :
    length (vsub (actualPin A s9 hb a) (actualPin A s9 hb b))≤(2*n+2:Nat)*D.rho := by
  obtain ⟨x,hx,rest⟩ := List.any_eq_true.mp h
  obtain ⟨y,hy,road⟩ := List.any_eq_true.mp rest
  have first := boundary_end A s9 hb hx
  have middle := reached A s9 hb n x y road
  have last := boundary_end A s9 hb hy
  rw [length_vsub_swap] at last
  let xx := D.center (atNode A s9 hb x)
  let yy := D.center (atNode A s9 hb y)
  have t₁ := length_vsub_triangle (actualPin A s9 hb a) xx yy
  have t₂ := length_vsub_triangle (actualPin A s9 hb a) yy (actualPin A s9 hb b)
  dsimp [xx,yy] at t₁ t₂
  push_cast at middle ⊢
  linarith only [first,middle,last,t₁,t₂]

end
end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
