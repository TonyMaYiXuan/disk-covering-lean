module

public import DiskCovering.N18.Lower.Classification.DataKernels
public import Mathlib.Data.List.Basic
meta import DiskCovering.N18.Lower.Classification.DataKernels

@[expose] public section

/-!
Finite inner disks with zero or one interior vertex.

`PolygonDissection` and `StarDissection` describe combinatorial decompositions,
not geometric coverage and not membership in a saved certificate table. Their
constructors carry the actual triangles. The generator is proved complete for
these decompositions. The separate geometric obligation is to obtain such a
decomposition from the actual straight-line triangulated inner disk.
-/
namespace DiskCovering.N18.Lower.Classification.Census

/-- Lexicographic comparison using an explicit comparison on entries. -/
def lexLE {α : Type} (le : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if le a b then
      if le b a then lexLE le as bs else true
    else false

def faceCode (fs : Faces) : Faces :=
  (fs.map (fun f => f.mergeSort (fun a b => decide (a ≤ b)))).mergeSort
    (lexLE (fun a b => decide (a ≤ b)))

/-- The action fixes the possible deep label k. -/
structure DihedralAction where
  shift : Nat
  reflect : Bool
  deriving DecidableEq, Repr

def actions (k : Nat) : List DihedralAction :=
  (List.range k).flatMap fun s => [⟨s, false⟩, ⟨s, true⟩]

def actVertex (k : Nat) (a : DihedralAction) (v : Nat) : Nat :=
  if v < k then
    if a.reflect then (a.shift + k - v) % k else (a.shift + v) % k
  else v

def actFaces (k : Nat) (a : DihedralAction) (fs : Faces) : Faces :=
  faceCode (fs.map (fun f => f.map (actVertex k a)))

/-- A root-edge recursion through a genuinely specified polygon. The split
index is strictly interior. There is no call to a table or a checker here. -/
inductive PolygonDissection : List Nat → Faces → Prop
  | degenerate {v : List Nat} (h : v.length < 3) :
      PolygonDissection v []
  | split {v : List Nat} {left right : Faces} (j : Nat)
      (hj : 0 < j) (hjlast : j + 1 < v.length)
      (hl : PolygonDissection (v.take (j + 1)) left)
      (hr : PolygonDissection (v.drop j) right) :
      PolygonDissection v
        (faceCode (left ++ right ++ [[v.getD 0 0, v.getD j 0,
          v.getD (v.length - 1) 0]]))

/-- Fuel only makes the finite computation structurally recursive. A polygon
with n vertices requires at most n fuel, as `polygon_complete` proves. -/
def polygonGenerate : Nat → List Nat → List Faces
  | 0, v => if v.length < 3 then [[]] else []
  | fuel + 1, v => if v.length < 3 then [[]] else
      (List.range (v.length - 2)).flatMap fun t =>
        let j := t + 1
        (polygonGenerate fuel (v.take (j + 1))).flatMap fun left =>
          (polygonGenerate fuel (v.drop j)).map fun right =>
            faceCode (left ++ right ++ [[v.getD 0 0, v.getD j 0,
              v.getD (v.length - 1) 0]])

theorem polygon_complete {v : List Nat} {fs : Faces}
    (h : PolygonDissection v fs) :
    ∀ fuel, v.length ≤ fuel → fs ∈ polygonGenerate fuel v := by
  induction h with
  | degenerate h =>
      intro fuel hf
      cases fuel <;> simp [polygonGenerate, h]
  | @split v left right j hj hjlast hl hr ihl ihr =>
      intro fuel hf
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hlarge : ¬v.length < 3 := by omega
          have hleft : (v.take (j + 1)).length ≤ fuel := by
            simp only [List.length_take]
            omega
          have hright : (v.drop j).length ≤ fuel := by
            simp only [List.length_drop]
            omega
          simp only [polygonGenerate, ite_eq_right hlarge]
          apply List.mem_flatMap.mpr
          refine ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩
          have hj' : j - 1 + 1 = j := by omega
          simp only [hj']
          apply List.mem_flatMap.mpr
          refine ⟨left, ihl fuel hleft, ?_⟩
          exact List.mem_map.mpr ⟨right, ihr fuel hright, rfl⟩

theorem polygon_sound {fuel : Nat} {v : List Nat} {fs : Faces}
    (h : fs ∈ polygonGenerate fuel v) : PolygonDissection v fs := by
  induction fuel generalizing v fs with
  | zero =>
      by_cases hv : v.length < 3
      · simp only [polygonGenerate, ite_eq_left hv, List.mem_singleton] at h
        subst fs
        exact .degenerate hv
      · simp [polygonGenerate, hv] at h
  | succ fuel ih =>
      by_cases hv : v.length < 3
      · simp only [polygonGenerate, ite_eq_left hv, List.mem_singleton] at h
        subst fs
        exact .degenerate hv
      · simp only [polygonGenerate, ite_eq_right hv] at h
        obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp h
        obtain ⟨left, hl, h⟩ := List.mem_flatMap.mp h
        obtain ⟨right, hr, rfl⟩ := List.mem_map.mp h
        have ht' := List.mem_range.mp ht
        exact .split (t + 1) (by omega) (by omega) (ih hl) (ih hr)

/-- An order-preserving choice of actual boundary vertices. -/
inductive BoundarySelection : List Nat → List Nat → Prop
  | nil : BoundarySelection [] []
  | skip {xs ys : List Nat} (a : Nat) (h : BoundarySelection xs ys) :
      BoundarySelection xs (a :: ys)
  | take {xs ys : List Nat} (a : Nat) (h : BoundarySelection xs ys) :
      BoundarySelection (a :: xs) (a :: ys)

def selections : List Nat → List (List Nat)
  | [] => [[]]
  | a :: xs => let tail := selections xs
              tail ++ tail.map (fun ys => a :: ys)

theorem selection_complete {xs ys : List Nat} (h : BoundarySelection xs ys) :
    xs ∈ selections ys := by
  induction h with
  | nil => simp [selections]
  | skip a h ih => exact List.mem_append_left _ ih
  | take a h ih =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

def cyclicPairs (xs : List Nat) : List (Nat × Nat) :=
  (List.range xs.length).map fun i =>
    (xs.getD i 0, xs.getD ((i + 1) % xs.length) 0)

def gapPath (k : Nat) (p : Nat × Nat) : List Nat :=
  (List.range ((p.2 + k - p.1) % k + 1)).map fun j => (p.1 + j) % k

def starFaces (k : Nat) (neighbors : List Nat) : Faces :=
  (cyclicPairs neighbors).map fun p => [k, p.1, p.2]

def gapPaths (k : Nat) (neighbors : List Nat) : List (List Nat) :=
  (cyclicPairs neighbors).map (gapPath k)

def products {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (products xss).map fun ys => x :: ys

theorem products_complete {α β : Type} (gen : α → List β) (R : α → β → Prop)
    (hgen : ∀ a b, R a b → b ∈ gen a) {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) : bs ∈ products (as.map gen) := by
  induction h with
  | nil => simp [products]
  | @cons a b as bs hab htail ih =>
      simp only [List.map_cons, products]
      apply List.mem_flatMap.mpr
      exact ⟨b, hgen a b hab, List.mem_map.mpr ⟨bs, ih, rfl⟩⟩

/-- The unique deep point has at least four genuine neighbors. Each gap is
filled by a polygon dissection, and every triangle is retained literally. -/
inductive StarDissection (k : Nat) : Faces → Prop
  | mk (neighbors : List Nat) (caps : List Faces)
      (selected : BoundarySelection neighbors (List.range k))
      (degree : 4 ≤ neighbors.length)
      (fill : List.Forall₂ PolygonDissection (gapPaths k neighbors) caps) :
      StarDissection k (faceCode (starFaces k neighbors ++ caps.flatten))

def starGenerate (k : Nat) : List Faces :=
  (selections (List.range k)).flatMap fun ns =>
    if 4 ≤ ns.length then
      (products ((gapPaths k ns).map (polygonGenerate k))).map fun caps =>
        faceCode (starFaces k ns ++ caps.flatten)
    else []

theorem gapPath_length_le {k : Nat} (hk : 0 < k) (p : Nat × Nat) :
    (gapPath k p).length ≤ k := by
  simp only [gapPath, List.length_map, List.length_range]
  have := Nat.mod_lt (p.2 + k - p.1) hk
  omega

theorem star_complete {k : Nat} (hk : 0 < k) {fs : Faces}
    (h : StarDissection k fs) : fs ∈ starGenerate k := by
  rcases h with ⟨ns, caps, hns, hdegree, hfill⟩
  simp only [starGenerate]
  apply List.mem_flatMap.mpr
  refine ⟨ns, selection_complete hns, ?_⟩
  simp only [ite_eq_left hdegree]
  apply List.mem_map.mpr
  refine ⟨caps, ?_, rfl⟩
  have hbounded : ∀ v ∈ gapPaths k ns, v.length ≤ k := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    exact gapPath_length_le hk p
  have build : ∀ (vs : List (List Nat)) (fss : List Faces),
      List.Forall₂ PolygonDissection vs fss →
      (∀ v ∈ vs, v.length ≤ k) →
      fss ∈ products (vs.map (polygonGenerate k)) := by
    intro vs fss h
    induction h with
    | nil => intro _; simp [products]
    | @cons v fs vs fss hhead htail ih =>
        intro hb
        simp only [List.map_cons, products]
        apply List.mem_flatMap.mpr
        refine ⟨fs, polygon_complete hhead k (hb v (by simp)), ?_⟩
        apply List.mem_map.mpr
        refine ⟨fss, ih (fun w hw => hb w (by simp [hw])), rfl⟩
  exact build _ _ hfill hbounded

inductive DiskDissection : Nat → Nat → Faces → Prop
  | polygon {k : Nat} {fs : Faces}
      (h : PolygonDissection (List.range k) fs) : DiskDissection k 0 fs
  | star {k : Nat} {fs : Faces} (h : StarDissection k fs) : DiskDissection k 1 fs

def diskGenerate (k deep : Nat) : List Faces :=
  if deep = 0 then polygonGenerate k (List.range k)
  else if deep = 1 then starGenerate k else []

theorem disk_complete {k deep : Nat} (hk : 0 < k) {fs : Faces}
    (h : DiskDissection k deep fs) : fs ∈ diskGenerate k deep := by
  cases h with
  | polygon h => simpa [diskGenerate] using polygon_complete h k (by simp)
  | star h => simpa [diskGenerate] using star_complete hk h

/-- This checks actual triangle lists, never digests or filenames. -/
def kernelCoverageCheck : Bool :=
  branches.all fun b => (diskGenerate b.k b.deep).all fun fs =>
    kernels.any fun ker => decide (ker.branch = b) &&
      (actions b.k).any (fun a => decide (actFaces b.k a fs = ker.faces))

def kernelMembershipCheck : Bool :=
  kernels.all fun ker => (diskGenerate ker.branch.k ker.branch.deep).contains ker.faces

def kernelSeparationCheck : Bool :=
  kernels.all fun x => kernels.all fun y =>
    if x.branch = y.branch then
      (actions x.branch.k).all fun a =>
        if actFaces x.branch.k a x.faces = y.faces then decide (x = y) else true
    else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kernelCoverageCheck_ok : kernelCoverageCheck = true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kernelMembershipCheck_ok : kernelMembershipCheck = true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kernelSeparationCheck_ok : kernelSeparationCheck = true := by native_decide

theorem kernel_count : kernels.length = 15 := by native_decide

theorem kernel_branch_counts :
    branches.map (fun b => (kernels.filter (fun ker => decide (ker.branch = b))).length)
      = [4, 5, 3, 2, 1] := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem labeled_disk_counts :
    branches.map (fun b => (diskGenerate b.k b.deep).length) = [42, 28, 14, 6, 5] := by
  native_decide

/-- Every decomposition in one of the five numerical branches has an actual
listed kernel and a literal dihedral face transport. The geometric theorem
constructing the decomposition is intentionally not assumed implicitly. -/
theorem dissection_to_kernel {b : Branch} (hb : b ∈ branches)
    (hk : 0 < b.k) {fs : Faces} (h : DiskDissection b.k b.deep fs) :
    ∃ ker ∈ kernels, ker.branch = b ∧
      ∃ a ∈ actions b.k, actFaces b.k a fs = ker.faces := by
  have hc := List.all_eq_true.mp kernelCoverageCheck_ok b hb
  have hd := List.all_eq_true.mp hc fs (disk_complete hk h)
  obtain ⟨ker, hker, hyes⟩ := List.any_eq_true.mp hd
  have hp := Bool.and_eq_true_iff.mp hyes
  have hbranch : ker.branch = b := of_decide_eq_true hp.1
  obtain ⟨a, ha, hface⟩ := List.any_eq_true.mp hp.2
  exact ⟨ker, hker, hbranch, a, ha, of_decide_eq_true hface⟩

end DiskCovering.N18.Lower.Classification.Census
