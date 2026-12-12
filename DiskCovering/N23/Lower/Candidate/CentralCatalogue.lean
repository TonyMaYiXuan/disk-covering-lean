module

public import DiskCovering.N23.Lower.Combinatorics.PolygonTriangulation
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.N23.Lower.Combinatorics.PolygonTriangulation
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! The complete labelled seven-rim, one-interior-site catalogue.

The construction is a root-face decomposition, not a graph search. Four
root neighbours on a seven-cycle contain a consecutive pair. Removing
that genuine root face exposes an eight-gon; its six remaining faces
belong to the shared Catalan enumeration of that polygon. There are only
132 polygon completions for each of the seven possible removed faces.
The original central labels are restored before duplicate disks and
root degree below four are removed.

`CentralCut.lean` proves that the actual original diagram supplies this
decomposition. In particular a literal full-graph certificate row is
never used as a purported complete catalogue.
-/
namespace DiskCovering.N23.Lower.Candidate.CentralCatalogue

open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

abbrev Vertex := Fin 8
abbrev Face := Finset Vertex
abbrev Disk := Finset Face

def rim (i : Fin 7) : Vertex := i.castSucc
def root : Vertex := 7

def cutLabel (i : Fin 7) (j : Fin 8) : Fin 8 :=
  if j = 1 then 7 else
    ⟨(i.val + if j = 0 then 0 else j.val-1)%7,by
      have h := Nat.mod_lt (i.val + if j = 0 then 0 else j.val-1) (by decide : 0<7)
      omega⟩

def cutIndex (i : Fin 7) (j : Fin 8) : Fin 8 :=
  if j = 7 then 1 else
    let d := (j.val+7-i.val)%7
    if d = 0 then 0 else ⟨d+1,by
      have h := Nat.mod_lt (j.val+7-i.val) (by decide : 0<7)
      omega⟩

theorem cut_inverse_check :
    (∀ i : Fin 7, ∀ j : Fin 8, cutIndex i (cutLabel i j)=j) ∧
    (∀ i : Fin 7, ∀ j : Fin 8, cutLabel i (cutIndex i j)=j) := by native_decide

def cutEquiv (i : Fin 7) : Fin 8 ≃ Fin 8 where
  toFun := cutLabel i
  invFun := cutIndex i
  left_inv := cut_inverse_check.1 i
  right_inv := cut_inverse_check.2 i

theorem cut_label_zero (i : Fin 7) : cutLabel i 0 = rim i := by
  apply Fin.ext
  simp only [cutLabel,show (0 : Fin 8)≠1 by decide,ite_false,ite_true,
    Nat.add_zero,Nat.mod_eq_of_lt i.isLt,rim,Fin.val_castSucc]

theorem cut_label_root (i : Fin 7) : cutLabel i 1 = root := by
  simp only [cutLabel,ite_true,root]

theorem cut_label_two (i : Fin 7) : cutLabel i 2 = rim (finRotate 7 i) := by
  apply Fin.ext
  simp only [cutLabel,show (2 : Fin 8)≠1 by decide,show (2 : Fin 8)≠0 by decide,
    ite_false,rim,Fin.val_castSucc,finRotate_val]
  rfl

def rootFace (i : Fin 7) : Face := {root,rim i,rim (finRotate 7 i)}

def polygonFace (i : Fin 7) (t : Combinatorics.PolygonTriangulation.Triangle) : Face :=
  {cutLabel i ⟨t.first%8,Nat.mod_lt _ (by decide)⟩,
   cutLabel i ⟨t.middle%8,Nat.mod_lt _ (by decide)⟩,
   cutLabel i ⟨t.last%8,Nat.mod_lt _ (by decide)⟩}

def close (i : Fin 7) (F : Finset Combinatorics.PolygonTriangulation.Triangle) : Disk :=
  insert (rootFace i) (F.image (polygonFace i))

def adjacent (q : Disk) (a b : Vertex) : Prop :=
  a≠b ∧ ∃ t∈q, a∈t ∧ b∈t

instance (q : Disk) (a b : Vertex) : Decidable (adjacent q a b) := by
  unfold adjacent
  infer_instance

def neighbors (q : Disk) (a : Vertex) : Finset Vertex :=
  Finset.univ.filter (adjacent q a)

def degree (q : Disk) (a : Vertex) : ℕ := (neighbors q a).card

def catalogueOf (polygons : Finset (Finset Combinatorics.PolygonTriangulation.Triangle)) : Finset Disk :=
  (Finset.univ.biUnion (fun i : Fin 7 => polygons.image (close i))).filter
    (fun q => 4 ≤ degree q root)

def catalogue : Finset Disk := catalogueOf (Combinatorics.PolygonTriangulation.enumerate 8 0 7)

attribute [irreducible] catalogue
attribute [local irreducible] Combinatorics.PolygonTriangulation.enumerate

private theorem mem_of_cut {polygons : Finset (Finset Combinatorics.PolygonTriangulation.Triangle)}
    {q : Disk} {i : Fin 7} {F : Finset Combinatorics.PolygonTriangulation.Triangle}
    (hF : F ∈ polygons) (he : close i F = q) (hd : 4 ≤ degree q root) :
    q ∈ catalogueOf polygons := by
  unfold catalogueOf
  refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ?_, hd⟩
  exact ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨F, hF, he⟩⟩

theorem mem_of_root_cut (q : Disk) (i : Fin 7)
    (F : Finset Combinatorics.PolygonTriangulation.Triangle)
    (hF : Combinatorics.PolygonTriangulation.Triangulates 0 7 F)
    (he : close i F = q) (hd : 4 ≤ degree q root) : q ∈ catalogue := by
  rw [catalogue]
  exact mem_of_cut (polygons := Combinatorics.PolygonTriangulation.enumerate 8 0 7)
    (q := q) (i := i) (F := F)
    (Combinatorics.PolygonTriangulation.enumerate_complete 8 0 7 hF (by decide)) he hd

theorem polygon_completion_count : (Combinatorics.PolygonTriangulation.enumerate 8 0 7).card=132 := by
  native_decide

theorem catalogue_count : catalogue.card=120 := by native_decide

theorem catalogue_degrees :
    (catalogue.filter (fun q => degree q root=4)).card=84 ∧
    (catalogue.filter (fun q => degree q root=5)).card=28 ∧
    (catalogue.filter (fun q => degree q root=6)).card=7 ∧
    (catalogue.filter (fun q => degree q root=7)).card=1 := by native_decide

def dihedralLabel (shift : Fin 7) (rev : Bool) (v : Vertex) : Vertex :=
  if h : v.val<7 then
    ⟨(if rev then shift.val+7-v.val else shift.val+v.val)%7,by
      have h := Nat.mod_lt (if rev then shift.val+7-v.val else shift.val+v.val)
        (by decide : 0<7)
      omega⟩
  else root

def dihedral (shift : Fin 7) (rev : Bool) (q : Disk) : Disk :=
  q.image (fun t => t.image (dihedralLabel shift rev))

private def checkDihedral (disks : Finset Disk) : Bool :=
  disks.checkAll fun q =>
    (Finset.univ : Finset (Fin 7 × Bool)).checkAll fun action =>
      decide (dihedral action.1 action.2 q ∈ disks)

/-- Fold over the actual catalogue and its fourteen symmetries per disk. -/
@[no_expose] def dihedralClosureCheck : Bool := checkDihedral catalogue

theorem dihedral_closure_checked : dihedralClosureCheck = true := by native_decide

private theorem checkDihedral_sound {disks : Finset Disk}
    (checked : checkDihedral disks = true) (q : Disk) (hq : q ∈ disks) (i : Fin 7) (rev : Bool) :
    dihedral i rev q ∈ disks := by
  unfold checkDihedral at checked
  have hq' := (Finset.checkAll_eq_true _ _).mp checked q hq
  have hAction := (Finset.checkAll_eq_true _ _).mp hq' (i, rev) (Finset.mem_univ _)
  exact of_decide_eq_true hAction

theorem dihedral_closed (q : Disk) (hq : q ∈ catalogue) (i : Fin 7) (rev : Bool) :
    dihedral i rev q ∈ catalogue := by
  have checked := dihedral_closure_checked
  unfold dihedralClosureCheck at checked
  exact checkDihedral_sound checked q hq i rev

theorem four_neighbors_have_consecutive :
    ∀ S : Finset (Fin 7), 4≤S.card → ∃ i∈S, finRotate 7 i∈S := by native_decide

end DiskCovering.N23.Lower.Candidate.CentralCatalogue
