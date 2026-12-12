module

public import DiskCovering.N12.Lower.Classification.LegalComplex
public import DiskCovering.N12.Lower.Classification.ComplexTable
public import DiskCovering.N12.Lower.Classification.PartitionGlueLabels
public import DiskCovering.N12.Lower.Geometry.FiniteComplexRecovery

@[expose] public section

/-! Edge gluing on a specified subset of the actual interior labels.
This is the direct one-enumeration form used by the finite bad-child map. -/

namespace DiskCovering.N12.Lower.Classification.BadPartitionGlue
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N12.Lower.Geometry.FiniteComplexGlue
open scoped Classical

noncomputable section

variable {B K i : ℕ} {fs gs : List DiskCovering.N12.Lower.Energy.Metric.Face}
  (S : Finset (Fin K)) (hS : S.card = i)

def commonLeft (B K : ℕ) : Fin ((B+1)+K) :=
  ⟨0,(Nat.succ_pos B).trans_le (Nat.le_add_right (B+1) K)⟩
def commonRight (B K : ℕ) (_hB : 3 ≤ B) : Fin ((B+1)+K) :=
  ⟨B-1,(Nat.lt_succ_of_le (Nat.sub_le B 1)).trans_le (Nat.le_add_right (B+1) K)⟩
def marker (B K : ℕ) : Fin ((B+1)+K) :=
  ⟨B,(Nat.lt_succ_self B).trans_le (Nat.le_add_right (B+1) K)⟩

def leftSystem (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) :
    Fin fs.length → Finset (Fin ((B+1)+K)) :=
  mappedFaces (DiskCovering.N12.Lower.Classification.PartitionGlueLabels.left S hS hB) hL.faceSystem

def rightSystem (hR : LegalDisk B (K-i) gs) :
    Fin gs.length → Finset (Fin ((B+1)+K)) :=
  mappedFaces (DiskCovering.N12.Lower.Classification.PartitionGlueLabels.right (B:=B) S hS) hR.faceSystem

def gluedSystem (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) (hR : LegalDisk B (K-i) gs) :
    Fin fs.length ⊕ Fin gs.length → Finset (Fin ((B+1)+K)) :=
  unionFaces (leftSystem S hS hB hL) (rightSystem S hS hR)

theorem common_ne (hB : 3 ≤ B) : commonLeft B K ≠ commonRight B K hB := by
  intro heq
  have hv := congrArg Fin.val heq
  change 0 = B-1 at hv
  omega

theorem marker_ne_left (hB : 3 ≤ B) : marker B K ≠ commonLeft B K := by
  intro heq
  have hv := congrArg Fin.val heq
  change B = 0 at hv
  omega

theorem marker_ne_right (hB : 3 ≤ B) : marker B K ≠ commonRight B K hB := by
  intro heq
  have hv := congrArg Fin.val heq
  change B = B-1 at hv
  omega

theorem left_root_images (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) :
    DiskCovering.N12.Lower.Classification.PartitionGlueLabels.left S hS hB hL.rootLeft = commonLeft B K ∧
    DiskCovering.N12.Lower.Classification.PartitionGlueLabels.left S hS hB hL.rootRight = commonRight B K hB := by
  exact ⟨Fin.ext (DiskCovering.N12.Lower.Classification.PartitionGlueLabels.left_zero S hS hB),
    Fin.ext (DiskCovering.N12.Lower.Classification.PartitionGlueLabels.left_two S hS hB)⟩

theorem right_root_images (hB : 3 ≤ B) (hR : LegalDisk B (K-i) gs) :
    DiskCovering.N12.Lower.Classification.PartitionGlueLabels.right (B:=B) S hS hR.rootLeft = commonLeft B K ∧
    DiskCovering.N12.Lower.Classification.PartitionGlueLabels.right (B:=B) S hS hR.rootRight = commonRight B K hB := by
  exact ⟨Fin.ext (DiskCovering.N12.Lower.Classification.PartitionGlueLabels.right_boundary S hS hR.rootLeft (by
      change 0 < B; omega)),
    Fin.ext (DiskCovering.N12.Lower.Classification.PartitionGlueLabels.right_boundary S hS hR.rootRight (by
      change B-1 < B; omega))⟩

theorem only_common_vertices (hB : 3 ≤ B) (hL : LegalDisk 3 i fs)
    (hR : LegalDisk B (K-i) gs) (f : Fin fs.length) (g : Fin gs.length)
    (v : Fin ((B+1)+K))
    (hvL : v ∈ leftSystem S hS hB hL f) (hvR : v ∈ rightSystem S hS hR g) :
    v = commonLeft B K ∨ v = commonRight B K hB := by
  obtain ⟨x,hx,hex⟩ := (mapped_mem _ hL.faceSystem f v).1 hvL
  obtain ⟨y,hy,hey⟩ := (mapped_mem _ hR.faceSystem g v).1 hvR
  have he := (DiskCovering.N12.Lower.Classification.PartitionGlueLabels.common_image S hS hB x y).1 (hex.trans hey.symm)
  rcases he with ⟨hx0,_⟩ | ⟨hx2,_⟩
  · left
    have hx' : x = hL.rootLeft := Fin.ext hx0
    rw [← hex,hx',(left_root_images S hS hB hL).1]
  · right
    have hx' : x = hL.rootRight := Fin.ext hx2
    rw [← hex,hx',(left_root_images S hS hB hL).2]

theorem left_occurs_range (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) (v : Fin ((B+1)+K)) :
    Occurs (leftSystem S hS hB hL) v ↔ ∃ x, DiskCovering.N12.Lower.Classification.PartitionGlueLabels.left S hS hB x = v := by
  rw [leftSystem,mapped_occurs]
  constructor
  · rintro ⟨x,hx,_⟩
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,hx,hL.faceSystem_all x⟩

theorem right_occurs_range (hR : LegalDisk B (K-i) gs) (v : Fin ((B+1)+K)) :
    Occurs (rightSystem S hS hR) v ↔ ∃ x, DiskCovering.N12.Lower.Classification.PartitionGlueLabels.right S hS x = v := by
  rw [rightSystem,mapped_occurs]
  constructor
  · rintro ⟨x,hx,_⟩
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,hx,hR.faceSystem_all x⟩

theorem left_occurs_interior (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) (v : Fin K) :
    Occurs (leftSystem S hS hB hL) ⟨B+1+v.val,by have hv := v.is_lt; omega⟩ ↔ v ∈ S := by
  rw [left_occurs_range]
  exact DiskCovering.N12.Lower.Classification.PartitionGlueLabels.left_range_interior S hS hB v

theorem covers_sites (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) (hR : LegalDisk B (K-i) gs)
    (v : Fin ((B+1)+K)) :
    Occurs (leftSystem S hS hB hL) v ∨ Occurs (rightSystem S hS hR) v := by
  rw [left_occurs_range,right_occurs_range]
  exact DiskCovering.N12.Lower.Classification.PartitionGlueLabels.labels_cover S hS hB v

theorem marker_occurs (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) :
    Occurs (leftSystem S hS hB hL) (marker B K) := by
  apply (left_occurs_range S hS hB hL _).2
  exact ⟨⟨1,by omega⟩,Fin.ext (DiskCovering.N12.Lower.Classification.PartitionGlueLabels.left_one S hS hB)⟩

theorem left_common_edge (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) :
    ∃ f, commonLeft B K ∈ leftSystem S hS hB hL f ∧
      commonRight B K hB ∈ leftSystem S hS hB hL f := by
  obtain ⟨f,ha,hb⟩ := hL.boundary_edge_face hL.rootLeft hL.rootRight
    hL.root_endpoints_ne hL.root_boundary_pair
  refine ⟨f,?_,?_⟩
  · rw [← (left_root_images S hS hB hL).1]
    exact (mapped_mem_apply _ _ _ _).2 ha
  · rw [← (left_root_images S hS hB hL).2]
    exact (mapped_mem_apply _ _ _ _).2 hb

theorem right_common_edge (hB : 3 ≤ B) (hR : LegalDisk B (K-i) gs) :
    ∃ g, commonLeft B K ∈ rightSystem S hS hR g ∧
      commonRight B K hB ∈ rightSystem S hS hR g := by
  obtain ⟨g,ha,hb⟩ := hR.boundary_edge_face hR.rootLeft hR.rootRight
    hR.root_endpoints_ne hR.root_boundary_pair
  refine ⟨g,?_,?_⟩
  · rw [← (right_root_images S hS hB hR).1]
    exact (mapped_mem_apply _ _ _ _).2 ha
  · rw [← (right_root_images S hS hB hR).2]
    exact (mapped_mem_apply _ _ _ _).2 hb

theorem left_card (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) (f : Fin fs.length) :
    (leftSystem S hS hB hL f).card = 3 := by
  rw [leftSystem,mapped_card]
  exact hL.faceSystem_card f

theorem right_card (hR : LegalDisk B (K-i) gs) (g : Fin gs.length) :
    (rightSystem S hS hR g).card = 3 := by
  rw [rightSystem,mapped_card]
  exact hR.faceSystem_card g

theorem glued_card (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) (hR : LegalDisk B (K-i) gs)
    (f : Fin fs.length ⊕ Fin gs.length) : (gluedSystem S hS hB hL hR f).card = 3 :=
  union_card_three _ _ (left_card S hS hB hL) (right_card S hS hR) f

theorem glued_injective (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) (hR : LegalDisk B (K-i) gs) :
    Function.Injective (gluedSystem S hS hB hL hR) :=
  union_injective _ _ (left_card S hS hB hL) (right_card S hS hR)
    (mapped_injective _ _ hL.faceSystem_injective) (mapped_injective _ _ hR.faceSystem_injective)
    _ _ (common_ne hB) (only_common_vertices S hS hB hL hR)

theorem commonPair_iff (hB : 3 ≤ B) (u v : Fin ((B+1)+K)) :
    commonPair (commonLeft B K) (commonRight B K hB) u v ↔
      DiskCovering.N12.Lower.Classification.BadGlueLabels.oldRootEdge B u.val v.val := by
  simp only [commonPair,commonLeft,commonRight,Fin.ext_iff,DiskCovering.N12.Lower.Classification.BadGlueLabels.oldRootEdge,and_comm]

theorem glued_pair_incidence (hB : 3 ≤ B) (hL : LegalDisk 3 i fs)
    (hR : LegalDisk B (K-i) gs) (u v : Fin ((B+1)+K)) (hne : u ≠ v) :
    pairCount (gluedSystem S hS hB hL hR) u v =
      if boundaryPair (B+1) u.val v.val then 1
      else if SiteAdj (gluedSystem S hS hB hL hR) u v then 2 else 0 := by
  have heL := left_root_images S hS hB hL
  have heR := right_root_images S hS hB hR
  have hedge (u v : Fin ((B+1)+K))
      (he : commonPair (commonLeft B K) (commonRight B K hB) u v) :
      mappedBoundary (DiskCovering.N12.Lower.Classification.PartitionGlueLabels.left S hS hB) (fun x y => boundaryPair 3 x.val y.val) u v ∧
      mappedBoundary (DiskCovering.N12.Lower.Classification.PartitionGlueLabels.right S hS) (fun x y => boundaryPair B x.val y.val) u v := by
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨⟨hL.rootLeft,hL.rootRight,heL.1,heL.2,hL.root_boundary_pair⟩,
        ⟨hR.rootLeft,hR.rootRight,heR.1,heR.2,hR.root_boundary_pair⟩⟩
    · exact ⟨⟨hL.rootRight,hL.rootLeft,heL.2,heL.1,hL.root_boundary_pair_rev⟩,
        ⟨hR.rootRight,hR.rootLeft,heR.2,heR.1,hR.root_boundary_pair_rev⟩⟩
  have hp := union_pair_incidence (leftSystem S hS hB hL) (rightSystem S hS hR)
    (mappedBoundary (DiskCovering.N12.Lower.Classification.PartitionGlueLabels.left S hS hB) (fun x y => boundaryPair 3 x.val y.val))
    (mappedBoundary (DiskCovering.N12.Lower.Classification.PartitionGlueLabels.right S hS) (fun x y => boundaryPair B x.val y.val))
    (commonLeft B K) (commonRight B K hB)
    (mapped_pair_incidence _ _ _ (by
      intro x y hxy
      have hh := hL.faceSystem_pair_incidence x y hxy
      split_ifs at hh ⊢ <;> exact hh))
    (mapped_pair_incidence _ _ _ (by
      intro x y hxy
      have hh := hR.faceSystem_pair_incidence x y hxy
      split_ifs at hh ⊢ <;> exact hh))
    (only_common_vertices S hS hB hL hR) hedge u v hne
  simp only [commonPair_iff,DiskCovering.N12.Lower.Classification.PartitionGlueLabels.boundary_union] at hp
  unfold gluedSystem
  split_ifs at hp ⊢ <;> exact hp

theorem glued_faces_connected (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) (hR : LegalDisk B (K-i) gs) :
    (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.faceGraph (gluedSystem S hS hB hL hR)).Connected :=
  union_faces_connected _ _ (mapped_faces_connected _ _ hL.faceSystem_faces_connected)
    (mapped_faces_connected _ _ hR.faceSystem_faces_connected) _ _ (common_ne hB)
    (left_common_edge S hS hB hL) (right_common_edge S hS hB hR)

theorem glued_links_connected (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) (hR : LegalDisk B (K-i) gs)
    (v : Fin ((B+1)+K)) : (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.linkGraph (gluedSystem S hS hB hL hR) v).Connected := by
  apply union_links_connected _ _
    (mapped_links_at_occurring _ _ (fun v _ => hL.faceSystem_links_connected v))
    (mapped_links_at_occurring _ _ (fun v _ => hR.faceSystem_links_connected v))
    (covers_sites S hS hB hL hR) _ _ (common_ne hB) ?_
    (left_common_edge S hS hB hL) (right_common_edge S hS hB hR) v
  rintro x ⟨f,hf⟩ ⟨g,hg⟩
  exact only_common_vertices S hS hB hL hR f g x hf hg

def faces (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) (hR : LegalDisk B (K-i) gs) : List DiskCovering.N12.Lower.Energy.Metric.Face :=
  DiskCovering.N12.Lower.Classification.ComplexTable.rows (gluedSystem S hS hB hL hR) (glued_card S hS hB hL hR)

theorem legal (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) (hR : LegalDisk B (K-i) gs) :
    LegalDisk (B+1) K (faces S hS hB hL hR) := by
  apply DiskCovering.N12.Lower.Classification.ComplexTable.legal (gluedSystem S hS hB hL hR) (glued_card S hS hB hL hR)
    (by omega) (glued_injective S hS hB hL hR)
    (union_all_vertices _ _ (covers_sites S hS hB hL hR))
    (glued_pair_incidence S hS hB hL hR) (glued_faces_connected S hS hB hL hR)
    (glued_links_connected S hS hB hL hR)
  simp only [Fintype.card_sum,Fintype.card_fin]
  have hi : i ≤ K := by rw [← hS]; exact DiskCovering.N12.Lower.Classification.PartitionLabels.card_le S
  have h1 := hL.euler_faces
  have h2 := hR.euler_faces
  omega

theorem old_root_edge_exists (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) (hR : LegalDisk B (K-i) gs) :
    ∃ f ∈ faces S hS hB hL hR, 0 ∈ faceVertices f ∧ B-1 ∈ faceVertices f := by
  obtain ⟨k,ha,hb⟩ := left_common_edge S hS hB hL
  let q := (DiskCovering.N12.Lower.Classification.ComplexTable.slot (gluedSystem S hS hB hL hR) (glued_card S hS hB hL hR)).symm (Sum.inl k)
  have hq : DiskCovering.N12.Lower.Classification.ComplexTable.slot (gluedSystem S hS hB hL hR)
      (glued_card S hS hB hL hR) q = Sum.inl k := Equiv.apply_symm_apply _ _
  refine ⟨(faces S hS hB hL hR).get q,List.get_mem _ q,?_,?_⟩
  · apply (DiskCovering.N12.Lower.Classification.ComplexTable.contains_iff _ _ q (commonLeft B K)).2
    rw [hq]
    exact ha
  · apply (DiskCovering.N12.Lower.Classification.ComplexTable.contains_iff _ _ q (commonRight B K hB)).2
    rw [hq]
    exact hb

theorem left_boundary_pair_count (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) :
    pairCount (leftSystem S hS hB hL) (commonLeft B K) (commonRight B K hB) = 1 := by
  rw [← (left_root_images S hS hB hL).1,← (left_root_images S hS hB hL).2,
    leftSystem,mapped_pairCount,hL.faceSystem_pair_incidence _ _ hL.root_endpoints_ne]
  simp only [hL.root_boundary_pair,ite_true]

theorem left_away_connected (hB : 3 ≤ B) (hL : LegalDisk 3 i fs) :
    (awaySiteGraph (leftSystem S hS hB hL) (commonLeft B K) (commonRight B K hB)).Connected :=
  away_sites_connected _ (left_card S hS hB hL)
    (mapped_faces_connected _ _ hL.faceSystem_faces_connected) _ _ (common_ne hB)
    (pairCount_one_unique _ _ _ (left_boundary_pair_count S hS hB hL))


end
end DiskCovering.N12.Lower.Classification.BadPartitionGlue
