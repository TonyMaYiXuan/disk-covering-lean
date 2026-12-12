module

public import DiskCovering.N29.Lower.Classification.AnnularClusterGeometry
public import DiskCovering.N29.Lower.B15.ClusterCharges
meta import DiskCovering.N29.Lower.Classification.AnnularClusterGeometry
meta import DiskCovering.N29.Lower.B15.ClusterCharges

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster (actual_edge g halfChord)
open DiskCovering.N29.Lower.Classification.AnnularPrice (clusterRate)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges ownerShell positiveOwners tripleArea)
open Geometry.Basic (sqDist_pos vsmul vsub)
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def ends {b : ℕ} (i : Fin b) : Finset (Fin b) := {i,finRotate b i}

def Frame (b : ℕ) : Prop :=
  (∀ i : Fin b, i≠finRotate b i ∧ i≠finRotate b (finRotate b i)) ∧
  Function.Injective (@ends b) ∧
  (∀ i j : Fin b, i≠j → (ends i∪ends j).card≤3 → i=finRotate b j ∨ j=finRotate b i) ∧
  (∀ i j k : Fin b,i≠j → i≠k → j≠k → 4≤(ends i∪ends j∪ends k).card)

theorem frame {b : ℕ} (h : b=11 ∨ b=13) : Frame b := by
  rcases h with rfl|rfl <;> unfold Frame Function.Injective <;> native_decide

variable (P : ShellPatch (positiveOwners d) Q D.labels.1)

def phi (i : Fin P.size) := halfChord (p d (P.vertices i)) (p d (P.vertices (finRotate P.size i)))

theorem edge_sub (i : Fin P.size) : (ends i).image P.vertices⊆P.inside i := by
  simp only [ends,Finset.image_insert,Finset.image_singleton,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact P.inside_edge i

theorem vertex_not_owner (A : Autonomous d mark r D.labels Q) (i : Fin P.size) :
    P.vertices i∉positiveOwners d := by
  have h : P.vertices i∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) :=
    P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ i)
  exact Finset.disjoint_left.mp A.nonowners (Finset.mem_filter.mp h).1

theorem outer_clip (A : Autonomous d mark r D.labels Q) (i : Fin P.size) :
    outerFace P i\positiveOwners d=(ends i).image P.vertices ∧
    outerFace P i∩positiveOwners d={P.supporter i} := by
  have x := vertex_not_owner P A i
  have y := vertex_not_owner P A (finRotate P.size i)
  have z := P.genuine_owner i
  constructor <;> ext t <;>
    simp only [outerFace,ends,Finset.image_insert,Finset.image_singleton,Finset.mem_sdiff,Finset.mem_inter,
      Finset.mem_insert,Finset.mem_singleton] <;> grind

theorem outer_injective (A : Autonomous d mark r D.labels Q) (cycle : Frame P.size) :
    Function.Injective (outerFace P) := by
  intro i j eq
  apply cycle.2.1
  apply Finset.image_injective P.vertices.injective
  rw [←(outer_clip P A i).1,←(outer_clip P A j).1,eq]

theorem pos_three {f : Finset (Fin n)} (H : f∈D.labels.1) {i j k : Fin n}
    (im : i∈f) (jm : j∈f) (km : k∈f) (ij : i≠j) (ik : i≠k) (jk : j≠k) : {i,j,k}=f := by
  apply Finset.eq_of_subset_of_card_le
  · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro im (And.intro jm km)
  · rw [(D.incidences.faces _ H).1]
    simp [ij,ik,jk]

theorem angle_original (M : CappedMinimum 29 n r d) {f : Finset (Fin n)} (H : f∈D.labels.1)
    {i j k : Fin n} (im : i∈f) (jm : j∈f) (km : k∈f) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (p d i) (p d j) (p d k)=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f i := by
  rw [←pos_three H im jm km ij ik jk,DiskCovering.N29.Lower.Classification.OriginalAngles.corner_three d ij ik jk]
  have move (x y : Point) : vsub (vsmul (q:ℝ) x) (vsmul (q:ℝ) y)=vsmul (q:ℝ) (vsub x y) := by
    apply Prod.ext <;> dsimp [vsub,vsmul] <;> ring
  unfold DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner;simp only [p,move]
  exact Geometry.Wheel.RelativeLiftAngle.angle_smul (by norm_num [q]) (by norm_num [q])
    (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne ij.symm))) (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne ik.symm)))

theorem outer_paid_at (rate : ℚ) (nonnegative : 0≤rate) (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (a : Orientation D.labels) (pa : ∀ f,0<tripleArea d (a.val f)) (cycle : Frame P.size) (i : Fin P.size) :
    0≤phi P i ∧ phi P i≤Real.pi/2 ∧
    area a d (outerFace P i)-(rate:ℝ)*ownerAngle d (outerFace P i)≤g (phi P i)-(rate:ℝ)*phi P i := by
  let u := P.supporter i
  let v := P.vertices i
  let w := P.vertices (finRotate P.size i)
  let f := outerFace P i
  have h : f∈D.labels.1 := P.outside i
  have mem : u∈f ∧ v∈f ∧ w∈f := by simp [u,v,w,f,outerFace]
  have owner : u∈positiveOwners d := P.genuine_owner i
  have uv : u≠v := fun eq => vertex_not_owner P A i (show v∈positiveOwners d from eq ▸ owner)
  have uw : u≠w := fun eq =>
    vertex_not_owner P A (finRotate P.size i) (show w∈positiveOwners d from eq ▸ owner)
  have vw : v≠w := P.vertices.injective.ne (cycle.1 i).1
  have e := actual_edge M hu h mem.1 mem.2.1 mem.2.2 uv uw vw
  have same := pos_three h mem.1 mem.2.1 mem.2.2 uv uw vw
  have body : area a d f=Geometry.Wheel.WheelTriangleGeometry.triangleArea (p d u) (p d v) (p d w) := by
    rw [←same];exact area_three a pa (same.symm ▸ h)
  have ang := angle_original M h mem.1 mem.2.1 mem.2.2 uv uw vw
  refine ⟨e.lo,e.hi,?_⟩
  change area a d f-(rate:ℝ)*ownerAngle d f≤g (phi P i)-(rate:ℝ)*phi P i
  rw [body,ownerAngle,(outer_clip P A i).2,Finset.sum_singleton,←ang]
  exact sub_le_sub e.cost (mul_le_mul_of_nonneg_left e.corner (by exact_mod_cast nonnegative))

theorem outer_paid (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (a : Orientation D.labels) (pa : ∀ f,0<tripleArea d (a.val f)) (cycle : Frame P.size) (i : Fin P.size) :
    0≤phi P i ∧ phi P i≤Real.pi/2 ∧
    area a d (outerFace P i)-(clusterRate:ℝ)*ownerAngle d (outerFace P i)≤g (phi P i)-(clusterRate:ℝ)*phi P i :=
  outer_paid_at P clusterRate (by norm_num [clusterRate]) A M hu a pa cycle i

theorem adjacent {f : Finset (Fin n)} (hf : f∈D.labels.1) (cycle : Frame P.size)
    {i j : Fin P.size} (ij : i≠j) (hi : P.inside i=f) (hj : P.inside j=f) :
    i=finRotate P.size j ∨ j=finRotate P.size i := by
  apply cycle.2.2.1 i j ij
  have sub : (ends i∪ends j).image P.vertices⊆f := by
    rw [Finset.image_union];exact Finset.union_subset (hi ▸ edge_sub P i) (hj ▸ edge_sub P j)
  simpa only [Finset.card_image_of_injective _ P.vertices.injective,(D.incidences.faces _ hf).1] using Finset.card_le_card sub

theorem slots_le_two {f : Finset (Fin n)} (hf : f∈D.labels.1) (cycle : Frame P.size) :
    (slots P f).card≤2 := by
  by_contra! fail
  obtain ⟨i,j,k,im,jm,km,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp fail
  have inside (a) (ha : a∈slots P f) : (ends a).image P.vertices⊆f :=
    (Finset.mem_filter.mp ha).2 ▸ edge_sub P a
  have sub : ((ends i∪ends j)∪ends k).image P.vertices⊆f := by
    simp only [Finset.image_union]
    exact Finset.union_subset (Finset.union_subset (inside i im) (inside j jm)) (inside k km)
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ P.vertices.injective,(D.incidences.faces _ hf).1] at bound
  have low := cycle.2.2.2 i j k ij ik jk
  omega

end
end DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster
