module

public import DiskCovering.N18.Lower.Classification.PhysicalCaps
public import DiskCovering.N18.Lower.Classification.CapFanLabeling
public import DiskCovering.N18.Lower.Classification.ActualDiskCarrier

@[expose] public section

/-!
Every short BB bag is genuinely BBB.

The proof does not assume a planar pocket or a bag interior.  Take the
unique actual F₂ filling of its BB boundary chain.  Its coefficient is
constant on the whole star of every inner vertex.  Connectedness of the II
skeleton propagates any nonzero inner coefficient to the actual face
containing zero.  The actual maximum principle puts the whole filling in
the strict half-plane of its short boundary-owner block, a contradiction.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Root (fourRodCap)
open Geometry.Basic (dot sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains

noncomputable section

variable {R : ℝ} (P : StrictInput R)

theorem originFace_hull (D : P.OriginFace) :
    Hull P.diagram.center D.face.val (0,0) := by
  refine ⟨{
    weight := fun i => if i∈D.face.val then D.weight i else 0
    nonneg := ?_
    supported := ?_
    mass := ?_
    first := ?_
    second := ?_ }⟩
  · intro i
    by_cases hi : i∈D.face.val
    · simpa only [ite_eq_left hi] using D.nonnegative i hi
    · simp only [ite_eq_right hi,le_refl]
  · intro i hi
    simp only [ite_eq_right hi]
  · rw [← Finset.sum_filter]
    simpa using D.mass
  · simp only [ite_mul,zero_mul]
    rw [← Finset.sum_filter]
    simpa using D.barycenter_x
  · simp only [ite_mul,zero_mul]
    rw [← Finset.sum_filter]
    simpa using D.barycenter_y

def BBB (f : Face P) : Prop := f.val ⊆ P.diagram.toPreparedCover.boundaryOwners

/-- This is the precise finite/geometric bag theorem.  The inner
connectedness premise is furnished by the already filled complete inner
disk; no cap or annulus decomposition appears among the hypotheses. -/
theorem bb_filling_only_BBB (coeff : Face P → ZMod 2)
    (c : Edge P → ZMod 2) (hfill : (∑ f, coeff f • faceBoundary P f)=c)
    (owners : Finset (Vertex P)) (hs : SupportedOn P c owners)
    (howners : owners ⊆ P.diagram.toPreparedCover.boundaryOwners)
    (hconnected : (innerGraph P).Connected)
    (d : Point) (hd : d≠(0,0))
    (hpos : ∀ v∈owners, 0 < dot d (P.diagram.center v)) :
    ∀ f, coeff f≠0 → BBB P f := by
  have hhalf := filling_in_positive_halfplane P coeff c hfill owners hs d hd hpos
  obtain ⟨D⟩ := originFace_exists P
  have hinner_not_owners (v : Vertex P) (hv : v∈P.innerSites) : v∉owners := by
    intro hvo
    have hvouter : v∉P.diagram.toPreparedCover.boundaryOwners := by
      simpa only [DiskCovering.N18.Lower.Classification.StrictInput.innerSites,Finset.mem_sdiff,Finset.mem_univ,true_and]
        using hv
    exact hvouter (howners hvo)
  have hstar : ∀ v∈P.innerSites, ∀ f g : Face P,
      v∈f.val → v∈g.val → coeff f=coeff g := by
    intro v hv f g hf hg
    exact star_coefficient_away P coeff c hfill owners hs v
      (hinner_not_owners v hv) f g hf hg
  have hedge : ∀ v w : InnerVertex P, (innerGraph P).Adj v w →
      ∃ f : Face P, v.val∈f.val ∧ w.val∈f.val := by
    intro v w hvw
    change (graph P).Adj v.val w.val at hvw
    obtain ⟨f,hv,hw⟩ := edge_faces_nonempty P hvw
    exact ⟨f,by simpa only [vertices_eq] using hv,
      by simpa only [vertices_eq] using hw⟩
  intro f hf v hv
  by_contra hvouter
  have hvinner : v∈P.innerSites := by simp [DiskCovering.N18.Lower.Classification.StrictInput.innerSites,hvouter]
  let z : Vertex P := D.face.labels 0
  have hzf : z∈D.face.val := D.face.labels_mem 0
  have hzinner : z∈P.innerSites := D.inner z hzf
  have heq : coeff f=coeff D.face :=
    coefficients_equal_on_connected_inner_graph (fun f : Face P => f.val) coeff
      P.innerSites (innerGraph P) hconnected hstar hedge
      ⟨v,hvinner⟩ ⟨z,hzinner⟩ f D.face hv hzf
  have hD : coeff D.face≠0 := by rwa [← heq]
  have hpositive : ∀ v∈D.face.val, 0 < dot d (P.diagram.center v) := by
    intro v hv
    exact hhalf v ((mem_fillingVertices _ _ _).2 ⟨D.face,hD,hv⟩)
  exact hull_avoids_zero_of_dot_pos d hpositive (originFace_hull P D)

/-- Boundary anchors supplied by the original owner block discharge the
half-plane premise of the bag theorem.  Intermediate removed owners are
included in `owners`, and each retains its own actual responsibility point.
-/
theorem short_bb_filling_only_BBB (coeff : Face P → ZMod 2)
    (c : Edge P → ZMod 2) (hfill : (∑ f, coeff f • faceBoundary P f)=c)
    (owners : Finset (Vertex P)) (hs : SupportedOn P c owners)
    (howners : owners ⊆ P.diagram.toPreparedCover.boundaryOwners)
    (hconnected : (innerGraph P).Connected) {u v : ℝ}
    (hspan : v-u < (fourRodCap : ℝ))
    (hanchors : ∀ a∈owners, ∃ t, u≤t ∧ t≤v ∧
      VoronoiCell P.diagram.center a (boundaryPoint t)) :
    ∀ f, coeff f≠0 → BBB P f := by
  let d := boundaryPoint ((u+v)/2)
  have hd : d≠(0,0) := by
    intro hz
    have hnorm := boundaryPoint_sqNorm ((u+v)/2)
    change sqNorm d=1 at hnorm
    rw [hz] at hnorm
    norm_num [sqNorm] at hnorm
  apply bb_filling_only_BBB P coeff c hfill owners hs howners hconnected d hd
  intro a ha
  obtain ⟨t,hut,htv,ht⟩ := hanchors a ha
  exact owner_positive_on_short_block hspan hut htv P.rho_nonneg P.below_threshold.le
    (cell_distance_le P.diagram.cover ht)

end
end DiskCovering.N18.Lower.Classification.ActualDisk
