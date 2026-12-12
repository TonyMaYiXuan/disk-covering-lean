module

public import DiskCovering.N15.Lower.Classification.ActualLinks
public import DiskCovering.N15.Lower.Classification.ActualRingEdges

@[expose] public section

/-!
Exact counting of the actual III, BII, BBI, and BBB faces.  Both sides of
the BB incidence identity use the complete actual skeleton and all actual
faces.  In particular, an unlisted outer chord cannot escape the count.
-/

namespace DiskCovering.N15.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi

noncomputable section

namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

/-- Number of original boundary owners in an actual three-owner face. -/
def faceOuterCount (f : D.ActualFace) : ℕ :=
  (f.val ∩ D.prepared.toPreparedCover.boundaryOwners).card

def faceTypes (t : ℕ) : Finset D.ActualFace := by
  classical
  exact Finset.univ.filter (fun f => D.faceOuterCount f = t)

@[simp] theorem mem_faceTypes (t : ℕ) (f : D.ActualFace) :
    f ∈ D.faceTypes t ↔ D.faceOuterCount f = t := by
  classical
  simp only [faceTypes,Finset.mem_filter,Finset.mem_univ,true_and]

theorem faceOuterCount_le_three (f : D.ActualFace) : D.faceOuterCount f ≤ 3 := by
  have hc : (f.val ∩ D.prepared.toPreparedCover.boundaryOwners).card ≤ f.val.card :=
    Finset.card_le_card Finset.inter_subset_left
  simpa only [faceOuterCount,f.card] using hc

theorem faceOuterCount_zero_iff (f : D.ActualFace) :
    D.faceOuterCount f = 0 ↔ D.IsInnerFace f := by
  classical
  rw [faceOuterCount,Finset.card_eq_zero]
  constructor
  · intro he v hv hb
    have hm : v ∈ f.val ∩ D.prepared.toPreparedCover.boundaryOwners :=
      Finset.mem_inter.mpr ⟨hv,hb⟩
    rw [he] at hm
    exact Finset.notMem_empty _ hm
  · intro hf
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hf v (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2

theorem faceTypes_zero : D.faceTypes 0 = D.innerFaces := by
  ext f
  rw [D.mem_faceTypes,D.mem_innerFaces,D.faceOuterCount_zero_iff]

theorem faceOuterCount_three_iff (f : D.ActualFace) :
    D.faceOuterCount f = 3 ↔ f.val ⊆ D.prepared.toPreparedCover.boundaryOwners := by
  constructor
  · intro h
    have he : f.val ∩ D.prepared.toPreparedCover.boundaryOwners = f.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by
        change f.val.card ≤ D.faceOuterCount f
        rw [f.card,h])
    exact Finset.inter_eq_left.mp he
  · intro h
    simp only [faceOuterCount,Finset.inter_eq_left.mpr h,f.card]

theorem faceOuterCount_one_iff (f : D.ActualFace) :
    D.faceOuterCount f = 1 ↔ D.IsBIIFace f := by
  classical
  constructor
  · intro h
    have hdiff : (f.val \ D.prepared.toPreparedCover.boundaryOwners).card = 2 := by
      have hc := Finset.card_sdiff_add_card_inter f.val
        D.prepared.toPreparedCover.boundaryOwners
      change (f.val \ D.prepared.toPreparedCover.boundaryOwners).card +
        D.faceOuterCount f = f.val.card at hc
      rw [h,f.card] at hc
      omega
    obtain ⟨u,v,huv,huvset⟩ := Finset.card_eq_two.mp hdiff
    have hu : u ∈ f.val \ D.prepared.toPreparedCover.boundaryOwners := by rw [huvset]; simp
    have hv : v ∈ f.val \ D.prepared.toPreparedCover.boundaryOwners := by rw [huvset]; simp
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show
      0 < (f.val ∩ D.prepared.toPreparedCover.boundaryOwners).card from by
        change 0 < D.faceOuterCount f; omega)
    obtain ⟨a,ha⟩ := (D.cycle.owner_range b).mp (Finset.mem_inter.mp hb).2
    exact ⟨u,v,huv,(Finset.mem_sdiff.mp hu).2,(Finset.mem_sdiff.mp hv).2,
      (Finset.mem_sdiff.mp hu).1,(Finset.mem_sdiff.mp hv).1,a,by
        rw [ha]; exact (Finset.mem_inter.mp hb).1⟩
  · rintro ⟨u,v,huv,hu,hv,huf,hvf,b,hbf⟩
    have hf := D.supported_face_eq_three f huv hu hv huf hvf b hbf
    have hb : D.cycle.owner b ∈ D.prepared.toPreparedCover.boundaryOwners :=
      (D.cycle.owner_range _).mpr ⟨b,rfl⟩
    have hinter : f.val ∩ D.prepared.toPreparedCover.boundaryOwners = {D.cycle.owner b} := by
      rw [hf]
      ext x
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hx,hxb⟩
        rcases hx with rfl | rfl | hx
        · exact False.elim (hu hxb)
        · exact False.elim (hv hxb)
        · exact hx
      · intro hx
        subst x
        exact ⟨Or.inr (Or.inr rfl),hb⟩
    simp only [faceOuterCount,hinter,Finset.card_singleton]

theorem faceTypes_one : D.faceTypes 1 = D.biiFaces := by
  ext f
  rw [D.mem_faceTypes,D.mem_biiFaces,D.faceOuterCount_one_iff]

/-- The four real face types exhaust the same actual face set. -/
theorem faceTypes_partition :
    (D.faceTypes 0).card + (D.faceTypes 1).card +
      (D.faceTypes 2).card + (D.faceTypes 3).card = Fintype.card D.ActualFace := by
  classical
  have hone (f : D.ActualFace) :
      (if D.faceOuterCount f = 0 then (1 : ℕ) else 0) +
      (if D.faceOuterCount f = 1 then 1 else 0) +
      (if D.faceOuterCount f = 2 then 1 else 0) +
      (if D.faceOuterCount f = 3 then 1 else 0) = 1 := by
    have h := D.faceOuterCount_le_three f
    have hh : D.faceOuterCount f = 0 ∨ D.faceOuterCount f = 1 ∨
        D.faceOuterCount f = 2 ∨ D.faceOuterCount f = 3 := by omega
    rcases hh with hh | hh | hh | hh <;> simp only [hh] <;> norm_num
  have hs :
      (∑ f : D.ActualFace,
        ((if D.faceOuterCount f = 0 then (1 : ℕ) else 0) +
        (if D.faceOuterCount f = 1 then 1 else 0) +
        (if D.faceOuterCount f = 2 then 1 else 0) +
        (if D.faceOuterCount f = 3 then 1 else 0))) =
      ∑ _f : D.ActualFace, (1 : ℕ) :=
    Finset.sum_congr rfl (fun f _ => hone f)
  simpa [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,faceTypes] using hs

/-- All actual outer-outer edges, including every chord. -/
def BBEdges : Finset (Finset (Fin D.prepared.m)) := by
  classical
  exact (voronoiEdges D.prepared.center).filter
    (fun e => e ⊆ D.prepared.toPreparedCover.boundaryOwners)

def outerChords : Finset (Finset (Fin D.prepared.m)) :=
  D.BBEdges \ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle)

theorem boundaryEdges_subset_BBEdges (hρ : ρ < radiusMajorant) :
    (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) ⊆ D.BBEdges := by
  intro e he
  apply Finset.mem_filter.mpr
  refine ⟨(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_subset_voronoiEdges D.cycle) D.prepared.normalizedCover
    (hρ.trans (radiusMajorant_lt_one_third.trans (by norm_num))) he,?_⟩
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp he
  intro v hv
  simp only [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact (D.cycle.owner_range _).mpr ⟨b,rfl⟩
  · exact (D.cycle.owner_range _).mpr ⟨D.cycle.next b,rfl⟩

theorem BBEdges_card (hρ : ρ < radiusMajorant) :
    D.BBEdges.card = D.boundaryCount + D.outerChords.card := by
  have hc := Finset.card_sdiff_add_card_inter D.BBEdges (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle)
  rw [Finset.inter_eq_right.mpr (D.boundaryEdges_subset_BBEdges hρ)] at hc
  have hcount : 10 ≤ D.cycle.count := D.ten_le_boundaryCount hρ
  have hB := (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_card D.cycle) (by omega)
  change (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle).card = D.boundaryCount at hB
  rw [hB] at hc
  change D.outerChords.card + D.boundaryCount = D.BBEdges.card at hc
  omega

theorem face_pair_is_actual_edge (f : D.ActualFace)
    (e : Finset (Fin D.prepared.m)) (he : e ⊆ f.val) (hc : e.card = 2) :
    e ∈ voronoiEdges D.prepared.center := by
  apply (mem_voronoiEdges_iff D.prepared.center e).mpr
  exact ⟨hc,f.witness,fun i hi =>
    f.witness_mem D.prepared.general_position.no_three i (he hi)⟩

/-- The BB edges of one real triangle are precisely the two-element
subsets of its original outer labels. -/
theorem face_BBEdges (f : D.ActualFace) :
    D.BBEdges.filter (fun e => e ⊆ f.val) =
      (f.val ∩ D.prepared.toPreparedCover.boundaryOwners).powersetCard 2 := by
  classical
  ext e
  simp only [BBEdges,Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨he,hb⟩,hf⟩
    exact ⟨Finset.subset_inter hf hb,((mem_voronoiEdges_iff D.prepared.center e).mp he).1⟩
  · rintro ⟨he,hc⟩
    have hf : e ⊆ f.val := he.trans Finset.inter_subset_left
    have hb : e ⊆ D.prepared.toPreparedCover.boundaryOwners := he.trans Finset.inter_subset_right
    exact ⟨⟨D.face_pair_is_actual_edge f e hf hc,hb⟩,hf⟩

theorem face_BBEdges_card (f : D.ActualFace) :
    (D.BBEdges.filter (fun e => e ⊆ f.val)).card = (D.faceOuterCount f).choose 2 := by
  rw [D.face_BBEdges f,Finset.card_powersetCard]
  rfl

/-- For an actual edge the full subtype of incident actual faces has the
same one/two multiplicity as the original common-cell segment. -/
theorem edge_face_incidence (hρ : ρ < radiusMajorant)
    (e : Finset (Fin D.prepared.m)) (he : e ∈ voronoiEdges D.prepared.center) :
    (Finset.univ.filter (fun f : D.ActualFace => e ⊆ f.val)).card =
      if e ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) then 1 else 2 := by
  classical
  have hc := ((mem_voronoiEdges_iff D.prepared.center e).mp he).1
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
  have hf : (Finset.univ.filter (fun f : D.ActualFace =>
      ({i,j} : Finset (Fin D.prepared.m)) ⊆ f.val)) =
      Finset.univ.filter (fun f : D.ActualFace => s(i,j) ∈ f.linkTriangle.edges) := by
    ext f
    simp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_edge,hij,Finset.insert_subset_iff]
  rw [hf]
  exact (DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.actualLink_pair_incidence D.cycle) D.prepared.normalizedCover
    (hρ.trans (radiusMajorant_lt_one_third.trans (by norm_num))) i j
    ((pair_mem_voronoiEdges_iff D.prepared.center i j).mp he)

/-- Count the same BB edge/face incidences by edges and by faces. -/
theorem BB_incidence_identity (hρ : ρ < radiusMajorant) :
    (D.faceTypes 2).card + 3 * (D.faceTypes 3).card =
      D.boundaryCount + 2 * D.outerChords.card := by
  classical
  let total : ℕ := ∑ e ∈ D.BBEdges,
    (Finset.univ.filter (fun f : D.ActualFace => e ⊆ f.val)).card
  have hswap : total = ∑ f : D.ActualFace, (D.faceOuterCount f).choose 2 := by
    calc
      total = ∑ e ∈ D.BBEdges, ∑ f : D.ActualFace, if e ⊆ f.val then 1 else 0 := by
        simp only [total,Finset.sum_boole,Nat.cast_id]
      _ = ∑ f : D.ActualFace, ∑ e ∈ D.BBEdges, if e ⊆ f.val then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro f _
        simpa only [Finset.sum_boole,Nat.cast_id] using D.face_BBEdges_card f
  have htriangle (f : D.ActualFace) : (D.faceOuterCount f).choose 2 =
      (if D.faceOuterCount f = 2 then 1 else 0) +
      3 * (if D.faceOuterCount f = 3 then 1 else 0) := by
    have h := D.faceOuterCount_le_three f
    have hh : D.faceOuterCount f = 0 ∨ D.faceOuterCount f = 1 ∨
        D.faceOuterCount f = 2 ∨ D.faceOuterCount f = 3 := by omega
    rcases hh with hh | hh | hh | hh <;> simp only [hh] <;> norm_num
  have hbyFace : total = (D.faceTypes 2).card + 3 * (D.faceTypes 3).card := by
    rw [hswap]
    simp_rw [htriangle]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,faceTypes]
  have hinter : D.BBEdges ∩ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) = (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) :=
    Finset.inter_eq_right.mpr (D.boundaryEdges_subset_BBEdges hρ)
  have hcount : 10 ≤ D.cycle.count := D.ten_le_boundaryCount hρ
  have hB := (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_card D.cycle) (by omega)
  change (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle).card = D.boundaryCount at hB
  have hfilter : D.BBEdges.filter (fun e => e ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle)) =
      (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨D.boundaryEdges_subset_BBEdges hρ h,h⟩⟩
  have hbound : (∑ e ∈ D.BBEdges,
      if e ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) then (1 : ℕ) else 0) = D.boundaryCount := by
    simp only [Finset.sum_boole,Nat.cast_id,hfilter,hB]
  have hbyEdge : total + D.boundaryCount = 2 * D.BBEdges.card := by
    change (∑ e ∈ D.BBEdges,
      (Finset.univ.filter (fun f : D.ActualFace => e ⊆ f.val)).card) +
      D.boundaryCount = 2 * D.BBEdges.card
    rw [←hbound,←Finset.sum_add_distrib]
    calc
      (∑ e ∈ D.BBEdges,
          ((Finset.univ.filter (fun f : D.ActualFace => e ⊆ f.val)).card +
            (if e ∈ (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.cycle) then 1 else 0))) = ∑ _e ∈ D.BBEdges, 2 := by
          apply Finset.sum_congr rfl
          intro e he
          rw [D.edge_face_incidence hρ e (Finset.mem_filter.mp he).1]
          split_ifs <;> norm_num
      _ = _ := by simp [Nat.mul_comm]
  rw [hbyFace,D.BBEdges_card hρ] at hbyEdge
  omega

/-- With the complete inner fan and the complete BII ring counted, every
remaining outer chord is accounted for by one BBB triangle.  The geometric
ear identification is performed separately from this exact equality. -/
theorem BBB_card_eq_outerChords (hρ : ρ < radiusMajorant)
    (hIII : D.innerFaces.card + 2 = D.innerCount)
    (hBII : (D.faceTypes 1).card = D.innerCount) :
    (D.faceTypes 3).card = D.outerChords.card := by
  have hfaces := (DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.actual_face_euler D.cycle) D.prepared.normalizedCover
    (hρ.trans (radiusMajorant_lt_one_third.trans (by norm_num)))
  have hF := DiskCovering.Geometry.UnitDiskVoronoi.actualLink_face_card D.prepared.center
  change Fintype.card D.ActualFace = (voronoiFaces D.prepared.center).card at hF
  have htypes := D.faceTypes_partition
  rw [D.faceTypes_zero] at htypes
  have hBI := D.boundary_add_inner
  have hBB := D.BB_incidence_identity hρ
  change (voronoiFaces D.prepared.center).card + D.boundaryCount + 2 =
    2 * D.prepared.m at hfaces
  omega

/-- The actual winding cycle and complete fan theorem discharge both
inputs of the BBB/chord equality for an arbitrary strict competitor. -/
theorem actual_BBB_card_eq_outerChords (hρ : ρ < radiusMajorant) :
    (D.faceTypes 3).card = D.outerChords.card := by
  obtain ⟨c,hweight,hrays⟩ := D.exists_origin_winding_cycle hρ
  obtain ⟨hm,hkI,hguards,hcases⟩ := D.reducedInnerCycle_counts hρ c hrays
  have hk45 : c.length = 4 ∨ c.length = 5 := by
    rcases hcases with h | h <;> omega
  let R := HamiltonianInnerRing.ofCycle D c hkI
  have hIII : D.innerFaces.card + 2 = D.innerCount := by
    rcases hk45 with hk4 | hk5
    · have R4 : D.HamiltonianInnerRing 4 := hk4 ▸ R
      obtain ⟨p,hp,hcard⟩ := D.actual_innerFaces_four_fan R4
      omega
    · have R5 : D.HamiltonianInnerRing 5 := hk5 ▸ R
      obtain ⟨p,hp,hcard⟩ := D.actual_innerFaces_five_fan R5
      omega
  have hBII : (D.faceTypes 1).card = D.innerCount := by
    rw [D.faceTypes_one]
    exact D.biiFaces_card hρ c hk45 hkI hweight
  exact D.BBB_card_eq_outerChords hρ hIII hBII

end ActualBoundaryData

end
end DiskCovering.N15.Lower.Classification
