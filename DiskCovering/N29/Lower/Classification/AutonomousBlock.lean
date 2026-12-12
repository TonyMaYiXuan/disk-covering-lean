module

public import DiskCovering.N29.Lower.Classification.OriginalFilling
public import DiskCovering.N29.Lower.Classification.NineDiskObstruction
public import DiskCovering.Geometry.CentralPatch.CentralBlockGraph

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle restrictCenters sqNorm unitDisk_iff vsmul)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open Geometry.Radial (length_vsmul_nonneg radialProjectionAt)
open Set Filter Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Rod.TwoLayerBoundaryCount
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchBarrier Geometry.CentralPatch.CentralRootBlock
open scoped Topology Classical BigOperators
noncomputable section

/-- Original vertices in the block incident with at least one positive owner. -/
def ownerShell {n : ℕ} (Q O : Finset (Fin n)) (E : FaceSet n) :=
  Q.filter (fun i => ∃ j ∈ O, ({i,j} : Finset (Fin n)) ∈ E)

def BlockAvoids {n : ℕ} (Q : Finset (Fin n)) (E : FaceSet n) : Prop :=
  ∀ s x y : ↥Q, x ≠ s → y ≠ s →
    Combinatorics.RootBlock.Avoid (fun u v : ↥Q => ({u.val,v.val} : Finset (Fin n)) ∈ E) s x y

def ServesCore {n : ℕ} (d : Fin n → Point) (r : ℝ) (Q : Finset (Fin n)) : Prop :=
  ∀ p : Point, length p ≤ 1-2*r → p ∈ diskUnion d r Q

theorem ten_of_serves_core {n : ℕ} {d : Fin n → Point} {r : ℝ}
    {Q : Finset (Fin n)} (hQ : ServesCore d r Q) (hr : 0 < r) (hu : r < 2/9) :
    10 ≤ Q.card := by
  classical
  let L := (5/2 : ℝ)*r
  have hL : 0 < L := by dsimp [L]; positivity
  by_contra! h
  apply NineDisk.nine_disk_obstruction
  apply feasible_pad (by omega : Q.card ≤ 9)
  refine ⟨fun i => vsmul (1/L) (restrictCenters d Q i),by norm_num,?_⟩
  intro p hp
  have hp' : length p ≤ 1 := length_le_of_sq_le zero_le_one (by simpa using (unitDisk_iff p).mp hp)
  have hs : length (vsmul L p) ≤ 1-2*r := by
    rw [length_vsmul_nonneg L p hL.le]
    exact (mul_le_of_le_one_right hL.le hp').trans (by dsimp [L]; linarith)
  obtain ⟨i,hi,hd⟩ := hQ _ hs
  refine ⟨Q.equivFin ⟨i,hi⟩,?_⟩
  simp only [restrictCenters,Equiv.symm_apply_apply]
  have he : sqDist p (vsmul (1/L) (d i)) = sqDist (vsmul L p) (d i)/L^2 := by
    dsimp [sqDist,vsmul]; field_simp [hL.ne']
  rw [he]
  apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
  dsimp [L]
  nlinarith only [hd]

private theorem eight_circle {m : ℕ} (c : Fin m → Point)
    (hc : ∀ p, sqNorm p = 1 → ∃ i, sqDist p (c i) ≤ (2/5 : ℝ)^2) : 8 ≤ m := by
  let J := Finset.univ.filter (fun i : Fin m => 0 < length (c i))
  have hcover (p : Point) (hp : sqNorm p = (1:ℝ)^2) :
      ∃ i : ↥J, sqDist p (c i.val) ≤ (2/5 : ℝ)^2 := by
    obtain ⟨i,hi⟩ := hc p (by simpa using hp)
    have hp1 : length p = 1 := by nlinarith [length_nonneg p,length_sq p]
    have hd := length_le_radius_of_sqDist_le (by norm_num : (0:ℝ) ≤ 2/5) hi
    have ht := length_vsub_triangle p (c i) (0,0)
    rw [length_vsub_zero,length_vsub_zero,hp1] at ht
    exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩⟩,hi⟩
  have hp (i : ↥J) : 0 < length (c i.val) := (Finset.mem_filter.mp i.property).2
  have ha := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (fun i : ↥J => c i.val) 1 (2/5)
    zero_lt_one hp hcover
  have hb : (1 : ℝ) ≤ ∑ _i : ↥J, Real.arcsin (2/5) / Real.pi :=
    ha.trans (Finset.sum_le_sum fun i _ => NineDisk.width_le (by norm_num) (by norm_num) (hp i))
  have widthBudget : (1 : ℝ) ≤ (J.card * Real.arcsin (2/5)) / Real.pi := by
    simpa [nsmul_eq_mul, mul_div_assoc] using hb
  have hw : Real.pi ≤ J.card*Real.arcsin (2/5) := by
    simpa only [one_mul] using (le_div_iff₀ Real.pi_pos).mp widthBudget
  by_contra! h
  have hJ : J.card ≤ m := (Finset.card_le_card (Finset.subset_univ J)).trans (by simp)
  have hj : (J.card : ℝ) ≤ 7 := by exact_mod_cast (by omega : J.card ≤ 7)
  linarith [mul_le_mul_of_nonneg_right hj (Real.arcsin_nonneg.mpr (by norm_num : (0:ℝ) ≤ 2/5)),
    NineDisk.asin_upper7]

private theorem sample_eight {n : ℕ} [NeZero n] {e : Fin n → Point} {ρ : ℝ}
    (h : covers n e ρ) (hr : 0 < ρ) (hu : ρ < 2/9) (D : CutData e) : 8 ≤ D.blockShell.card := by
  let L := (5/2 : ℝ)*ρ
  have hL : 0 < L := by dsimp [L]; positivity
  let c := fun j : Fin D.blockShell.card =>
    vsmul (1/L) (radialProjectionAt L (restrictCenters e D.blockShell j))
  apply eight_circle c
  intro p hp
  obtain ⟨i,hi,hd⟩ := projected_circle_cover D h hL (by dsimp [L]; linarith)
    (by dsimp [L]; linarith) (fun s hs => by linarith [shell_far h hs]) p hp
  have hscale : ρ/L = 2/5 := by dsimp [L]; field_simp [hr.ne']
  exact ⟨D.blockShell.equivFin ⟨i,hi⟩,by simpa [c,restrictCenters,hscale] using hd⟩

/-- One normalized realization of the *same* stabilized labels and a root
block in that realization. Its root can vary with the realization. -/
def BlockSample {n : ℕ} (d : Fin n → Point) (mark : Fin n → Rim) (r : ℝ)
    (K : DiagramLabels n) (Q : Finset (Fin n)) (η : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < η ∧ r+2*ε < 2/9 ∧
    ∃ (e : Fin n → Point) (C : BoundaryCycle e) (v : InteriorVertex e),
      Approximation d e mark r ε ∧ voronoiFaces e = K.1 ∧ rimPairs C = K.2 ∧
      v.val ∉ shellSites e ∧ VoronoiCell e v.val (0,0) ∧ originalBlock v = Q

private theorem recurring_block {n : ℕ} [NeZero n] {d : Fin n → Point}
    {mark : Fin n → Rim} {r : ℝ} {K : DiagramLabels n}
    (h : Recurs d mark r K) (hu : r < 2/9) :
    ∃ Q, ∀ η : ℝ, 0 < η → BlockSample d mark r K Q η := by
  have hall : ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ Q, BlockSample d mark r K Q η := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη' : 0 < η := hη
    let b := ((2/9 : ℝ)-r)/2
    have hb : 0 < b := by dsimp [b]; linarith
    obtain ⟨ε,h0,he,e,C,ha,_,hF,hR⟩ := h (min η b) (lt_min hη' hb)
    have hρ : r+2*ε < 2/9 := by have := he.trans_le (min_le_right η b); dsimp [b] at this; linarith
    obtain ⟨v,hv,hc⟩ := deep_contains_origin ha.normalized.covering (by linarith)
      (by norm_num : (0:ℝ) < 1/4) (by norm_num) (by linarith)
    obtain ⟨hi,hs⟩ := Finset.mem_sdiff.mp hv
    let w : InteriorVertex e := ⟨v,hi⟩
    exact ⟨originalBlock w,ε,h0,he.trans_le (min_le_left _ _),hρ,e,C,w,ha,hF,hR,hs,hc,rfl⟩
  obtain ⟨Q,hQ⟩ := Filter.frequently_exists.mp hall.frequently
  refine ⟨Q,fun η hη => ?_⟩
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t < η := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)
  obtain ⟨t,ht',htη⟩ := (hQ.and_eventually ht).exists
  obtain ⟨ε,h0,hε,hh,rest⟩ := ht'
  exact ⟨ε,h0,hε.trans htη,hh,rest⟩

private theorem same_block_covers {n : ℕ} [NeZero n] {d : Fin n → Point}
    {mark : Fin n → Rim} {r : ℝ} {K : DiagramLabels n} {Q : Finset (Fin n)}
    (samples : ∀ η : ℝ, 0 < η → BlockSample d mark r K Q η)
    (hr : 0 < r) (_hu : r < 2/9) : ServesCore d r Q := by
  obtain ⟨_,_,_,_,_,_,root,_,_,_,_,_,hroot⟩ := samples 1 zero_lt_one
  have hne : Q.Nonempty := ⟨root.val,hroot ▸ origin_mem root⟩
  have hopen (p : Point) (hp : length p < 1-2*r) : p ∈ diskUnion d r Q := by
    obtain ⟨i,hi,hmin⟩ := Q.exists_min_image (fun j => length (Geometry.Basic.vsub p (d j))) hne
    refine ⟨i,hi,?_⟩
    have hle : length (Geometry.Basic.vsub p (d i)) ≤ r := by
      by_contra! hfar
      let δ := min ((length (Geometry.Basic.vsub p (d i))-r)/4) ((1-2*r-length p)/8)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      obtain ⟨ε,h0,hε,hρ,e,C,v,ha,_,_,_,hc,hQ⟩ := samples δ hδ
      let T := cutData v hc (deep_bypass ha.normalized)
      let L := (length p + (1-2*(r+2*ε)))/2
      have hgap : length p < 1-2*(r+2*ε) := by
        have := hε.trans_le (min_le_right _ _); linarith
      have hL : 0 < L := by dsimp [L]; linarith [length_nonneg p]
      have hlen : length p ≤ L := by dsimp [L]; linarith
      have hpL : p ∈ centralDisk L := by
        change sqNorm p ≤ L^2
        rw [← length_sq]
        exact pow_le_pow_left₀ (length_nonneg _) hlen 2
      have hx := centralDisk_subset_region T ha.normalized.covering hL
        (show L ≤ 1 by dsimp [L]; linarith)
        (show L+2*(r+2*ε) < 1 by dsimp [L]; linarith)
        (fun s hs => by linarith [shell_far ha.normalized.covering hs]) hpL
      have hpaid : p ∈ diskUnion e (r+2*ε) (originalBlock v) := by
        rcases hx with ⟨j,hj,hcell⟩ | ⟨_,j,hj,hjdist⟩
        · exact ⟨j,hj,cell_distance_le ha.normalized.covering hcell⟩
        · exact ⟨j,(Finset.mem_inter.mp hj).1,hjdist⟩
      obtain ⟨j,hj,hd⟩ := hpaid
      have hnear := length_le_radius_of_sqDist_le ha.normalized.covering.1 hd
      have htriangle := length_vsub_triangle p (e j) (d j)
      rw [length_vsub_swap (e j) (d j)] at htriangle
      have hbest := hmin j (hQ ▸ hj)
      have herr := hε.trans_le (min_le_left _ _)
      linarith [ha.moved j]
    change sqNorm (Geometry.Basic.vsub p (d i)) ≤ r^2
    rw [← length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) hle 2
  intro p hp
  let S := (fun t : ℝ => vsmul t p) ⁻¹' diskUnion d r Q
  have hs : IsClosed S := (diskUnion_closed _ _ _).preimage (by fun_prop [vsmul])
  have hi : Ico (0:ℝ) 1 ⊆ S := by
    intro t ht
    apply hopen
    rw [length_vsmul_nonneg _ _ ht.1]
    have hR : 0 < 1-2*r := by linarith
    exact (mul_le_mul_of_nonneg_left hp ht.1).trans_lt (by nlinarith [mul_pos (sub_pos.mpr ht.2) hR])
  have h1 : (1:ℝ) ∈ closure (Ico (0:ℝ) 1) := by
    rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨zero_le_one,le_rfl⟩
  simpa [S,vsmul] using (hs.closure_subset_iff.mpr hi) h1

/-- Non-owner block, its original disks and the precise extra hypothesis
under which all deep labels are in this block. Both graphs use the selected
face diagonals. -/
structure Autonomous {n : ℕ} (d : Fin n → Point) (mark : Fin n → Rim) (r : ℝ) (K : DiagramLabels n)
    (Q : Finset (Fin n)) : Prop where
  nonowners : Disjoint Q (positiveOwners d)
  paths : BlockAvoids Q (diskEdges K.1)
  covers : ServesCore d r Q
  ten : 10 ≤ Q.card
  eight : 8 ≤ (ownerShell Q (positiveOwners d) (diskEdges K.1)).card
  samples : ∀ η : ℝ, 0 < η → BlockSample d mark r K Q η

theorem block_shell_labels {n : ℕ} {d e : Fin n → Point} {mark : Fin n → Rim}
    {r ε : ℝ} {K : DiagramLabels n} (ha : Approximation d e mark r ε)
    (C : BoundaryCycle e) (hρ : r+2*ε < 1/2) (hF : voronoiFaces e = K.1)
    (v : InteriorVertex e) :
    ownerShell (originalBlock v) (positiveOwners d) (diskEdges K.1) =
      originalBlock v ∩ shellSites e := by
  classical
  rw [← hF,normalized_edges C ha.normalized hρ,← ha.boundary_labels]
  ext i
  simp only [ownerShell,Finset.mem_filter,Finset.mem_inter,shellSites]
  constructor
  · rintro ⟨hi,j,hj,he⟩
    exact ⟨hi,originalBlock_subset v hi,j,hj,(pair_mem_voronoiEdges_iff _ _ _).mp he⟩
  · rintro ⟨hi,_,j,hj,hij⟩
    exact ⟨hi,j,hj,(pair_mem_voronoiEdges_iff _ _ _).mpr hij⟩

theorem Recurs.autonomous {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (h : Recurs d mark r K) (hc : covers n d r)
    (hu : r < 2/9) : ∃ Q, Autonomous d mark r K Q := by
  obtain ⟨t,_⟩ := hc.2 (0,0) (by norm_num [inUnitDisk,sqDist])
  let : NeZero n := ⟨by have := t.isLt; omega⟩
  have hr := cover_radius_pos hc
  obtain ⟨Q,hQ⟩ := recurring_block h hu
  have hcov := same_block_covers hQ hr hu
  obtain ⟨ε,hε,_,hρ,e,C,v,ha,hF,_,hs,hv,heq⟩ := hQ 1 zero_lt_one
  subst Q
  refine ⟨_,?_,?_,hcov,ten_of_serves_core hcov hr hu,?_,hQ⟩
  · apply Finset.disjoint_left.mpr
    intro i hi
    rw [← ha.boundary_labels]
    exact mem_interiorSites.mp (originalBlock_subset v hi)
  · intro s x y hx hy
    rw [← hF,normalized_edges C ha.normalized (by linarith)]
    have hold := Geometry.CentralPatch.CentralBlockGraph.avoid ha.normalized v hs s x y hx hy
    refine ⟨hx,hy,?_⟩
    exact Combinatorics.RootBlock.reachable_map _ _ id (fun a b hab =>
      ⟨hab.1,hab.2.1,(pair_mem_voronoiEdges_iff e a.val b.val).mpr hab.2.2⟩) hold.2.2
  · rw [block_shell_labels ha C (by linarith) hF v]
    exact sample_eight ha.normalized.covering (by linarith) hρ (cutData v hv (deep_bypass ha.normalized))

theorem Autonomous.attachment_budget {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q) :
    let a := (Finset.univ \ (Q ∪ positiveOwners d)).card
    (positiveOwners d).card + a + Q.card = n ∧ (positiveOwners d).card + a ≤ n-10 := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Q ∪ positiveOwners d))
  rw [Finset.card_union_of_disjoint A.nonowners,Finset.card_univ,Fintype.card_fin] at h
  dsimp only
  have := A.ten
  omega

end
end DiskCovering.N29.Lower.Classification
