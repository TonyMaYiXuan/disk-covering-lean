module

public import DiskCovering.N29.Lower.Classification.ShellPatchWinding
public import DiskCovering.N29.Lower.Classification.ShellPriceData
public import DiskCovering.Geometry.Rod.AngularWitness
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
public import DiskCovering.Energy.SupportCapacity.PolygonRayCover

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.ShellCone
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm unitDisk_iff vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le closest_cell_exists unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.CentralPatch.CentralPatchBoundary Geometry.Rod.TwoLayerBoundaryCount Geometry.Radial.RadialNormalization Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement
open scoped Classical BigOperators
noncomputable section

def supportOwner {n : ℕ} {e : Fin n → Point} {Q : Finset (Fin n)} (P : Data e Q)
    (i : Fin P.size) : ↥(unitBoundaryCells e) := ⟨P.support i,P.support_outer i⟩

def mult {n : ℕ} {e : Fin n → Point} {Q : Finset (Fin n)} (P : Data e Q)
    (o : ↥(unitBoundaryCells e)) : ℕ :=
  (Finset.univ.filter fun i => supportOwner P i=o).card

theorem sum_fibers {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ) (v : κ → ℝ) :
    (∑ i,v (f i)) = ∑ j, ((Finset.univ.filter (fun i => f i=j)).card:ℝ)*v j := by
  classical
  calc
    _ = ∑ i : ι, ∑ j : κ, if f i=j then v j else 0 := by simp
    _ = ∑ j : κ, ∑ i : ι, if f i=j then v j else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]

theorem mult_sum {n : ℕ} {e : Fin n → Point} {Q : Finset (Fin n)} (P : Data e Q) :
    ∑ o, (mult P o : ℝ)=P.size := by
  have count := (sum_fibers (supportOwner P) (fun _ => (1:ℝ))).symm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at count
  refine (Finset.sum_congr rfl (fun o _ => ?_)).trans count
  unfold mult
  apply congrArg (fun s : Finset (Fin P.size) => (s.card : ℝ))
  ext i
  simp only [Finset.mem_filter]

private theorem outer_rods {n : ℕ} {e : Fin n → Point} {Q : Finset (Fin n)} {ρ : ℝ}
    (h : NormalizedCover e ρ) (P : Data e Q) (i : Fin P.size) :
    let w := (P.outsideFace i).witness
    sqDist (e (P.vertex i)) w ≤ ρ^2 ∧
      sqDist (e (P.vertex (finRotate P.size i))) w ≤ ρ^2 ∧
      sqDist w (e (P.support i)) ≤ ρ^2 := by
  let f := P.outsideFace i
  have H (j) (hj : j ∈ f.val) := cell_distance_le h.covering (f.witness_mem h.no_three_collinear j hj)
  have he : f.val = _ := P.outside_vertices i
  exact ⟨by rw [sqDist_swap]; exact H _ (by rw [he]; simp),
    by rw [sqDist_swap]; exact H _ (by rw [he]; simp),H _ (by rw [he]; simp)⟩

/-- Winding is computed on the same patch and its exterior. For any choice
of carrier disks covering the two ends of each edge, each distinct carrier
pays its angular width only once. -/
theorem carrier_sum {n : ℕ} {e : Fin n → Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (hρ : ρ < 1/4) (C : BoundaryCycle e) (root : InteriorVertex e)
    (hd : deepSites e ⊆ originalBlock root) (P : Data e (originalBlock root))
    {ι : Type*} [Fintype ι] (o : Fin P.size → ι) (c : ι → Point) (R : ι → ℝ)
    (hR : ∀ a, 0 ≤ R a) (hfar : ∀ a,R a < length (c a))
    (paid : ∀ i,sqDist (e (P.vertex i)) (c (o i)) ≤ (R (o i))^2 ∧
      sqDist (e (P.vertex (finRotate P.size i))) (c (o i)) ≤ (R (o i))^2) :
    Real.pi ≤ ∑ j, Real.arcsin (R j / length (c j)) := by
  have hp := P.size_ge_three
  let ix := fun k : ℕ => (⟨k%P.size,Nat.mod_lt _ (by omega)⟩ : Fin P.size)
  have suc (k : ℕ) : ix (k+1) = finRotate P.size (ix k) := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    exact (Nat.mod_add_mod k P.size 1).symm
  let z := fun k : ℕ => e (P.vertex (ix k))
  have hz (k : ℕ) : 0 < length (z k) := by
    have hf := shell_far h.covering (Finset.mem_inter.mp (P.vertex_mem (ix k))).2
    dsimp [z]; linarith
  have step (i : Fin P.size) : signedIncrement (z i.val) (z (i.val+1)) =
      Geometry.Basic.SignedAngle.value (e (P.vertex i)) (e (P.vertex (finRotate P.size i))) := by
    rw [← signed_value_eq_increment (hz _) (hz _)]
    simp [z,suc,ix,Nat.mod_eq_of_lt i.isLt]
  have wind := Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one h (by linarith) C
    (originalBlock_subset root) P (fun f hf i hi => exterior_far h hρ root hd hf hi)
  simp only [Geometry.Basic.SignedAngle.turn,← Finset.sum_div] at wind
  have total := (div_eq_iff (show 2*Real.pi ≠ 0 by positivity)).mp wind
  have sumEq : (∑ k ∈ Finset.range P.size,signedIncrement (z k) (z (k+1))) = 2*Real.pi := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [step,one_mul] using total
  have rods (k : ℕ) : sqDist (z k) (c (o (ix k))) ≤ (R (o (ix k)))^2 ∧
      sqDist (z (k+1)) (c (o (ix k))) ≤ (R (o (ix k)))^2 := by
    simpa only [z,suc] using paid (ix k)
  have short (k : ℕ) : signedIncrement (z k) (z (k+1)) < Real.pi := by
    have a := Geometry.Rod.AngularWitness.common_witness_angle (hR _) (hfar _) (rods k).1 (rods k).2
    have b := Real.arcsin_lt_pi_div_two.mpr
      ((div_lt_one (lt_of_le_of_lt (hR _) (hfar _))).mpr (hfar (o (ix k))))
    linarith [signedIncrement_le_angle (hz k) (hz (k+1))]
  have hh := Energy.SupportCapacity.PolygonRayCover.one_le_sum_widths z (fun k => o (ix k)) c R P.size
    (by omega) (fun k _ => hz k) sumEq.ge (fun k _ => short k) hR hfar
    (fun k _ => (rods k).1) (fun k _ => (rods k).2)
  simp only [Geometry.CentralPatch.DiskRayCone.width,Geometry.CentralPatch.DiskRayCone.aperture,← Finset.sum_div] at hh
  simpa using (le_div_iff₀ Real.pi_pos).mp hh

def scaled {n : ℕ} (e : Fin n → Point) (i : Fin n) := (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*length (e i)

theorem scaled_mem {n : ℕ} {e : Fin n → Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (hsmall : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ ≤ 1) (o : ↥(unitBoundaryCells e)) :
    ((DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)-1 ≤ scaled e o.val ∧ scaled e o.val ≤ (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)) := by
  have hq : 0 ≤ (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ) := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q]
  have hlow := mul_le_mul_of_nonneg_left (boundary_center_far h.covering o.property) hq
  have hw := h.radial_wall o.val
  have hl : length (e o.val) ≤ 1 := by nlinarith [length_sq (e o.val),sq_nonneg ρ,length_nonneg (e o.val)]
  exact ⟨by dsimp [scaled]; linarith,by simpa [scaled] using mul_le_mul_of_nonneg_left hl hq⟩

theorem circle_budget {n : ℕ} [NeZero n] {e : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover e ρ) (hsmall : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ ≤ 1) :
    Real.pi ≤ ∑ o : ↥(unitBoundaryCells e), DiskCovering.N29.Lower.Classification.ShellPrice.beta (scaled e o.val) := by
  let q := (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)
  have hq : 0 < q := by norm_num [q,DiskCovering.N29.Lower.Classification.ShellPrice.q]
  have hρ : ρ ≤ 1/q := (le_div_iff₀ hq).mpr (by simpa [q,mul_comm] using hsmall)
  have hl (o : ↥(unitBoundaryCells e)) : 0 < length (e o.val) := by
    have hf := boundary_center_far h.covering o.property
    norm_num [q,DiskCovering.N29.Lower.Classification.ShellPrice.q] at hρ
    linarith
  have harc := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (fun o : ↥(unitBoundaryCells e) => e o.val)
    1 (1/q) zero_lt_one hl (by
      intro p hp
      have hp' : sqNorm p=1 := by simpa using hp
      obtain ⟨i,hi⟩ := closest_cell_exists e p ((unitDisk_iff p).mpr hp'.le)
      exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp',hi⟩⟩,
        (cell_distance_le h.covering hi).trans (pow_le_pow_left₀ h.covering.1 hρ 2)⟩)
  have he (o : ↥(unitBoundaryCells e)) : Geometry.Circle.CircleDiskCapacity.width 1 (1/q) (length (e o.val)) =
      DiskCovering.N29.Lower.Classification.ShellPrice.beta (scaled e o.val)/Real.pi := by
    unfold Geometry.Circle.CircleDiskCapacity.width DiskCovering.N29.Lower.Classification.ShellPrice.beta scaled
    congr 2
    change _ = (q^2+(q*length (e o.val))^2-1)/(2*q*(q*length (e o.val)))
    field_simp [hq.ne',(hl o).ne']
    ring
  simp only [he,← Finset.sum_div] at harc
  simpa using (le_div_iff₀ Real.pi_pos).mp harc

/-- A carrier may be either the one common outer-face witness of an edge
or the actual owner supporting several edges. The cheaper choice is made
separately for each owner, before charging the full-turn cover. -/
theorem joint_budget {n : ℕ} {e : Fin n → Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (hsmall : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ ≤ 1) (C : BoundaryCycle e) (root : InteriorVertex e)
    (hd : deepSites e ⊆ originalBlock root) (P : Data e (originalBlock root)) :
    Real.pi ≤ ∑ o : ↥(unitBoundaryCells e),
      min ((mult P o:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (scaled e o.val)) (DiskCovering.N29.Lower.Classification.ShellPrice.k (scaled e o.val)) := by
  classical
  let O := ↥(unitBoundaryCells e)
  let T := fun o : O => scaled e o.val
  let S := supportOwner P
  let W := fun i => (P.outsideFace i).witness
  let useEdge (o : O) := (mult P o:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (T o) ≤ DiskCovering.N29.Lower.Classification.ShellPrice.k (T o)
  let K := O ⊕ Fin P.size
  let pay (i : Fin P.size) : K := if useEdge (S i) then .inr i else .inl (S i)
  let centers : K → Point := Sum.elim (fun o => e o.val) W
  let radii : K → ℝ := Sum.elim (fun o => if useEdge o then 0 else 2*ρ)
    (fun i => if useEdge (S i) then ρ else 0)
  have hσ := h.covering.1
  have hquarter : ρ < 1/4 := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at hsmall; linarith
  have host (o : O) : 1-ρ ≤ length (e o.val) := boundary_center_far h.covering o.property
  have distw (i : Fin P.size) : length (vsub (W i) (e (S i).val)) ≤ ρ :=
    length_le_radius_of_sqDist_le hσ (outer_rods h P i).2.2
  have radw (i : Fin P.size) : length (e (S i).val)-ρ ≤ length (W i) := by
    have ht := length_vsub_triangle (e (S i).val) (W i) (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (e (S i).val) (W i)] at ht
    linarith [distw i]
  have hf (j : K) : radii j < length (centers j) := by
    cases j with
    | inl o => dsimp [radii,centers]; split <;> linarith [host o]
    | inr i => dsimp [radii,centers]; split <;> linarith [radw i,host (S i)]
  have merge (i : Fin P.size) (u : Point) (hu : sqDist u (W i) ≤ ρ^2) :
      sqDist u (e (S i).val) ≤ (2*ρ)^2 := by
    have ht := length_vsub_triangle u (W i) (e (S i).val)
    have hh : length (vsub u (e (S i).val)) ≤ 2*ρ := by linarith [distw i,length_le_radius_of_sqDist_le hσ hu]
    change sqNorm (vsub u (e (S i).val)) ≤ _
    simpa only [length_sq] using pow_le_pow_left₀ (length_nonneg _) hh 2
  have H := carrier_sum h hquarter C root hd P pay centers radii (by
    intro j; cases j <;> dsimp [radii] <;> split <;> linarith) hf (by
    intro i
    obtain ⟨ha,hb,_⟩ := outer_rods h P i
    by_cases hz : useEdge (S i)
    · simpa [pay,radii,centers,hz,W] using And.intro ha hb
    · simpa [pay,radii,centers,hz] using And.intro (merge i _ ha) (merge i _ hb))
  have hlarge (o : O) : Real.arcsin (2*ρ/length (e o.val)) ≤ DiskCovering.N29.Lower.Classification.ShellPrice.k (T o) := by
    apply Real.arcsin_le_arcsin
    have hf' : 0 < length (e o.val) := by linarith [host o]
    apply (div_le_div_iff₀ hf' (show 0 < T o by
      dsimp [T,scaled]; exact mul_pos (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q]) hf')).mpr
    change 2*ρ*((DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*length (e o.val)) ≤ 2*length (e o.val)
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hf'.le]
  have hsmall' (i : Fin P.size) : Real.arcsin (ρ/length (W i)) ≤ DiskCovering.N29.Lower.Classification.ShellPrice.h (T (S i)) := by
    have hpos : 0 < length (W i) := by linarith [host (S i),radw i]
    have ts := (scaled_mem h hsmall (S i)).1
    have ht : 1 < T (S i) := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at ts; exact lt_of_lt_of_le (by norm_num) ts
    apply Real.arcsin_le_arcsin
    apply (div_le_div_iff₀ hpos (sub_pos.mpr ht)).mpr
    dsimp [T,scaled]
    nlinarith only [mul_le_mul_of_nonneg_right hsmall (length_nonneg (e (S i).val)),radw i]
  let big (o : O) := if useEdge o then 0 else DiskCovering.N29.Lower.Classification.ShellPrice.k (T o)
  let small (o : O) := if useEdge o then DiskCovering.N29.Lower.Classification.ShellPrice.h (T o) else 0
  have hbig : (∑ o : O,Real.arcsin (radii (.inl o)/length (centers (.inl o)))) ≤ ∑ o,big o := by
    apply Finset.sum_le_sum; intro o _
    by_cases hz : useEdge o <;> simp [radii,centers,big,hz,hlarge]
  have hsingle : (∑ i : Fin P.size,Real.arcsin (radii (.inr i)/length (centers (.inr i)))) ≤ ∑ i,small (S i) := by
    apply Finset.sum_le_sum; intro i _
    by_cases hz : useEdge (S i) <;> simp [radii,centers,small,hz,hsmall']
  rw [Fintype.sum_sum_type] at H
  apply (H.trans (add_le_add hbig hsingle)).trans
  rw [sum_fibers S small,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro o _
  rw [Finset.filter_congr_decidable Finset.univ (fun i => S i = o) _]
  change big o+(mult P o:ℝ)*small o ≤ min _ _
  by_cases hz : useEdge o
  · simp [big,small,hz,min_eq_left (show _ ≤ _ from hz),T]
  · simp [big,small,hz,min_eq_right (le_of_not_ge hz),T]

end
end DiskCovering.N29.Lower.Classification.ShellCone
