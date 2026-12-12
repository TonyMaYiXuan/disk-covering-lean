module

public import DiskCovering.N29.Lower.B18.K9.Cycle
public import DiskCovering.N29.Lower.B15.PositiveCaps
public import DiskCovering.N29.Lower.B15.Rim

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenPositiveCaps
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary Geometry.Rod.TwoLayerBoundaryCount
open Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement DiskCovering.N29.Lower.Classification.ShellCone DiskCovering.N29.Lower.Classification.EightShellCone Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {e : Fin n → Point} {ρ : ℝ}

private theorem rods {Q : Finset (Fin n)} (h : NormalizedCover e ρ) (P : Data e Q)
    (i : Fin P.size) :
    let w := (P.outsideFace i).witness
    sqDist (e (P.vertex i)) w ≤ ρ^2 ∧
      sqDist (e (P.vertex (finRotate P.size i))) w ≤ ρ^2 ∧
      sqDist w (e (P.support i)) ≤ ρ^2 := by
  let f := P.outsideFace i
  have H (j) (hj : j ∈ f.val) := cell_distance_le h.covering (f.witness_mem h.no_three_collinear j hj)
  have he : f.val = _ := P.outside_vertices i
  exact ⟨by rw [sqDist_swap]; exact H _ (by rw [he]; simp),
    by rw [sqDist_swap]; exact H _ (by rw [he]; simp),H _ (by rw [he]; simp)⟩

theorem sample_credit (h : NormalizedCover e ρ) (C : BoundaryCycle e)
    (root : InteriorVertex e) (hd : deepSites e ⊆ originalBlock root)
    (P : Data e (originalBlock root)) (small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ ≤ 1) :
    (∀ i,|delta P i|/2 ≤ DiskCovering.N29.Lower.Classification.ShellPrice.h (scaled e (P.support i))) ∧
    Real.pi ≤ ∑ o : ↥(unitBoundaryCells e),min
      (∑ i ∈ Finset.univ.filter (fun i => supportOwner P i=o), max (delta P i) 0/2)
      (DiskCovering.N29.Lower.Classification.ShellPrice.k (scaled e o.val)) := by
  let O := ↥(unitBoundaryCells e)
  let S := supportOwner P
  have hr := h.covering.1
  have hρ : ρ<1/4 := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith
  have host (o : O) := boundary_center_far h.covering o.property
  have near (i : Fin P.size) := length_le_radius_of_sqDist_le hr (rods h P i).2.2
  have rad (i : Fin P.size) :
      length (e (P.support i))-ρ ≤ length (P.outsideFace i).witness := by
    have ht := length_vsub_triangle (e (P.support i)) (P.outsideFace i).witness (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (e (P.support i)) _] at ht
    linarith [near i]
  have angle (i : Fin P.size) : |delta P i|/2 ≤ DiskCovering.N29.Lower.Classification.ShellPrice.h (scaled e (P.support i)) := by
    let w := (P.outsideFace i).witness
    have own : 1 - ρ ≤ length (e (P.support i)) := host (S i)
    have far : ρ < length w := by
      dsimp [w]
      linarith only [own, rad i, hρ]
    have apos : 0 < length w := hr.trans_lt far
    have H := Geometry.Rod.AngularWitness.common_witness_angle hr far (rods h P i).1 (rods h P i).2.1
    have tab := (scaled_mem h small (S i)).1
    have t1 : 1<scaled e (P.support i) := by
      norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at tab; exact lt_of_lt_of_le (by norm_num) tab
    have coef : ρ/length w ≤ 1/(scaled e (P.support i)-1) := by
      apply (div_le_div_iff₀ apos (sub_pos.mpr t1)).mpr
      dsimp [scaled]
      nlinarith only [mul_le_mul_of_nonneg_right small (length_nonneg (e (P.support i))),rad i]
    rw [delta,Geometry.Basic.SignedAngle.abs_value]
    exact (by linarith : Geometry.Basic.VectorAngle.angle (e (P.vertex i)) (e (P.vertex (finRotate P.size i)))/2 ≤
      Real.arcsin (ρ/length w)) |>.trans (Real.arcsin_le_arcsin coef)
  refine ⟨angle,?_⟩
  have hp := P.size_ge_three
  let ix := fun k : ℕ => (⟨k%P.size,Nat.mod_lt _ (by omega)⟩ : Fin P.size)
  have suc (k : ℕ) : ix (k+1)=finRotate P.size (ix k) := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change (k + 1) % P.size = (k % P.size + 1) % P.size
    rw [Nat.mod_add_mod]
  let z := fun k : ℕ => e (P.vertex (ix k))
  have hz (k : ℕ) : 0<length (z k) := by
    have := shell_far h.covering (Finset.mem_inter.mp (P.vertex_mem (ix k))).2
    dsimp [z]; linarith
  have step (i : Fin P.size) : signedIncrement (z i.val) (z (i.val+1))=delta P i := by
    rw [←signed_value_eq_increment (hz _) (hz _)]
    simp [z,suc,ix,Nat.mod_eq_of_lt i.isLt,delta]
  have wind := Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one h (by linarith) C
    (originalBlock_subset root) P (fun f hf i hi => DiskCovering.N29.Lower.Classification.ShellCone.exterior_far h hρ root hd hf hi)
  simp only [Geometry.Basic.SignedAngle.turn,←Finset.sum_div] at wind
  have total : (∑ k ∈ Finset.range P.size,signedIncrement (z k) (z (k+1))) = 2*Real.pi := by
    rw [←Fin.sum_univ_eq_sum_range]
    simp only [step,delta]
    simpa only [one_mul] using (div_eq_iff (show 2*Real.pi≠0 by positivity)).mp wind
  have far (o : O) : 2*ρ<length (e o.val) := by linarith [host o]
  have merge (i : Fin P.size) (u : Point) (hu : sqDist u (P.outsideFace i).witness ≤ ρ^2) :
      sqDist u (e (P.support i)) ≤ (2*ρ)^2 := by
    have ht := length_vsub_triangle u (P.outsideFace i).witness (e (P.support i))
    have hh : length (vsub u (e (P.support i)))≤2*ρ := by
      linarith [near i,length_le_radius_of_sqDist_le hr hu]
    change sqNorm (vsub u (e (P.support i))) ≤ (2*ρ)^2
    rw [← length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) hh 2
  have G := grouped z S (fun o : O => e o.val) (fun _ => 2*ρ) (fun _ => by linarith)
    far (fun k _ => hz k) total.ge (by
      intro k hk
      let i : Fin P.size := ⟨k,hk⟩
      have ast := angle i
      have up : DiskCovering.N29.Lower.Classification.ShellPrice.h (scaled e (P.support i)) ≤ 41/100 :=
        (cone_bounds (scaled_mem h small (S i)).1).1
      have := le_abs_self (delta P i)
      rw [show k=i.val from rfl,step]
      linarith [Real.pi_gt_three])
    (by
      intro i
      have a := merge i _ (rods h P i).1
      have b := merge i _ (rods h P i).2.1
      simpa [z,suc,ix,Nat.mod_eq_of_lt i.isLt,S,supportOwner] using And.intro a b)
  simp only [step] at G
  have large (o : O) : Real.arcsin (2*ρ/length (e o.val)) ≤ DiskCovering.N29.Lower.Classification.ShellPrice.k (scaled e o.val) := by
    have ho : 0<length (e o.val) := by linarith [far o]
    apply Real.arcsin_le_arcsin
    apply (div_le_div_iff₀ ho (show 0<scaled e o.val by
      dsimp [scaled]; exact mul_pos (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q]) ho)).mpr
    dsimp [scaled]
    nlinarith only [mul_le_mul_of_nonneg_right small ho.le]
  simp only [Geometry.CentralPatch.DiskRayCone.width,Geometry.CentralPatch.DiskRayCone.aperture] at G
  have bound (o : O) (x : ℝ) : min (x/Real.pi) (Real.arcsin (2*ρ/length (e o.val))/Real.pi) ≤
      min x (DiskCovering.N29.Lower.Classification.ShellPrice.k (scaled e o.val))/Real.pi := by
    rcases le_total x (DiskCovering.N29.Lower.Classification.ShellPrice.k (scaled e o.val)) with H | H
    · rw [min_eq_left H]
      exact min_le_left _ _
    · rw [min_eq_right H]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (large o) Real.pi_pos.le)
  have HH : 1 ≤ (∑ o : O,min
      (∑ i ∈ Finset.univ.filter (fun i => S i=o), max (delta P i) 0/2)
      (DiskCovering.N29.Lower.Classification.ShellPrice.k (scaled e o.val)))/Real.pi := by
    rw [Finset.sum_div]
    apply G.trans (Finset.sum_le_sum _)
    intro o _
    rw [Finset.filter_congr_decidable Finset.univ (fun i => S i = o) _]
    simpa only [Finset.sum_div, div_div] using
      bound o (∑ i ∈ Finset.univ.filter (fun i => S i = o), max (delta P i) 0/2)
  simpa only [one_mul] using (le_div_iff₀ Real.pi_pos).mp HH

/-- Each of the nine actual GP shell edges turns strictly forwards.
Deleting a nonpositive edge would price the entire circle with eight edges
and at most eighteen original exterior owners. -/
theorem sample_nine_positive [NeZero n] (h : NormalizedCover e ρ) (C : BoundaryCycle e)
    (root : InteriorVertex e) (hd : deepSites e ⊆ originalBlock root)
    (P : Data e (originalBlock root)) (small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ ≤ 1)
    (owners : (unitBoundaryCells e).card ≤ 18) (size : P.size=9) : ∀ i,0<delta P i := by
  intro j
  by_contra! bad
  let O := ↥(unitBoundaryCells e)
  let S := supportOwner P
  let T := (Finset.univ : Finset (Fin P.size)).erase j
  let m := fun o : O => (T.filter (fun i => S i=o)).card
  let u := fun i => max (delta P i) 0/2
  let t := fun o : O => scaled e o.val
  let cost := fun o : O => min ((m o:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (t o)) (DiskCovering.N29.Lower.Classification.ShellPrice.k (t o))
  have H := sample_credit h C root hd P small
  have cnt : T.card=8 := by simp [T,Finset.card_erase_of_mem,size]
  have u0 : u j=0 := by simp [u,max_eq_right bad]
  have cap (o : O) : (∑ i ∈ Finset.univ.filter (fun i => S i=o),u i) ≤
      (m o:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (t o) := by
    have del := Finset.sum_erase_add (Finset.univ : Finset (Fin P.size))
      (fun i => if S i=o then u i else 0) (Finset.mem_univ j)
    simp only [u0,ite_self,add_zero] at del
    calc
      _ = ∑ i ∈ T.filter (fun i => S i=o),u i := by simp only [Finset.sum_filter]; exact del.symm
      _ ≤ ∑ _i ∈ T.filter (fun i => S i=o),DiskCovering.N29.Lower.Classification.ShellPrice.h (t o) := by
        apply Finset.sum_le_sum
        intro i hi
        have SI := (Finset.mem_filter.mp hi).2
        have angle := H.1 i
        have val : P.support i=o.val := congrArg Subtype.val SI
        rw [val] at angle
        apply le_trans (b := |delta P i|/2) _ angle
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact max_le (le_abs_self _) (abs_nonneg _)
      _ = _ := by simp [m,nsmul_eq_mul]
  have total : Real.pi ≤ ∑ o,cost o :=
    H.2.trans (Finset.sum_le_sum (fun o _ => min_le_min (cap o) le_rfl))
  have mass : (∑ o : O,(m o:ℝ))=8 := by
    calc
      _ = ∑ o : O,∑ i ∈ T,if S i=o then (1:ℝ) else 0 := by
        simp [m]
      _ = ∑ i ∈ T,∑ o : O,if S i=o then (1:ℝ) else 0 := Finset.sum_comm
      _ = 8 := by
        have one (i : Fin P.size) : (∑ o : O, if S i = o then (1:ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single_of_mem (S i) (Finset.mem_univ (S i))]
          · exact ite_eq_left rfl
          · intro o _ different
            exact ite_eq_right different.symm
        simp only [one, Finset.sum_const, nsmul_eq_mul, cnt, Nat.cast_ofNat, mul_one]
  have each (o : O) : cost o+(1/3:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.beta (t o) ≤
      (m o:ℝ)*(71/200)+(1/3:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.angleCap := by
    have hm : m o≤8 := (Finset.card_le_card (Finset.filter_subset _ T)).trans_eq cnt
    have hs := scaled_mem h small o
    have HH := (DiskCovering.N29.Lower.Classification.ShellPrice.tree18.sound 8 (by norm_num : (0:ℚ)≤1/3) (m o) hm
      (by push_cast; exact hs) DiskCovering.N29.Lower.Classification.ShellPrice.checked18).2
    simpa only [t, cost, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] using HH
  have sum := Finset.sum_le_sum (fun o (_ : o∈Finset.univ) => each o)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,mass,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at sum
  have circle : Real.pi ≤ ∑ o : O,DiskCovering.N29.Lower.Classification.ShellPrice.beta (t o) := circle_budget h small
  have cardinality : Fintype.card O ≤ 18 := by simpa only [O,Fintype.card_coe] using owners
  have bo : (Fintype.card O:ℝ) ≤ 18 := by exact_mod_cast cardinality
  norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.angleCap] at sum
  linarith [Real.pi_gt_d2]

end
end DiskCovering.N29.Lower.B15.Classification.FifteenPositiveCaps
