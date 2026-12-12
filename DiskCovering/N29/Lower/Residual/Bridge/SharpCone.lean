module

public import DiskCovering.N29.Lower.B15.DoubleAngle
public import DiskCovering.N29.Lower.Residual.Bridge.DeepFour

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.SharpCone
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement
open DiskCovering.N29.Lower.Classification.ShellCone DiskCovering.N29.Lower.Classification.EightShellCone Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Set
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {e : Fin n→Point} {ρ : ℝ}

def aperture (c : Point) (ρ : ℝ) := Real.arcsin (2*ρ/max (length c) (1/2))
def credit (O : Finset (Fin n)) (e : Fin n→Point) (ρ : ℝ) {b : ℕ} (o : Fin b→Fin n) (a : Lifts b) :=
  ∑ z : ↥O,min (∑ i∈Finset.univ.filter (fun i => o i=z.val),max (a i).val 0/2) (aperture (e z.val) ρ)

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
    Real.pi ≤ ∑ o : ↥(unitBoundaryCells e),min
      (∑ i∈Finset.univ.filter (fun i => supportOwner P i=o),max (delta P i) 0/2)
      (aperture (e o.val) ρ) := by
  let O := ↥(unitBoundaryCells e)
  let S := supportOwner P
  have hr := h.covering.1
  have hρ : ρ<1/4 := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small;linarith
  have host (o : O) := boundary_center_far h.covering o.property
  have near (i : Fin P.size) := length_le_radius_of_sqDist_le hr (rods h P i).2.2
  have angle := (B15.Classification.FifteenPositiveCaps.sample_credit h C root hd P small).1
  have hp := P.size_ge_three
  let ix := fun k : ℕ => (⟨k%P.size,Nat.mod_lt _ (by omega)⟩ : Fin P.size)
  have suc (k : ℕ) : ix (k+1)=finRotate P.size (ix k) := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change (k+1)%P.size=(k%P.size+1)%P.size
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
    have hh : length (Geometry.Basic.vsub u (e (P.support i)))≤2*ρ := by
      linarith [near i,length_le_radius_of_sqDist_le hr hu]
    change sqNorm (Geometry.Basic.vsub u (e (P.support i))) ≤ (2*ρ)^2
    rw [←length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) hh 2
  have G := B15.Classification.FifteenPositiveCaps.grouped z S (fun o : O => e o.val) (fun _ => 2*ρ) (fun _ => by linarith)
    far (fun k _ => hz k) total.ge (by
      intro k hk
      let i : Fin P.size := ⟨k,hk⟩
      have ast := angle i
      have up : DiskCovering.N29.Lower.Classification.ShellPrice.h (DiskCovering.N29.Lower.Classification.ShellCone.scaled e (P.support i)) ≤ 41/100 :=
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
  simp only [Geometry.CentralPatch.DiskRayCone.width,Geometry.CentralPatch.DiskRayCone.aperture] at G
  have divMin (x y : ℝ) : min (x/Real.pi) (y/Real.pi)=min x y/Real.pi := by
    rcases le_total x y with le|le
    · rw [min_eq_left le,min_eq_left (div_le_div_of_nonneg_right le Real.pi_pos.le)]
    · rw [min_eq_right le,min_eq_right (div_le_div_of_nonneg_right le Real.pi_pos.le)]
  have actual (o : O) : Real.arcsin (2*ρ/length (e o.val))=aperture (e o.val) ρ := by
    unfold aperture
    rw [max_eq_left (by linarith only [host o,hρ])]
  have bound (o : O) (x : ℝ) :
      min (x/Real.pi) (Real.arcsin (2*ρ/length (e o.val))/Real.pi) ≤
        min x (aperture (e o.val) ρ)/Real.pi := by
    rw [actual,divMin]
  have H : 1≤(∑ o : O,min
      (∑ i ∈ Finset.univ.filter (fun i => S i=o),max (delta P i) 0/2)
      (aperture (e o.val) ρ))/Real.pi := by
    rw [Finset.sum_div]
    apply G.trans (Finset.sum_le_sum _)
    intro o _
    rw [Finset.filter_congr_decidable Finset.univ (fun i => S i=o) _]
    simpa only [Finset.sum_div,div_div] using
      bound o (∑ i ∈ Finset.univ.filter (fun i => S i=o),max (delta P i) 0/2)
  simpa only [one_mul] using (le_div_iff₀ Real.pi_pos).mp H

theorem cone_payment {n k : ℕ} {d : Fin n→Point} {o : Fin k→Fin n} {a : Lifts k}
    (owns : ∀ i,o i∈positiveOwners d) (positive : ∀ i,0≤(a i).val)
    (turn : (∑ i,(a i).val)=2*Real.pi) (paid : Real.pi≤credit (positiveOwners d) d ρ o a) :
    ∀ y∈positiveOwners d,(∑ i∈Finset.univ.filter (fun i => o i=y),(a i).val/2)≤aperture (d y) ρ := by
  let O := ↥(positiveOwners d)
  let key : Fin k→O := fun i => ⟨o i,owns i⟩
  let V : O→ℝ := fun y => ∑ i∈Finset.univ.filter (fun i => o i=y.val),(a i).val/2
  have sum : (∑ y,V y)=Real.pi := by
    have byside (i : Fin k) : (∑ y : O,if o i=y.val then (a i).val/2 else 0)=(a i).val/2 := by
      have eq (y : O) : o i=y.val ↔ key i=y :=
        ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
      simp only [eq]
      simp
    calc
      _ = ∑ y : O, ∑ i,if o i=y.val then (a i).val/2 else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        change (∑ i∈Finset.univ.filter (fun i => o i=y.val),(a i).val/2)=_
        rw [Finset.sum_filter]
      _ = ∑ i,∑ y : O,if o i=y.val then (a i).val/2 else 0 := Finset.sum_comm
      _ = Real.pi := by simp_rw [byside];rw [←Finset.sum_div,turn];ring
  have capped : Real.pi≤∑ y : O,min (V y) (aperture (d y.val) ρ) := by
    have same (i : Fin k) : max (a i).val 0=(a i).val := max_eq_left (positive i)
    simpa only [credit,V,same] using paid
  intro y yo
  let t : O := ⟨y,yo⟩
  by_contra! bad
  have smaller : min (V t) (aperture (d t.val) ρ)<V t := lt_of_le_of_lt (min_le_right _ _) bad
  have diff := Finset.sum_lt_sum (fun j (_ : j∈(Finset.univ:Finset O)) => min_le_left (V j) (aperture (d j.val) ρ))
    ⟨t,Finset.mem_univ _,smaller⟩
  linarith only [sum,capped,diff]


theorem sharp {d : Fin n→Point} {r : ℝ} (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (i : Fin n) (own : i∈positiveOwners d) : aperture (d i) r≤Real.arcsin (2/(DiskCovering.N29.Lower.Classification.EightPrice.radialAt DiskCovering.N29.Lower.Classification.SharpShell.scale d i)) := by
  have qpos : 0<(DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ) := by norm_num [DiskCovering.N29.Lower.Classification.SharpShell.scale]
  have wall : (DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ)*r≤1 := by norm_num [Root.cap] at hu;norm_num [DiskCovering.N29.Lower.Classification.SharpShell.scale];linarith
  have dom := DiskCovering.N29.Lower.Classification.EightPrice.owner_domain_at qpos.le M wall own
  have len : 0<length (d i) := by
    have pos : 0<DiskCovering.N29.Lower.Classification.EightPrice.radialAt DiskCovering.N29.Lower.Classification.SharpShell.scale d i := lt_of_lt_of_le (by norm_num [DiskCovering.N29.Lower.Classification.SharpShell.scale]) dom.1
    change 0<(DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ)*length (d i) at pos
    exact pos_of_mul_pos_right pos qpos.le
  have big : 0<max (length (d i)) (1/2) := len.trans_le (le_max_left _ _)
  apply Real.arcsin_le_arcsin
  apply (div_le_div_iff₀ big (mul_pos qpos len)).mpr
  have one := mul_le_mul_of_nonneg_right wall len.le
  change 2*r*((DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ)*length (d i))≤2*max (length (d i)) (1/2)
  nlinarith only [one,le_max_left (length (d i)) (1/2)]

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.SharpCone
