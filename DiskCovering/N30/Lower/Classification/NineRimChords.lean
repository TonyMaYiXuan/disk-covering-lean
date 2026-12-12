module

public import DiskCovering.N30.Lower.Classification.StrictCases
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.NineRimChords
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (length length_nonneg)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.PhysicalRim
open scoped BigOperators Classical
noncomputable section

/-- A unit winding on nine or ten original shells cannot have a short chord
when both boundary arcs between its endpoints contain at most six edges. -/
theorem no_middle_of_six_steps {k : ℕ} (hk : k=9 ∨ k=10) (p : Fin k → Point) (hp : ∀ i, 0<length (p i))
    (hedge : ∀ i, |DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (finRotate k i))| ≤ 0.127)
    (hw : (∑ i, DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (finRotate k i)))=1)
    (i : Fin k) (t : ℕ) (ht0 : k-t≤6) (ht1 : t≤6) :
    0.224 < |DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p ((finRotate k)^[t] i))| := by
  have size : 9≤k := by omega
  let idx := fun j : ℕ => (finRotate k)^[j] i
  let path := fun j : ℕ => p (idx j)
  let w := fun j : ℕ => DiskCovering.Geometry.Basic.SignedAngle.turn (path j) (path (j+1))
  let step := fun j : Fin k => DiskCovering.Geometry.Basic.SignedAngle.turn (p j) (p (finRotate k j))
  have next (j : ℕ) : idx (j+1)=finRotate k (idx j) := Function.iterate_succ_apply' _ _ _
  have term (j : ℕ) : w j=step (idx j) := by simp only [w,path,next,step]
  have bounds (j : ℕ) : |w j| ≤ 0.127 := by rw [term]; exact hedge (idx j)
  have inj : ∀ a b c : Fin k, (finRotate k)^[b.val] a=(finRotate k)^[c.val] a → b=c :=
    by rcases hk with rfl|rfl <;> decide +kernel
  have surj : ∀ a b : Fin k, ∃ c : Fin k, (finRotate k)^[c.val] a=b :=
    by rcases hk with rfl|rfl <;> decide +kernel
  let e : Fin k ≃ Fin k := Equiv.ofBijective (fun j : Fin k => idx j.val)
    ⟨fun {b c} h => inj i b c h,fun b => surj i b⟩
  have total : (∑ j ∈ Finset.range k,w j)=1 := by
    rw [←Fin.sum_univ_eq_sum_range w k]
    calc
      _ = ∑ j : Fin k, step (e j) := Finset.sum_congr rfl (fun j _ => term j.val)
      _ = ∑ j : Fin k, step j := Equiv.sum_comp e step
      _ = 1 := hw
  by_contra! hchord
  have hbound : |DiskCovering.Geometry.Basic.SignedAngle.turn (path 0) (path t)|≤0.224 := by simpa [path,idx] using hchord
  have htR : (t:ℝ)≤6 := by exact_mod_cast ht1
  have hpre := DiskCovering.N30.Lower.Geometry.ShortTurnPath.prefix_eq_turn_of_edge_bound (p:=path) (n:=t) (F:=0.127)
    (fun j _ => hp (idx j)) (fun j _ => bounds j) hbound (by linarith)
  change (∑ j∈Finset.range t, w j)=DiskCovering.Geometry.Basic.SignedAngle.turn (path 0) (path t) at hpre
  have hrs := Finset.sum_le_sum (s:=Finset.range (k-t)) (fun j _ => (abs_le.mp (bounds (t+j))).2)
  have split := Finset.sum_range_add w t (k-t)
  rw [Nat.add_sub_of_le (by omega : t≤k),total,hpre] at split
  have hrest : (((k-t : ℕ):ℝ)) ≤ 6 := by exact_mod_cast (show k-t≤6 by omega)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hrs
  linarith only [split,hrs,hrest,(abs_le.mp hbound).2]

theorem no_middle {k : ℕ} (hk : k=9) (p : Fin k → Point) (hp : ∀ i, 0<length (p i))
    (hedge : ∀ i, |DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (finRotate k i))| ≤ 0.127)
    (hw : (∑ i, DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (finRotate k i)))=1)
    (i : Fin k) (t : ℕ) (ht0 : 3≤t) (ht1 : t≤6) :
    0.224 < |DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p ((finRotate k)^[t] i))| :=
  no_middle_of_six_steps (Or.inl hk) p hp hedge hw i t (by omega) ht1

variable {n : ℕ} {R : ℝ}

theorem boundary_step (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    {Q : Finset (Fin D.m)} (P : Data D.center Q) (i : Fin P.size) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (P.vertex i)) (D.center (P.vertex (finRotate P.size i)))|≤0.127 := by
  let w := carrier P i
  have hw : 1-2*D.rho ≤ length w := carrier_radius D P i
  have hr := DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU
  unfold DiskCovering.N30.Lower.Classification.EightRim.cap at hr
  have hpos : 0<length w := by linarith
  have hangle := DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle (w:=w) D.radius_nonneg
    (by linarith : D.rho<length w)
    (by rw [sqDist_swap]; exact (carrier_rods D P i).1)
    (by rw [sqDist_swap]; exact (carrier_rods D P i).2.1)
  have hratio : D.rho/length w ≤ 0.387 := (div_le_iff₀ hpos).mpr (by linarith)
  have hs := Real.sin_gt_sub_cube (by norm_num : (0:ℝ)<0.398)
  have ha : Real.arcsin (D.rho/length w)≤0.398 :=
    (Real.arcsin_le_iff_le_sin' (by constructor <;> linarith [Real.pi_gt_d2])).mpr
      (hratio.trans (by linarith only [hs]))
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
  linarith only [hangle,ha,Real.pi_gt_d4]

theorem shell_chord (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    {i j : Fin D.m} (hi : i∈shellSites D.center) (hj : j∈shellSites D.center)
    (hadj : VoronoiAdjacent D.center i j) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn (D.center i) (D.center j)| ≤ 0.224 := by
  obtain ⟨_,w,hwi,hwj⟩ := hadj
  have hdist := Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (cell_distance_le D.covering hwi) (cell_distance_le D.covering hwj)
  have hp := shell_far D.covering hi
  have hq := shell_far D.covering hj
  have hU' := DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU
  unfold DiskCovering.N30.Lower.Classification.EightRim.cap at hU'
  have h0 : 0<length (D.center i) := by linarith
  have hgeom := (DiskCovering.N30.Lower.Classification.EightRim.chord (q:=D.center j) h0).trans hdist
  let a := DiskCovering.Geometry.Basic.VectorAngle.angle (D.center i) (D.center j)
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
  change a ≤ 0.224*(2*Real.pi)
  by_contra! hhigh
  have hhalf : 0.7 ≤ a/2 := by linarith only [hhigh,Real.pi_gt_d4]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2)≤0.7 by linarith [Real.pi_pos])
    (show a/2≤Real.pi/2 by linarith [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc (D.center i) (D.center j)).2]) hhalf
  have hcube := Real.sin_gt_sub_cube (by norm_num : (0:ℝ)<0.7)
  have hs : 0.64 ≤ Real.sin (a/2) := (show (0.64:ℝ) ≤ Real.sin 0.7 by linarith only [hcube]).trans hsin
  have hsum := mul_le_mul_of_nonneg_left hs (add_nonneg (length_nonneg (D.center i)) (length_nonneg (D.center j)))
  change (length (D.center i)+length (D.center j))*Real.sin (a/2)≤2*D.rho at hgeom
  linarith only [hgeom,hsum,hp,hq,hU']

/-- Measured on the original labelled boundary, a genuine neighbor has cyclic
separation one or two. The carrier winding is transported through the original
boundary face witnesses, without changing their Delaunay incidences. -/
theorem short_chords (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    {Q : Finset (Fin D.m)} (P : Data D.center Q) (hk : P.size=9)
    (hw : (∑ j, DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j)))=1)
    (i t : Fin P.size)
    (hadj : VoronoiAdjacent D.center (P.vertex i) (P.vertex ((finRotate P.size)^[t.val] i))) :
    t.val=1 ∨ t.val=2 ∨ t.val=7 ∨ t.val=8 := by
  let p := fun j => D.center (P.vertex j)
  have hu := DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU
  unfold DiskCovering.N30.Lower.Classification.EightRim.cap at hu
  have weight (j : Fin P.size) : D.rho < length (carrier P j) := by linarith [carrier_radius D P j]
  have hs := DiskCovering.Geometry.Basic.CyclicCarrierWinding.turn_sum_eq_of_disks (finRotate P.size) p (carrier P)
    (fun _ => D.rho) (fun _ => D.radius_nonneg) weight
    (fun j => (carrier_rods D P j).1) (fun j => (carrier_rods D P j).2.1)
  have hsum : (∑ j, DiskCovering.Geometry.Basic.SignedAngle.turn (p j) (p (finRotate P.size j)))=1 := hs.symm.trans hw
  have hmem (j : Fin P.size) : P.vertex j ∈ shellSites D.center := (Finset.mem_inter.mp (P.vertex_mem j)).2
  have hpos (j : Fin P.size) : 0<length (p j) := by
    have h := shell_far D.covering (hmem j)
    change 0<length (D.center (P.vertex j))
    linarith
  have hsmall := shell_chord D hU (hmem i) (hmem _) hadj
  have hnot : ¬ (3≤t.val ∧ t.val≤6) := by
    intro hh
    exact hsmall.not_gt (no_middle hk p hpos (boundary_step D hU P) hsum i t.val hh.1 hh.2)
  have hzero : t.val≠0 := by
    intro hz
    apply hadj.1
    simp [hz]
  have ht := t.isLt
  omega

theorem physical {ρ : ℝ} (M : StrictModel ρ) (hN : M.diagram.m=M.diagram.B+11) :
    ∃ P : Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root),
      P.size=9 ∧ ∀ i t : Fin P.size,
        VoronoiAdjacent M.diagram.center (P.vertex i) (P.vertex ((finRotate P.size)^[t.val] i)) →
        t.val=1 ∨ t.val=2 ∨ t.val=7 ∨ t.val=8 := by
  obtain ⟨P,h9,_,_,_,hw⟩ := (M.critical hN).rim
  exact ⟨P,h9,short_chords M.diagram (M.diagram.rho_lt.trans radius_lt_upperRadius) P h9 hw⟩

end
end DiskCovering.N30.Lower.Classification.NineRimChords
