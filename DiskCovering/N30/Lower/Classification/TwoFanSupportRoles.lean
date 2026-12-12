module

public import DiskCovering.N30.Lower.Classification.TwoFanProjection

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanSupportRoles
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.PhysicalRim
open scoped BigOperators Classical
noncomputable section

private theorem nonlocal_turn {k : ℕ} (hk : k=9) (p : Fin k → Point) (hp : ∀ i, 0<length (p i))
    (hedge : ∀ i, |DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (finRotate k i))| ≤ 0.127)
    (hw : (∑ i, DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (finRotate k i)))=1)
    (i : Fin k) (t : ℕ) (ht0 : 2≤t) (ht1 : t≤7) :
    0.091 < |DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p ((finRotate k)^[t] i))| := by
  subst k
  let idx := fun j : ℕ => (finRotate 9)^[j] i
  let path := fun j : ℕ => p (idx j)
  let w := fun j : ℕ => DiskCovering.Geometry.Basic.SignedAngle.turn (path j) (path (j+1))
  let step := fun j : Fin 9 => DiskCovering.Geometry.Basic.SignedAngle.turn (p j) (p (finRotate 9 j))
  have next (j : ℕ) : idx (j+1)=finRotate 9 (idx j) := Function.iterate_succ_apply' _ _ _
  have term (j : ℕ) : w j=step (idx j) := by simp only [w,path,next,step]
  have bounds (j : ℕ) : |w j| ≤ 0.127 := by rw [term]; exact hedge (idx j)
  have inj : ∀ a b c : Fin 9, (finRotate 9)^[b.val] a=(finRotate 9)^[c.val] a → b=c :=
    by decide +kernel
  have surj : ∀ a b : Fin 9, ∃ c : Fin 9, (finRotate 9)^[c.val] a=b :=
    by decide +kernel
  let e : Fin 9 ≃ Fin 9 := Equiv.ofBijective (fun j : Fin 9 => idx j.val)
    ⟨fun {b c} h => inj i b c h,fun b => surj i b⟩
  have total : (∑ j ∈ Finset.range 9,w j)=1 := by
    rw [←Fin.sum_univ_eq_sum_range w 9]
    calc
      _ = ∑ j : Fin 9, step (e j) := Finset.sum_congr rfl (fun j _ => term j.val)
      _ = ∑ j : Fin 9, step j := Equiv.sum_comp e step
      _ = 1 := hw
  by_contra! hchord
  have hbound : |DiskCovering.Geometry.Basic.SignedAngle.turn (path 0) (path t)|≤0.091 := by simpa [path,idx] using hchord
  have htR : (t:ℝ)≤7 := by exact_mod_cast ht1
  have hpre := DiskCovering.N30.Lower.Geometry.ShortTurnPath.prefix_eq_turn_of_edge_bound (p:=path) (n:=t) (F:=0.127)
    (fun j _ => hp (idx j)) (fun j _ => bounds j) hbound (by linarith)
  change (∑ j∈Finset.range t, w j)=DiskCovering.Geometry.Basic.SignedAngle.turn (path 0) (path t) at hpre
  have hrs := Finset.sum_le_sum (s:=Finset.range (9-t)) (fun j _ => (abs_le.mp (bounds (t+j))).2)
  have split := Finset.sum_range_add w t (9-t)
  rw [Nat.add_sub_of_le (by omega : t≤9),total,hpre] at split
  have hrest : (((9-t : ℕ):ℝ)) ≤ 7 := by exact_mod_cast (show 9-t≤7 by omega)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hrs
  linarith only [split,hrs,hrest,(abs_le.mp hbound).2]

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}

theorem adjacent (P : Data D.center Q) (hk : P.size=9) (hU : D.rho<upperRadius)
    (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j)))=1)
    {i j : Fin P.size} (h : P.support i=P.support j) :
    i=j ∨ j=finRotate P.size i ∨ i=finRotate P.size j := by
  have hu := DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU
  have pos (l : Fin P.size) : 0<length (carrier P l) := by
    have hh := carrier_radius D P l
    unfold DiskCovering.N30.Lower.Classification.EightRim.cap at hu
    linarith
  have bound (l : Fin P.size) :
      |DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P l) (carrier P (finRotate P.size l))|≤0.127 := by
    rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn,←DiskCovering.Geometry.Basic.SignedAngle.abs_value]
    apply (div_le_iff₀ (by positivity)).mpr
    have ha := DiskCovering.N30.Lower.Classification.TwoFanProjection.angle_cap P hU l
    norm_num only [TwoFan.Prices.cap, Rat.cast_div, Rat.cast_ofNat] at ha
    linarith only [ha,Real.pi_gt_d4]
  have small := DiskCovering.N30.Lower.Classification.EightRim.common_turn D.radius_nonneg hu
    (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (P.support_outer i)) (carrier_rods D P i).2.2
    (show sqDist (carrier P j) (D.center (P.support i))≤D.rho^2 by rw [h]; exact (carrier_rods D P j).2.2)
  have pen {k : ℕ} (h9 : k=9) (a b : Fin k) :
      a=b ∨ b=finRotate k a ∨ a=finRotate k b ∨
      ∃ t : Fin k, 2≤t.val ∧ t.val≤7 ∧ (finRotate k)^[t.val] a=b := by
    subst k
    revert a b
    decide +kernel
  obtain e | e | e | ⟨t,hl,hr,e⟩ := pen hk i j
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)
  · have big := nonlocal_turn hk (carrier P) pos bound hw i t.val hl hr
    rw [e] at big
    exact False.elim (big.not_ge small)

end
end DiskCovering.N30.Lower.Classification.TwoFanSupportRoles
