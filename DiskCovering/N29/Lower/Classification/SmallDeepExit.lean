module

public import DiskCovering.N29.Lower.Classification.SmallDeepReplay
public import DiskCovering.N29.Lower.B18.Mass

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.SmallDeep
open Geometry.Basic (length length_vsub_triangle sqNorm)
open DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCircleMass Set Geometry.Wheel.RelativeBoundaryAngle Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

private theorem fixed_budget {n : ℕ} {c : Fin n → Point} {r : ℝ} {j : Fin n}
    (H : OneDeep c r j) (hc : covers n c r) (hr : 0<r) (hU : r≤(Root.cap : ℝ)) :
    (∑ k,(weight k : ℝ))*Real.pi ≤ ∑ v : Active c r,mass (length (site v)) := by
  have single (k : Fin 40) : Real.pi ≤ ∑ v : Active c r,beta (B18.Classification.Eighteen.testRadius k) (length (site v)) := by
    have ht := B18.Classification.Eighteen.prices_valid.1 k
    have hm : (149/100 : ℝ)<(B18.Classification.Eighteen.testRadius k : ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 ht.1
    have hM : (B18.Classification.Eighteen.testRadius k : ℝ)≤451/100 := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 ht.2.1
    have hcut := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (site (c:=c) (r:=r)) (B18.Classification.Eighteen.testRadius k : ℝ) 1
      (by linarith) (fun v => by linarith [site_min hr hU v])
      (fun p hp => by simpa using H.fixed_cover hc hr hU hm hM hp)
    simpa only [beta,← Finset.sum_mul,one_mul] using mul_le_mul_of_nonneg_right hcut Real.pi_pos.le
  calc
    _ = ∑ k,(weight k : ℝ)*Real.pi := Finset.sum_mul ..
    _ ≤ ∑ k,(weight k : ℝ)*(∑ v : Active c r,beta (B18.Classification.Eighteen.testRadius k) (length (site v))) :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (single k)
        (by exact_mod_cast (valid.1 k)))
    _ = _ := by simp only [mass,Finset.mul_sum]; rw [Finset.sum_comm]

theorem joint_budget {n : ℕ} {c : Fin n → Point} {r : ℝ} {j : Fin n}
    (H : OneDeep c r j) (hc : covers n c r) (hr : 0<r) (hU : r≤(Root.cap : ℝ)) :
    let X := unitCenter c r j
    Real.pi ≤ (∑ i : shells c r,let S := unitCenter c r i.val
      mass (length S)+(mu : ℝ)*capMass (-2) 1 (length S) (length (Geometry.Basic.vsub S X)) (sqNorm X)) +
      (∑ i : DiskCovering.N29.Lower.Classification.NineDisk.touches c r,mass (length (unitCenter c r i.val))) := by
  let X := unitCenter c r j
  let S := fun i : shells c r => unitCenter c r i.val
  have hs (i : shells c r) : 0<length (Geometry.Basic.vsub (S i) X) := by
    have ht := length_vsub_triangle (S i) X (0,0)
    rw [length_vsub_zero,length_vsub_zero] at ht
    have hn : 151/100 ≤ length (S i) := site_min hr hU (Sum.inl i)
    have hx : length X ≤ 49/100 := H.e49 hr hU
    linarith
  have hin := B18.Classification.Eighteen.moving_budget S X (H.e49 hr hU) hs (by
    intro u hu
    obtain ⟨i,hi,hd⟩ := H.unit_test_circle hr hu
    exact ⟨⟨i,hi⟩,hd⟩)
  have hl : 0 ≤ (mu : ℝ) := by norm_num [mu]
  have hpay := mul_le_mul_of_nonneg_left hin hl
  rw [Finset.mul_sum] at hpay
  have hfix := fixed_budget H hc hr hU
  rw [Fintype.sum_sum_type] at hfix
  have hon : (mu : ℝ)+(∑ k,(weight k : ℝ))=1 := by exact_mod_cast valid.2
  change Real.pi ≤ (∑ i : shells c r,(mass (length (S i)) +
    (mu : ℝ)*capMass _ _ (length (S i)) (length (Geometry.Basic.vsub (S i) X)) (sqNorm X))) + _
  rw [Finset.sum_add_distrib]
  have hf : (∑ k,(weight k : ℝ))*Real.pi ≤
    (∑ i : shells c r,mass (length (S i))) + ∑ i : DiskCovering.N29.Lower.Classification.NineDisk.touches c r,mass (length (unitCenter c r i.val)) := hfix
  have hsum := add_le_add hpay hf
  rw [← add_mul,hon,one_mul] at hsum
  linarith


/-- In a physical 28-site cover with at least seventeen positive owners,
the radial core cannot consist of one disk. Degree and contact simplicity
play no role in this exclusion. -/
theorem impossible {n : ℕ} {d : Fin n→Point} {r : ℝ} {j : Fin n} (hn : n≤28)
    (W : CountWindow d r) (hb : 17≤(positiveOwners d).card)
    (hc : covers n d r) (hU : r≤(Root.cap : ℝ)) (H : OneDeep d r j) : False := by
  have hr := cover_radius_pos hc
  let S := fun i : shells d r => unitCenter d r i.val
  let X := unitCenter d r j
  have shell (i : shells d r) : 151/100≤length (S i) := site_min hr hU (Sum.inl i)
  have outer (i : DiskCovering.N29.Lower.Classification.NineDisk.touches d r) : 351/100≤length (unitCenter d r i.val) := by
    linarith [unit_outer_min hr i.property,physical_scale hr hU]
  have hs : (∑ i : shells d r,(mass (length (S i))+
      (mu : ℝ)*capMass (-2) 1 (length (S i)) (length (Geometry.Basic.vsub (S i) X)) (sqNorm X)))
      ≤∑ _i : shells d r,(shellCap : ℝ) :=
    Finset.sum_le_sum (fun i _ => marked_bound (shell i) (H.e49 hr hU))
  have ho : (∑ i : DiskCovering.N29.Lower.Classification.NineDisk.touches d r,mass (length (unitCenter d r i.val)))
      ≤∑ _i : DiskCovering.N29.Lower.Classification.NineDisk.touches d r,(outerCap : ℝ) :=
    Finset.sum_le_sum (fun i _ => outer_bound (outer i))
  have price := (joint_budget H hc hr hU).trans (add_le_add hs ho)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at price
  have hpart := W.partition
  have hsub : shells d r⊆DiskCovering.N29.Lower.Classification.NineDisk.others d r := Finset.filter_subset _ _
  have hd := Finset.card_sdiff_add_card_eq_card hsub
  change (deeps d r).card+(shells d r).card=(DiskCovering.N29.Lower.Classification.NineDisk.others d r).card at hd
  rw [H.sole,Finset.card_singleton] at hd
  have htouch := Finset.card_le_card W.positive_touch
  have bounds : (shells d r).card+(DiskCovering.N29.Lower.Classification.NineDisk.touches d r).card≤27 := by omega
  have touch : 17≤(DiskCovering.N29.Lower.Classification.NineDisk.touches d r).card := by omega
  have hb' : ((shells d r).card:ℝ)+((DiskCovering.N29.Lower.Classification.NineDisk.touches d r).card:ℝ)≤27 := by exact_mod_cast bounds
  have ht' : (17:ℝ)≤((DiskCovering.N29.Lower.Classification.NineDisk.touches d r).card:ℝ) := by exact_mod_cast touch
  norm_num [shellCap,outerCap] at price
  linarith only [price,hb',ht',Real.pi_gt_d4]

/-- With at most two non-shell sites in the full non-owner block, both
are precisely the disks which are strictly below the physical shell wall. -/
theorem two_radial {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (W : CountWindow d r) (hc : covers n d r)
    (hu : r≤(Root.cap : ℝ)) (hn : n≤28) (hb : 17≤(positiveOwners d).card)
    {Q : Finset (Fin n)} (full : Q=Finset.univ \ positiveOwners d)
    (few : (Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1).card≤2) :
    deeps d r=Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 ∧ (deeps d r).card=2 := by
  let S := DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
  have sub : deeps d r⊆Q \ S := by
    intro k hk
    obtain ⟨hother,hlo⟩ := Finset.mem_sdiff.mp hk
    have hnO : k∉positiveOwners d := fun hk => DiskCovering.N29.Lower.Classification.NineDisk.mem_others.mp hother (W.positive_touch hk)
    apply Finset.mem_sdiff.mpr
    refine ⟨full ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hnO⟩,?_⟩
    exact fun hs => hlo (Finset.mem_filter.mpr ⟨hother,DiskCovering.N29.Lower.Classification.Eighteen.shell_lower D hc W hs⟩)
  have lo : 0<(deeps d r).card := by
    obtain ⟨i,hi,_⟩ := deep_at_origin hc hu
    exact Finset.card_pos.mpr ⟨i,hi⟩
  have one : (deeps d r).card≠1 := by
    intro h
    obtain ⟨i,hi⟩ := one_deep hc (cover_radius_pos hc) hu h
    exact impossible hn W hb hc hu hi
  have hi := Finset.card_le_card sub
  change (Q \ S).card≤2 at few
  have hcard : (Q \ S).card ≤ (deeps d r).card := by omega
  exact ⟨Finset.eq_of_subset_of_card_le sub hcard,by omega⟩

end
end DiskCovering.N29.Lower.Classification.SmallDeep
