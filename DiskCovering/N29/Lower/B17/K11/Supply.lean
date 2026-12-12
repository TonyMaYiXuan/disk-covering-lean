module

public import DiskCovering.N29.Lower.B18.Marked
public import DiskCovering.N29.Lower.Classification.OwnerFootprint

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_scale unitDisk_iff vadd vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCircleMass Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

def scaled {n : ℕ} (d : Fin n→Point) (i : Fin n) := vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (d i)
abbrev eccentricity : ℚ := 5-B18.Classification.Eighteen.Chord.q

def Supply {n : ℕ} (d : Fin n→Point) (S O N : Finset (Fin n)) (x : Fin n) : Prop :=
  let Z := scaled d
  length (Z x)≤(eccentricity:ℝ) ∧ (∀ i,length (Z i)≤441631/100000) ∧
  (∀ i∈S,(B18.Classification.Eighteen.Chord.q:ℝ)-3≤length (Z i)) ∧ (∀ i∈O,(B18.Classification.Eighteen.Chord.q:ℝ)-1≤length (Z i)) ∧
  (∀ i∈N,length (vsub (Z i) (Z x))≤2) ∧
  (∀ R : ℝ,1+(eccentricity:ℝ)<R → R≤(B18.Classification.Eighteen.Chord.q:ℝ) →
    Real.pi≤∑ i∈S∪O,beta R (length (Z i))) ∧
  Real.pi≤∑ i∈O,beta B18.Classification.Eighteen.Chord.q (length (Z i)) ∧
  ∀ b c : ℝ,0<c → 0≤densityMinimum b c (49/100) →
    Real.pi≤∑ i∈N,capMass b c (length (Z i)) (length (vsub (Z i) (Z x))) (sqNorm (Z x))

/-- Fixed observation circles and the moving neighbour circle of one low
site. An additional high, unmarked site may contribute on the two inner
fixed circles without being counted among the actual shell faces. -/
theorem supply_of_partition {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) {x : Fin n} {S : Finset (Fin n)}
    (no : x∉positiveOwners d) (ecc : length (scaled d x)≤(eccentricity:ℝ))
    (sep : ∀ i,i≠x → i∈S∪positiveOwners d) (ns : neighbors D.labels.1 x⊆S)
    (lo : ∀ i,i∈S∪positiveOwners d → (B18.Classification.Eighteen.Chord.q:ℝ)-3≤length (scaled d i)) :
    Supply d S (positiveOwners d) (neighbors D.labels.1 x) x := by
  let O := positiveOwners d
  let N := neighbors D.labels.1 x
  let Z := scaled d
  let q : ℝ := B18.Classification.Eighteen.Chord.q
  have qp : 0<q := by norm_num [q,B18.Classification.Eighteen.Chord.q]
  have hr := cover_radius_pos L.covering
  have qr : q*r≤1 := ((lt_div_iff₀ hr).mp (scaled_target hr hu)).le
  have radial (i : Fin n) : length (Z i)=q*length (d i) := length_vsmul_nonneg _ _ qp.le
  have scaleLeg {a b : Point} (near : sqDist a b≤r^2) : sqDist (vsmul q a) (vsmul q b)≤(q*r)^2 := by
    rw [sqDist_vsmul,mul_pow]; exact mul_le_mul_of_nonneg_left near (sq_nonneg _)
  have pos (i : ↥(S∪O)) : 0<length (Z i.val) := by have h := lo _ i.property; norm_num [B18.Classification.Eighteen.Chord.q] at h; linarith
  refine ⟨ecc,fun i => ?_,fun i h => lo i (Finset.mem_union_left _ h),fun i hi => ?_,fun i hi => ?_,?_,?_,?_⟩
  · rw [radial]
    have h := mul_le_mul_of_nonneg_left (L.radial_wall i) (sq_nonneg q)
    rw [←length_sq] at h
    have hh := pow_le_pow_left₀ (by norm_num : 0≤(10/49:ℝ)) coarse 2
    norm_num [q,B18.Classification.Eighteen.Chord.q] at h ⊢
    nlinarith only [h,hh,length_nonneg (d i)]
  · rw [radial]
    have h := mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.Classification.NineDisk.far hr.le i (W.positive_touch hi)) qp.le
    change q-1≤_; nlinarith only [qr,h]
  · have h := edge_length D L.covering hi
    have eq : vsub (Z i) (Z x)=vsmul q (vsub (d i) (d x)) := by ext <;> dsimp [Z,scaled,vsmul,vsub,q] <;> ring
    rw [eq,length_vsmul_nonneg _ _ qp.le,length_vsub_swap (d i) (d x)]
    nlinarith only [qr,mul_le_mul_of_nonneg_left h qp.le]
  · intro R low high
    have rp : 0<R := by norm_num [eccentricity,B18.Classification.Eighteen.Chord.q] at low; linarith
    have hw := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (fun i : ↥(S∪O) => Z i.val) R 1 rp pos (by
      intro p hp
      let y := vsmul (1/q) p
      have back : vsmul q y=p := by ext <;> dsimp [y,vsmul] <;> field_simp [qp.ne']
      have disk : inUnitDisk y := by
        apply (unitDisk_iff _).mpr
        change sqNorm (vsmul _ p)≤1
        rw [sqNorm_scale,hp,←mul_pow,one_div_mul_eq_div]
        exact (pow_le_pow_left₀ (div_nonneg rp.le qp.le) ((div_le_one qp).mpr high) 2).trans (by norm_num)
      obtain ⟨i,h⟩ := L.covering.2 y disk
      have near : sqDist p (Z i)≤(1:ℝ)^2 := by
        rw [←back]; exact (scaleLeg h).trans (pow_le_pow_left₀ (mul_nonneg qp.le hr.le) qr 2)
      have ne : i≠x := by
        rintro rfl
        have radp : length p=R := by nlinarith [length_sq p,length_nonneg p]
        have tr := length_vsub_triangle p (Z i) (0,0)
        rw [length_vsub_zero,length_vsub_zero,radp] at tr
        linarith only [ecc,low,tr,length_le_radius_of_sqDist_le (by norm_num : 0≤(1:ℝ)) near]
      exact ⟨⟨i,sep i ne⟩,near⟩)
    change Real.pi ≤ ∑ i ∈ S ∪ O, beta R (length (Z i))
    unfold beta
    rw [← Finset.sum_mul, ← Finset.sum_coe_sort]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw Real.pi_pos.le
  · have target := DiskCovering.N29.Lower.Classification.EightPrice.target_sum_at (R:=B18.Classification.Eighteen.Chord.q) (by norm_num [B18.Classification.Eighteen.Chord.q]) L qr
    change Real.pi ≤ ∑ i ∈ O, beta B18.Classification.Eighteen.Chord.q (length (Z i))
    simpa only [DiskCovering.N29.Lower.Classification.EightPrice.footprintAt,DiskCovering.N29.Lower.Classification.EightPrice.radialAt,radial,q] using target
  · intro b c cp dense
    have hx : length (Z x)≤49/100 := ecc.trans (by norm_num [eccentricity,B18.Classification.Eighteen.Chord.q])
    have mass := moving_budget_of_density (fun i : N => Z i.val) (Z x) cp dense hx (fun i => by
      have h := lo _ (Finset.mem_union_left O (ns i.property))
      have tr := length_vsub_triangle (Z i.val) (Z x) (0,0)
      rw [length_vsub_zero,length_vsub_zero] at tr
      norm_num [B18.Classification.Eighteen.Chord.q] at h; linarith) (by
        intro u norm
        obtain ⟨i,hi,leg⟩ := neighbor_circle D hr no norm
        let z := vsmul q (vadd (d x) (vsmul r u))
        have offset : vsub (vadd (Z x) u) z=vsmul (1-q*r) u := by
          ext <;> dsimp [Z,z,scaled,vsub,vadd,vsmul,q] <;> ring
        have un : length u=1 := by nlinarith [length_sq u,length_nonneg u]
        have t := length_vsub_triangle (vadd (Z x) u) z (Z i)
        rw [offset,length_vsmul_nonneg _ _ (sub_nonneg.mpr qr),un,mul_one] at t
        have h : length (vsub z (Z i))≤q*r := length_le_radius_of_sqDist_le (mul_nonneg qp.le hr.le) (scaleLeg leg)
        have dist : length (vsub (vadd (Z x) u) (Z i))≤1 := by linarith
        refine ⟨⟨i,hi⟩,?_⟩
        simpa only [one_pow,length_sq,sqDist,sqNorm,vsub] using pow_le_pow_left₀ (length_nonneg _) dist 2)
    change Real.pi ≤ ∑ i ∈ N, capMass b c (length (Z i))
      (length (vsub (Z i) (Z x))) (sqNorm (Z x))
    rwa [← Finset.sum_coe_sort]

theorem supplied {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) {x : Fin n}
    (full : Q=Finset.univ \ positiveOwners d)
    (deep : Q \ shell Q (positiveOwners d) D.labels.1={x}) :
    neighbors D.labels.1 x⊆shell Q (positiveOwners d) D.labels.1 ∧
      Supply d (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) (neighbors D.labels.1 x) x := by
  let O := positiveOwners d
  let S := shell Q O D.labels.1
  let N := neighbors D.labels.1 x
  let Z := scaled d
  let q : ℝ := B18.Classification.Eighteen.Chord.q
  have qp : 0<q := by norm_num [q,B18.Classification.Eighteen.Chord.q]
  have hr := cover_radius_pos L.covering
  have qr : q*r≤1 := ((lt_div_iff₀ hr).mp (scaled_target hr hu)).le
  have sep (i) (h : i≠x) : i∈S∪O := by
    by_cases owner : i∈O
    · exact Finset.mem_union_right _ owner
    · apply Finset.mem_union_left; by_contra out
      have iq : i∈Q := full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,owner⟩
      exact h (Finset.mem_singleton.mp (deep ▸ Finset.mem_sdiff.mpr ⟨iq,out⟩))
  have xm : x∈Q \ S := by rw [deep]; simp
  have ns : N⊆S := by
    intro i edge
    have neq : i≠x := fun e => not_self _ x (e ▸ edge)
    rcases Finset.mem_union.mp (sep i neq) with h|h
    · exact h
    · exact ((Finset.mem_sdiff.mp xm).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp xm).1,i,h,mem_neighbors.mp edge⟩)).elim
  have far (i : Fin n) (h : i∈S∪O) : 1-3*r≤length (d i) := by
    rcases Finset.mem_union.mp h with h|h
    · exact shell_lower D L.covering W h
    · linarith only [DiskCovering.N29.Lower.Classification.NineDisk.far hr.le i (W.positive_touch h),hr]
  have deepBound := original_one_deep L.covering hu (j:=x) (fun i ne => Or.inr (far i (sep i ne)))
  have radial (i : Fin n) : length (Z i)=q*length (d i) := length_vsmul_nonneg _ _ qp.le
  have ecc : length (Z x)≤(eccentricity:ℝ) := by
    rw [radial]
    have h := mul_le_mul_of_nonneg_left deepBound.eccentricity qp.le
    norm_num [eccentricity,B18.Classification.Eighteen.Chord.q,q] at h qr ⊢
    linarith only [h,qr]
  have lo (i) (hi : i∈S∪O) : (B18.Classification.Eighteen.Chord.q:ℝ)-3≤length (Z i) := by
    rw [radial]; change q-3≤q*length (d i)
    nlinarith only [qr,mul_le_mul_of_nonneg_left (far i hi) qp.le]
  exact ⟨ns,supply_of_partition D L W coarse hu (Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp xm).1) ecc sep ns lo⟩
end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
