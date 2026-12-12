module

public import DiskCovering.N29.Lower.B18.FanProbe
public import DiskCovering.N29.Lower.Classification.EightShellFootprint

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (shell shell_lower)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_scale unitDisk_iff vsmul)
open Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval
open scoped BigOperators Classical
noncomputable section

theorem scaled_small {r : ℝ} (hu : r≤(Root.cap:ℝ)) : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r≤1 := by
  norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q,Root.cap] at hu ⊢; linarith

/-- The address is tested against the radii of the original endpoints and
the original exterior third vertex. The sign and the angle bound both come
from the same lifted boundary walk. -/
theorem physical_sample {n b : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin b→Fin n} {a : K9.Classification.Eighteen.Chord.Lifts b}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : K9.Classification.Eighteen.Chord.NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (H : K9.Classification.Eighteen.Chord.NineGeometry d v a) (i : Fin b) (j : Fin 3)
    (hs : Contains sampleLeft (DiskCovering.N29.Lower.Classification.EightPrice.radial d (v i)))
    (ht : Contains sampleRight (DiskCovering.N29.Lower.Classification.EightPrice.radial d (v (finRotate b i))))
    (hv : Contains sampleOwner (DiskCovering.N29.Lower.Classification.EightPrice.radial d (o i))) :
    charge j (DiskCovering.N29.Lower.Classification.EightPrice.radial d (v i)) (DiskCovering.N29.Lower.Classification.EightPrice.radial d (v (finRotate b i)))
      (DiskCovering.N29.Lower.Classification.EightPrice.radial d (o i)) (a i).val≤213/1000 := by
  apply sample_sound j hs ht hv
  apply K9.Classification.Eighteen.Chord.step_limit (D:=D) L W hu P H _ i
  intro k
  have hmem := P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ k)
  have hb := shell_lower D L.covering W hmem
  have hr := hu.trans_lt (show (Root.cap:ℝ)<2/9 by norm_num [Root.cap])
  linarith

/-- Simultaneously rescale the complete original covering by 451/100.
The fixed circles fit inside the target and all rod radii become at most
one. Therefore their four prices apply to the same physical shell and
owners, for every covering radius through cap. -/
theorem physical_mass {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=18)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=10) :
    Real.pi ≤ (∑ i∈shell Q (positiveOwners d) D.labels.1,mass (DiskCovering.N29.Lower.Classification.EightPrice.radial d i))+
      ∑ i∈positiveOwners d,mass (DiskCovering.N29.Lower.Classification.EightPrice.radial d i) := by
  let S := shell Q (positiveOwners d) D.labels.1
  let O := positiveOwners d
  let B := S ∪ O
  let q : ℝ := DiskCovering.N29.Lower.Classification.EightPrice.q
  have qr := scaled_small hu
  have qp : 0<q := by norm_num [q,DiskCovering.N29.Lower.Classification.EightPrice.q]
  obtain ⟨x,hx,J,_⟩ := ten_star D A L W hu hn hb P hs
  have cnt : S.card=10 := P.size_eq.symm.trans hs
  have hlt := A.shell_lt
  change S.card<Q.card at hlt
  have hab := A.attachment_budget.1
  have hQ : Q.card=11 := by omega
  have hall := all_labels A hn hb hQ
  have exceptX (i : Fin n) (hne : i≠x) : i∈B := by
    have part := Finset.mem_union.mp (show i∈Q ∪ positiveOwners d by rw [hall]; exact Finset.mem_univ _)
    rcases part with h|h
    · apply Finset.mem_union.mpr; left
      by_contra hS
      exact hne (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨h,hS⟩))
    · exact Finset.mem_union.mpr (Or.inr h)
  have xlow : q*length (d x)≤49/100 := by
    have hh := mul_le_mul_of_nonneg_left J.eccentricity qp.le
    dsimp [q,DiskCovering.N29.Lower.Classification.EightPrice.q] at hh qr ⊢
    linarith
  let Z (i : B) := vsmul q (d i.val)
  have normZ (i : B) : length (Z i)=DiskCovering.N29.Lower.Classification.EightPrice.radial d i.val := length_vsmul_nonneg _ _ qp.le
  have posZ (i : B) : 0<length (Z i) := by
    rw [normZ,DiskCovering.N29.Lower.Classification.EightPrice.radial]
    apply mul_pos qp
    rcases Finset.mem_union.mp i.property with hi|hi
    · have hh := shell_lower D L.covering W hi
      have h := hu.trans_lt (show (Root.cap:ℝ)<2/9 by norm_num [Root.cap])
      linarith
    · have hh := DiskCovering.N29.Lower.Classification.NineDisk.far L.covering.1 i.val (W.positive_touch hi)
      have h := hu.trans_lt (show (Root.cap:ℝ)<1 by norm_num [Root.cap])
      linarith
  have one (k : Fin 4) : Real.pi ≤ ∑ i : B,beta (obs k) (DiskCovering.N29.Lower.Classification.EightPrice.radial d i.val) := by
    let R : ℝ := obs k
    have Rlo : 149/100<R := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_lt.mpr (observations.1 k).1 : ((149/100 : ℚ) : ℝ) < R)
    have Rhi : R≤q := Rat.cast_le.mpr (observations.1 k).2.1
    have hw := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths Z R 1 (by linarith) posZ (by
      intro p hp
      let y := vsmul (1/q) p
      have hy : inUnitDisk y := by
        apply (unitDisk_iff _).mpr
        change sqNorm (vsmul _ p)≤1
        rw [sqNorm_scale,hp,←mul_pow,one_div_mul_eq_div]
        exact (pow_le_pow_left₀ (div_nonneg (by linarith) qp.le) ((div_le_one qp).mpr Rhi) 2).trans (by norm_num)
      obtain ⟨i,hd⟩ := L.covering.2 y hy
      have back : vsmul q y=p := by ext <;> dsimp [y,vsmul] <;> field_simp [qp.ne']
      have dist : sqDist p (vsmul q (d i))≤1 := by
        rw [←back,sqDist_vsmul]
        have hh := (mul_le_mul_of_nonneg_left hd (sq_nonneg q))
        nlinarith only [hh,pow_le_pow_left₀ (mul_nonneg qp.le L.covering.1) qr 2]
      have hne : i≠x := by
        rintro rfl
        have hp' : length p=R := by nlinarith [length_sq p,length_nonneg p]
        have h := length_vsub_triangle p (vsmul q (d i)) (0,0)
        rw [length_vsub_zero,length_vsub_zero,length_vsmul_nonneg _ _ qp.le,hp'] at h
        have hh := length_le_radius_of_sqDist_le (show (0:ℝ)≤1 by norm_num) (by simpa using dist : sqDist p (vsmul q (d i))≤(1:ℝ)^2)
        linarith
      exact ⟨⟨i,exceptX i hne⟩,by simpa [Z] using dist⟩)
    simpa only [R,one_mul,Finset.sum_mul,beta,normZ] using mul_le_mul_of_nonneg_right hw Real.pi_pos.le
  have summ := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => mul_le_mul_of_nonneg_left (one k)
    (show 0≤(weight k:ℝ) by exact_mod_cast (observations.1 k).2.2.le))
  have unity : ∑ k,(weight k:ℝ)=1 := by exact_mod_cast observations.2
  simp only [←Finset.sum_mul,unity,one_mul,Finset.mul_sum] at summ
  rw [Finset.sum_comm] at summ
  let charge (i : Fin n) := mass (DiskCovering.N29.Lower.Classification.EightPrice.radial d i)
  change Real.pi ≤ ∑ i : B, charge i.val at summ
  rw [Finset.sum_coe_sort] at summ
  have disj : Disjoint S O := Finset.disjoint_left.mpr (fun i hi => Finset.disjoint_left.mp A.nonowners (Finset.mem_filter.mp hi).1)
  simpa only [B, Finset.sum_union disj, S, O, charge] using summ

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
