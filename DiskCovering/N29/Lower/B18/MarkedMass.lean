module

public import DiskCovering.N29.Lower.B18.MarkedRadial
public import DiskCovering.N29.Lower.B18.Mass

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell shell_lower)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_scale unitDisk_iff vadd vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg)
open K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCapTree Geometry.Circle.HarmonicCircleMass
open scoped BigOperators Classical
noncomputable section

def coveredMass {n : ℕ} (d : Fin n→Point) (r : ℝ) (S N : Finset (Fin n)) (x : Fin n) : Prop :=
  let Z := unitCenter d r
  length (Z x)≤49/100 ∧
  (∀ R : ℝ,149/100<R → R≤1/r → Real.pi≤∑ i∈S,beta R (length (Z i))) ∧
  (∀ R : ℝ,149/100<R → R≤451/100 → Real.pi≤∑ i∈S,beta R (shellRadius r (d i))) ∧
  (∀ b c : ℝ,0<c → 0≤densityMinimum b c (49/100) →
      Real.pi≤∑ i∈N,capMass b c (length (Z i)) (length (vsub (Z i) (Z x))) (sqNorm (Z x)))

private theorem shifted_width {R t e : ℝ} (pR : 0<R) (pt : 0<t) (pe : 0≤e) :
    beta (R+e) (t+e)≤beta R t := by
  by_cases h : (R-t)^2≤1
  · exact DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.shift_angle pR pt pe h
  have arg : 1≤((t+e)^2+(R+e)^2-1)/(2*(t+e)*(R+e)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [lt_of_not_ge h]
  unfold beta Geometry.Circle.CircleDiskCapacity.width
  simp only [one_pow]
  rw [Real.arccos_of_one_le arg,zero_div,zero_mul]
  exact mul_nonneg (div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le) Real.pi_pos.le

/-- All admissible original and offset test circles and every nonnegative
quadratic harmonic density on the moving circle use these same labels. -/
theorem original_mass {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {x : Fin n}
    (A : Autonomous d mark r D.labels Q) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (full : Q ∪ positiveOwners d=Finset.univ)
    (deep : Q \ shell Q (positiveOwners d) D.labels.1={x})
    (sub : neighbors D.labels.1 x⊆shell Q (positiveOwners d) D.labels.1) :
    coveredMass d r (shell Q (positiveOwners d) D.labels.1 ∪ positiveOwners d) (neighbors D.labels.1 x) x := by
  let S := shell Q (positiveOwners d) D.labels.1
  let B := S ∪ positiveOwners d
  let N := neighbors D.labels.1 x
  let Z := unitCenter d r
  let X := Z x
  let e := 1/r-(451/100:ℝ)
  have hr := cover_radius_pos L.covering
  have he : 0≤e := sub_nonneg.mpr (physical_scale hr hu).le
  have hxQ : x∈Q := (Finset.mem_sdiff.mp (show x∈Q \ S by rw [deep]; simp)).1
  have except (i : Fin n) (h : i≠x) : i∈B := by
    rcases Finset.mem_union.mp (show i∈Q ∪ positiveOwners d by rw [full]; exact Finset.mem_univ _) with hQ|hO
    · apply Finset.mem_union_left
      by_contra bad
      exact h (Finset.mem_singleton.mp (deep ▸ Finset.mem_sdiff.mpr ⟨hQ,bad⟩))
    · exact Finset.mem_union_right _ hO
  have far (i : Fin n) (h : i∈B) : 1-3*r≤length (d i) := by
    rcases Finset.mem_union.mp h with hS|hO
    · exact shell_lower D L.covering W hS
    · linarith only [DiskCovering.N29.Lower.Classification.NineDisk.far hr.le i (W.positive_touch hO),hr]
  have J := original_one_deep (j:=x) L.covering hu (fun i hi => Or.inr (far i (except i hi)))
  have hx : length X≤49/100 := J.e49 hr hu
  have normZ (i : Fin n) : length (Z i)=length (d i)/r := by
    rw [show Z i=vsmul (1/r) (d i) by rfl,length_vsmul_nonneg _ _ (by positivity),one_div_mul_eq_div]
  have normal (i) : length (Z i)=shellRadius r (d i)+e := by
    rw [normZ]; dsimp [shellRadius,e]; norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]
  have ht (i : Fin n) (hm : i∈B) : 151/100≤shellRadius r (d i) := by
    have lo := div_le_div_of_nonneg_right (far i hm) hr.le
    have eqn : (1-3*r)/r=1/r-3 := by field_simp [hr.ne']
    rw [eqn, one_div] at lo
    dsimp [shellRadius]; norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q, one_div]; linarith
  have raw {R : ℝ} (Rl : 149/100<R) (Ru : R≤1/r) :
      Real.pi≤∑ i∈B,beta R (length (Z i)) := by
    have hw := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (fun i : B => Z i.val) R 1 (by linarith)
      (fun i => by rw [normal]; linarith [ht i.val i.property]) (by
        intro p hp
        have rR : r*R≤1 := by simpa [mul_comm] using (le_div_iff₀ hr).mp Ru
        have inp : inUnitDisk (vsmul r p) := by
          apply (unitDisk_iff _).mpr
          rw [sqNorm_scale,hp,←mul_pow]
          exact (pow_le_pow_left₀ (mul_nonneg hr.le (by linarith)) rR 2).trans (by norm_num)
        obtain ⟨i,hi⟩ := L.covering.2 _ inp
        have near : sqDist p (Z i)≤1 := by
          rw [show Z i=unitCenter d r i by rfl,unit_dist _ hr,div_le_iff₀ (sq_pos_of_pos hr),one_mul]
          exact hi
        have ne : i≠x := by
          rintro rfl
          have norm : length p=R := by nlinarith [length_sq p,length_nonneg p]
          have tr := length_vsub_triangle p X (0,0)
          rw [length_vsub_zero,length_vsub_zero,norm] at tr
          linarith only [hx,Rl,tr,length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤1)
            (by simpa only [one_pow] using near : sqDist p X≤(1:ℝ)^2)]
        exact ⟨⟨i,except i ne⟩,by simpa only [one_pow] using near⟩)
    have h := mul_le_mul_of_nonneg_right hw Real.pi_pos.le
    simp only [one_mul, Finset.sum_mul] at h
    rw [← Finset.sum_coe_sort]
    exact h
  refine ⟨hx,fun _ h1 h2 => raw h1 h2,?_,?_⟩
  · intro R lo hi
    apply (raw (R:=R+e) (by linarith) (by dsimp [e]; linarith)).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [normal]
    exact shifted_width (by linarith) (by linarith [ht i hi]) he
  · intro b c cp good
    have phys := moving_budget_of_density (fun j : N => Z j.val) X cp good hx (fun i => by
      have zz := normal i.val
      have hi := ht i.val (Finset.mem_union_left _ (sub i.property))
      have tr := length_vsub_triangle (Z i.val) X (0,0)
      rw [length_vsub_zero,length_vsub_zero] at tr
      linarith) (by
        intro u norm
        obtain ⟨i,hi,dist⟩ := neighbor_circle D hr (Finset.disjoint_left.mp A.nonowners hxQ) norm
        refine ⟨⟨i,hi⟩,?_⟩
        change sqDist (vadd X u) (unitCenter d r i)≤1
        rw [unit_dist _ hr,div_le_iff₀ (sq_pos_of_pos hr),one_mul]
        have back : vsmul r (vadd X u)=vadd (d x) (vsmul r u) := by
          ext <;> dsimp [X,Z,unitCenter,vadd,vsmul] <;> field_simp [hr.ne']
        rw [back]; exact dist)
    rw [← Finset.sum_coe_sort]
    exact phys

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
