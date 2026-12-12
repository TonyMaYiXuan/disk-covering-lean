module

public import DiskCovering.N29.Lower.B18.Mass
public import DiskCovering.N29.Lower.B18.Replay

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen
open DiskCovering.N29.Lower.Classification.Eighteen (mem_neighbors neighbors not_self shell shell_lower)
open DiskCovering.N29.Lower.Classification (Autonomous CountWindow PhysicalDiagram Rim ShellPatch cover_radius_pos positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm_scale unitDisk_iff vadd vsmul)
open Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

/-- A single compact certificate gate. The fixed parent intervals cover
every physical radius including the monotone tail, and the moving parent
rectangle covers every offset through the two convex endpoints. -/
def SixNeighborChecks : Prop :=
  fixedRun outerCap outerDomain 24=true ∧ fixedRun fixedCap fixedDomain 24=true ∧
    nearRun nearDomain distanceDomain 32=true

private theorem physical_exclusion {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (hc : covers n d r) (W : CountWindow d r)
    (hU : r≤(Root.cap:ℝ)) (O S : Finset (Fin n)) (j : Fin n)
    (hO : O=positiveOwners d) (hnO : O.card=18) (hnS : S.card=10) (hj : j∉O)
    (partition : ∀ k,k≠j → k∈O ∨ k∈S) (high : ∀ k∈S,1-3*r≤length (d k))
    (sub : neighbors D.labels.1 j ⊆ S) (checks : SixNeighborChecks) :
    7 ≤ (neighbors D.labels.1 j).card := by
  by_contra! low
  have hr := cover_radius_pos hc
  let N := neighbors D.labels.1 j
  let R := S \ N
  let Z := unitCenter d r
  let X := Z j
  have hA : OneDeep d r j := original_one_deep hc hU (fun k hne => by
    rcases partition k hne with ho|hs
    · exact Or.inl (W.positive_touch (hO ▸ ho))
    · exact Or.inr (high k hs))
  have hx : length X≤49/100 := hA.e49 hr hU
  have hmin (i) (hi : i∈S) : 151/100 ≤ length (Z i) := by
    have hb := high i hi
    have hs := physical_scale hr hU
    have ht : (451/100:ℝ)*r<1 := (lt_div_iff₀ hr).mp hs
    change _≤length (vsmul (1/r) (d i))
    rw [length_vsmul_nonneg _ _ (by positivity),one_div_mul_eq_div,le_div_iff₀ hr]
    linarith
  let A (i : N) := Z i.val
  let B (i : R) := Z i.val
  let V (i : O) := Z i.val
  apply exclude_low A B V X (by simpa [N] using (show (neighbors D.labels.1 j).card≤6 by omega))
    (by simp only [Fintype.card_coe]; have h := Finset.card_sdiff_add_card_eq_card sub
        dsimp [R,N]; omega) (by simpa using hnO) hx
    (fun i => hmin _ (sub i.property)) (fun i => hmin _ (Finset.mem_sdiff.mp i.property).1)
    (fun i => by
      have owner : i.val ∈ positiveOwners d := by rw [← hO]; exact i.property
      have h := unit_outer_min hr (W.positive_touch owner)
      dsimp [V,Z]; linarith [physical_scale hr hU])
  · intro u hu
    have nonowner : j ∉ positiveOwners d := by rw [← hO]; exact hj
    obtain ⟨i,hi,hd⟩ := neighbor_circle D hr nonowner hu
    refine ⟨⟨i,hi⟩,?_⟩
    change sqDist (vadd X u) (unitCenter d r i)≤1
    rw [unit_dist _ hr,div_le_iff₀ (sq_pos_of_pos hr),one_mul]
    have he : vsmul r (vadd X u)=vadd (d j) (vsmul r u) := by
      ext <;> dsimp [X,Z,unitCenter,vadd,vsmul] <;> field_simp [hr.ne']
    rw [he]; exact hd
  · intro k p hp
    let t : ℝ := testRadius k
    have ht₀ : 149/100<t := (test_radius_bounds k).1
    have ht₁ : t≤451/100 := (test_radius_bounds k).2
    have hnorm : length p=t := by nlinarith [length_sq p,length_nonneg p]
    have htarget : inUnitDisk (vsmul r p) := by
      apply (unitDisk_iff _).mpr
      have hrt := (le_div_iff₀ hr).mp (ht₁.trans (physical_scale hr hU).le)
      rw [sqNorm_scale,hp,← mul_pow]
      exact (pow_le_pow_left₀ (mul_nonneg hr.le (by change 0≤t; linarith))
        (show r*(testRadius k : ℝ)≤1 by linarith only [hrt,mul_comm r t]) 2).trans (by norm_num)
    obtain ⟨i,hd⟩ := hc.2 _ htarget
    have hd' : sqDist p (Z i)≤1 := by
      rw [show sqDist p (Z i)=sqDist (vsmul r p) (d i)/r^2 from unit_dist d hr i p,
        div_le_iff₀ (sq_pos_of_pos hr),one_mul]
      exact hd
    have hij : i≠j := by
      rintro rfl
      have htri := length_vsub_triangle p (Z i) (0,0)
      rw [length_vsub_zero,length_vsub_zero,hnorm] at htri
      have hlen := length_le_radius_of_sqDist_le (by norm_num : 0≤(1:ℝ))
        (show sqDist p (Z i)≤(1:ℝ)^2 by simpa using hd')
      change length (Z i)≤49/100 at hx
      linarith
    rcases partition i hij with ho|hs
    · exact ⟨Sum.inr (Sum.inr ⟨i,ho⟩),hd'⟩
    by_cases hi : i∈N
    · exact ⟨Sum.inl ⟨i,hi⟩,hd'⟩
    · exact ⟨Sum.inr (Sum.inl ⟨i,Finset.mem_sdiff.mpr ⟨hs,hi⟩⟩),hd'⟩
  · exact caps_of_replay checks.1 checks.2.1 checks.2.2

/-- Distinct original labels exhaust all 29 when the chosen block has
eleven vertices. No equality between tangential disks and owners is used. -/
theorem all_labels {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (hb : (positiveOwners d).card=18) (hQ : Q.card=11) :
    Q ∪ positiveOwners d = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint A.nonowners,Finset.card_univ,Fintype.card_fin,hb,hQ]
  omega

/-- For either a unique deep point, or a second high-radius deep point,
consume the actual neighbour labels, all forty true target circles and
their common translated circle. The ten high nonowners need not be the
topological shell in the two-deep case. -/
theorem deep_degree {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (hc : covers n d r) (W : CountWindow d r) (hU : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=18) (hQ : Q.card=11)
    {j : Fin n} (hjQ : j∈Q) (hdeep : j∉shell Q (positiveOwners d) D.labels.1)
    (hhigh : ∀ i∈Q,i≠j → 1-3*r≤length (d i))
    (checks : SixNeighborChecks) : 7≤(neighbors D.labels.1 j).card := by
  let O := positiveOwners d
  let S := Q.erase j
  have he := all_labels A hn hb hQ
  have split (i : Fin n) : i∈Q ∨ i∈O := Finset.mem_union.mp (show i∈Q ∪ positiveOwners d by rw [he]; exact Finset.mem_univ i)
  apply physical_exclusion D hc W hU O S j rfl hb (by simp [S,Finset.card_erase_of_mem hjQ,hQ])
    (Finset.disjoint_left.mp A.nonowners hjQ) (fun i hne => (split i).elim
      (fun hi => Or.inr (Finset.mem_erase.mpr ⟨hne,hi⟩)) Or.inl)
    (fun i hi => hhigh i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1) _ checks
  intro i hi
  have hne : i≠j := fun hij => not_self D.labels.1 j (hij ▸ hi)
  rcases split i with hiQ|hiO
  · exact Finset.mem_erase.mpr ⟨hne,hiQ⟩
  · exact (hdeep (Finset.mem_filter.mpr ⟨hjQ,i,hiO,mem_neighbors.mp hi⟩)).elim

theorem ten_shell_degree {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (hc : covers n d r) (W : CountWindow d r) (hU : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=18)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=10)
    (checks : SixNeighborChecks) :
    ∃ j,Q \ shell Q (positiveOwners d) D.labels.1 = {j} ∧ 7≤(neighbors D.labels.1 j).card := by
  let S := shell Q (positiveOwners d) D.labels.1
  have hS : S.card=10 := P.size_eq.symm.trans hs
  have hq := A.shell_lt
  have hbudget := A.attachment_budget.1
  change S.card<Q.card at hq
  have hQ : Q.card=11 := by omega
  have hsub : S⊆Q := Finset.filter_subset _ _
  have hdiff := Finset.card_sdiff_add_card_eq_card hsub
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show (Q \ S).card=1 by omega)
  have inj : j ∈ Q \ S := by rw [hj]; exact Finset.mem_singleton_self j
  obtain ⟨hjQ,hjS⟩ := Finset.mem_sdiff.mp inj
  refine ⟨j,hj,deep_degree A hc W hU hn hb hQ hjQ hjS ?_ checks⟩
  intro i hi hne
  apply shell_lower D hc W
  by_contra hnot
  have he := Finset.mem_sdiff.mpr ⟨hi,hnot⟩
  exact hne (Finset.mem_singleton.mp (hj ▸ he))

/-- Explicit two-deep application. The high deep point remains the original
deep vertex and is never supplied an outside shell supporter. -/
theorem nine_shell_high_degree {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (hc : covers n d r) (W : CountWindow d r) (hU : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=18) (hQ : Q.card=11)
    {j k : Fin n} (hjQ : j∈Q) (hjS : j∉shell Q (positiveOwners d) D.labels.1)
    (hpair : Q \ shell Q (positiveOwners d) D.labels.1 = {j,k})
    (hk : 1-3*r≤length (d k)) (checks : SixNeighborChecks) :
    7≤(neighbors D.labels.1 j).card := by
  apply deep_degree A hc W hU hn hb hQ hjQ hjS _ checks
  intro i hi hne
  by_cases hs : i∈shell Q (positiveOwners d) D.labels.1
  · exact shell_lower D hc W hs
  · have hh := Finset.mem_sdiff.mpr ⟨hi,hs⟩
    rw [hpair] at hh
    have hik : i=k := by simpa [hne] using hh
    simpa [hik] using hk

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen
