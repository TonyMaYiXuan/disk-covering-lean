module

public import DiskCovering.N29.Lower.B15.Rim

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenRim
open DiskCovering.N29.Lower.Classification (Autonomous DiagramLabels Rim block_shell_labels diskEdges ownerShell positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary Geometry.Rod.TwoLayerBoundaryCount
open Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N29.Lower.Classification.ShellCone
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {e : Fin n → Point} {Q : Finset (Fin n)} {ρ : ℝ}

def count (P : Circuit e Q) (o : ↥(unitBoundaryCells e)) : ℕ :=
  (Finset.univ.filter (fun i => P.owner i=o)).card

private theorem outer_rods (h : NormalizedCover e ρ) (P : Circuit e Q) (i : Fin P.C.length) :
    let w := (P.face i).witness
    sqDist (e (P.C.vertex i)) w ≤ ρ^2 ∧
      sqDist (e (P.C.vertex (finRotate P.C.length i))) w ≤ ρ^2 ∧
      sqDist w (e (P.owner i).val) ≤ ρ^2 := by
  let f := P.face i
  have H (j) (hj : j ∈ f.val) := cell_distance_le h.covering (f.witness_mem h.no_three_collinear j hj)
  have he : f.val = _ := P.vertices i
  exact ⟨by rw [sqDist_swap]; exact H _ (by rw [he]; simp),
    by rw [sqDist_swap]; exact H _ (by rw [he]; simp),H _ (by rw [he]; simp)⟩

private theorem carrier (h : NormalizedCover e ρ) (hρ : ρ < 1/4) (P : Circuit e Q)
    {ι : Type*} [Fintype ι] (o : Fin P.C.length → ι) (c : ι → Point) (R : ι → ℝ)
    (hR : ∀ a, 0 ≤ R a) (hfar : ∀ a,R a < length (c a))
    (paid : ∀ i,sqDist (e (P.C.vertex i)) (c (o i)) ≤ (R (o i))^2 ∧
      sqDist (e (P.C.vertex (finRotate P.C.length i))) (c (o i)) ≤ (R (o i))^2) :
    Real.pi ≤ ∑ j, Real.arcsin (R j / length (c j)) := by
  have hp := P.C.length_pos
  let ix := fun k : ℕ => (⟨k%P.C.length,Nat.mod_lt _ (by omega)⟩ : Fin P.C.length)
  have suc (k : ℕ) : ix (k+1) = finRotate P.C.length (ix k) := by
    apply Fin.ext
    change (k+1)%P.C.length = (finRotate P.C.length (ix k)).val
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    exact (Nat.mod_add_mod k P.C.length 1).symm
  let z := fun k : ℕ => e (P.C.vertex (ix k))
  have hz (k : ℕ) : 0 < length (z k) := by
    have hf := shell_far h.covering (Finset.mem_inter.mp (P.member (ix k))).2
    dsimp [z]; linarith
  have step (i : Fin P.C.length) : signedIncrement (z i.val) (z (i.val+1)) =
      signedIncrement (e (P.C.vertex i)) (e (P.C.vertex (finRotate P.C.length i))) := by
    simp [z,suc,ix,Nat.mod_eq_of_lt i.isLt]
  have sumEq : 2*Real.pi ≤ ∑ k ∈ Finset.range P.C.length,signedIncrement (z k) (z (k+1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [step] using P.turn
  have rods (k : ℕ) : sqDist (z k) (c (o (ix k))) ≤ (R (o (ix k)))^2 ∧
      sqDist (z (k+1)) (c (o (ix k))) ≤ (R (o (ix k)))^2 := by
    simpa only [z,suc] using paid (ix k)
  have short (k : ℕ) : signedIncrement (z k) (z (k+1)) < Real.pi := by
    have a := Geometry.Rod.AngularWitness.common_witness_angle (hR _) (hfar _) (rods k).1 (rods k).2
    have b := Real.arcsin_lt_pi_div_two.mpr
      ((div_lt_one (lt_of_le_of_lt (hR _) (hfar _))).mpr (hfar (o (ix k))))
    linarith [signedIncrement_le_angle (hz k) (hz (k+1))]
  have hh := Energy.SupportCapacity.PolygonRayCover.one_le_sum_widths z (fun k => o (ix k)) c R P.C.length
    (by omega) (fun k _ => hz k) sumEq (fun k _ => short k) hR hfar
    (fun k _ => (rods k).1) (fun k _ => (rods k).2)
  simp only [Geometry.CentralPatch.DiskRayCone.width,Geometry.CentralPatch.DiskRayCone.aperture,← Finset.sum_div] at hh
  simpa using (le_div_iff₀ Real.pi_pos).mp hh

/-- Every distinct chosen support disk pays only once, even when it
supports several of the edges of this same positive circuit. -/
private theorem price (h : NormalizedCover e ρ) (hsmall : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ ≤ 1)
    (P : Circuit e Q) :
    Real.pi ≤ ∑ o : ↥(unitBoundaryCells e),
      min ((count P o:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (scaled e o.val)) (DiskCovering.N29.Lower.Classification.ShellPrice.k (scaled e o.val)) := by
  classical
  let O := ↥(unitBoundaryCells e)
  let T := fun o : O => scaled e o.val
  let S := P.owner
  let W := fun i => (P.face i).witness
  let useEdge (o : O) := (count P o:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (T o) ≤ DiskCovering.N29.Lower.Classification.ShellPrice.k (T o)
  let K := O ⊕ Fin P.C.length
  let pay (i : Fin P.C.length) : K := if useEdge (S i) then .inr i else .inl (S i)
  let centers : K → Point := Sum.elim (fun o => e o.val) W
  let radii : K → ℝ := Sum.elim (fun o => if useEdge o then 0 else 2*ρ)
    (fun i => if useEdge (S i) then ρ else 0)
  have hσ := h.covering.1
  have hquarter : ρ < 1/4 := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at hsmall; linarith
  have host (o : O) : 1-ρ ≤ length (e o.val) := boundary_center_far h.covering o.property
  have distw (i : Fin P.C.length) : length (vsub (W i) (e (S i).val)) ≤ ρ :=
    length_le_radius_of_sqDist_le hσ (outer_rods h P i).2.2
  have radw (i : Fin P.C.length) : length (e (S i).val)-ρ ≤ length (W i) := by
    have ht := length_vsub_triangle (e (S i).val) (W i) (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (e (S i).val) (W i)] at ht
    linarith [distw i]
  have hf (j : K) : radii j < length (centers j) := by
    cases j with
    | inl o => dsimp [radii,centers]; split <;> linarith [host o]
    | inr i => dsimp [radii,centers]; split <;> linarith [radw i,host (S i)]
  have merge (i : Fin P.C.length) (u : Point) (hu : sqDist u (W i) ≤ ρ^2) :
      sqDist u (e (S i).val) ≤ (2*ρ)^2 := by
    have ht := length_vsub_triangle u (W i) (e (S i).val)
    have hh : length (vsub u (e (S i).val)) ≤ 2*ρ := by linarith [distw i,length_le_radius_of_sqDist_le hσ hu]
    unfold sqDist
    simpa only [length_sq,sqNorm,vsub] using pow_le_pow_left₀ (length_nonneg _) hh 2
  have H := carrier h hquarter P pay centers radii (by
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
  have hsmall' (i : Fin P.C.length) : Real.arcsin (ρ/length (W i)) ≤ DiskCovering.N29.Lower.Classification.ShellPrice.h (T (S i)) := by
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
  have hsingle : (∑ i : Fin P.C.length,Real.arcsin (radii (.inr i)/length (centers (.inr i)))) ≤ ∑ i,small (S i) := by
    apply Finset.sum_le_sum; intro i _
    by_cases hz : useEdge (S i) <;> simp [radii,centers,small,hz,hsmall']
  rw [Fintype.sum_sum_type] at H
  apply (H.trans (add_le_add hbig hsingle)).trans
  rw [sum_fibers S small,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro o _
  have hcount (D : DecidablePred (fun i => S i = o)) :
      ((@Finset.filter _ (fun i => S i = o) D Finset.univ).card : ℝ) = (count P o : ℝ) := by
    unfold count
    apply congrArg (fun s : Finset (Fin P.C.length) => (s.card : ℝ))
    ext i
    simp only [Finset.mem_filter, S]
  simp only [hcount]
  by_cases hz : useEdge o
  · simp [big,small,hz,min_eq_left (show _ ≤ _ from hz),T]
  · simp [big,small,hz,min_eq_right (le_of_not_ge hz),T]

private theorem count_of_price [NeZero n] (h : NormalizedCover e ρ) (P : Circuit e Q)
    (small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ ≤ 1) {B M : ℕ} (hB : (unitBoundaryCells e).card ≤ B)
    (T : DiskCovering.N29.Lower.Classification.ShellPrice.Tree) {p c : ℚ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (check : T.check p c M (DiskCovering.N29.Lower.Classification.ShellPrice.q-1) DiskCovering.N29.Lower.Classification.ShellPrice.q = true)
    (margin : (M:ℝ)*c+(p:ℝ)*B*DiskCovering.N29.Lower.Classification.ShellPrice.angleCap < (1+p)*Real.pi) : M < P.C.length := by
  by_contra! hsize
  let O := ↥(unitBoundaryCells e)
  let t := fun o : O => DiskCovering.N29.Lower.Classification.ShellCone.scaled e o.val
  let m := count P
  let cost := fun o : O => min ((m o:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (t o)) (DiskCovering.N29.Lower.Classification.ShellPrice.k (t o))
  have each (o : O) : cost o+(p:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.beta (t o) ≤
      (m o:ℝ)*c+(p:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.angleCap := by
    have hmult : m o ≤ P.C.length := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have hs := DiskCovering.N29.Lower.Classification.ShellCone.scaled_mem h small o
    exact (T.sound M hp (m o) (hmult.trans hsize) (by push_cast; exact hs) check).2
  have H := Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) => each o)
  have hm : (∑ o : O,(m o:ℝ))=P.C.length := by
    have hfibers := (sum_fibers P.owner (fun _ => (1 : ℝ))).symm
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hfibers
    refine (Finset.sum_congr rfl (fun o _ => ?_)).trans hfibers
    unfold m count
    apply congrArg (fun s : Finset (Fin P.C.length) => (s.card : ℝ))
    ext i
    simp only [Finset.mem_filter]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  have hcard : Fintype.card O = (unitBoundaryCells e).card := by
    change Fintype.card ↥(unitBoundaryCells e) = (unitBoundaryCells e).card
    simp
  rw [hcard] at H
  have l1 : Real.pi ≤ ∑ o,cost o := price h small P
  have l2 : Real.pi ≤ ∑ o : O,DiskCovering.N29.Lower.Classification.ShellPrice.beta (t o) := DiskCovering.N29.Lower.Classification.ShellCone.circle_budget h small
  have hp' : 0 ≤ (p:ℝ) := by exact_mod_cast hp
  have hc' : 0 ≤ (c:ℝ) := by exact_mod_cast hc
  have hpo : 0 ≤ (p:ℝ)*(DiskCovering.N29.Lower.Classification.ShellPrice.angleCap:ℝ) :=
    mul_nonneg hp' (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.angleCap])
  have hb' : ((unitBoundaryCells e).card:ℝ) ≤ B := by exact_mod_cast hB
  have hs' : (P.C.length:ℝ) ≤ M := by exact_mod_cast hsize
  linarith only [l1,mul_le_mul_of_nonneg_left l2 hp',H,margin,
    mul_le_mul_of_nonneg_right hb' hpo,mul_le_mul_of_nonneg_right hs' hc']

/-- In particular this also covers the four-attachment case. All retained
original labels lie in the graph shell even when the other rim components
have not been filled. -/
theorem shell_counts {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} {Q : Finset (Fin n)}
    (A : Autonomous d mark r K Q) (hu : r ≤ (Root.cap:ℝ)) :
    ((positiveOwners d).card ≤ 15 → 10 ≤ (ownerShell Q (positiveOwners d) (diskEdges K.1)).card) ∧
    ((positiveOwners d).card ≤ 18 → 9 ≤ (ownerShell Q (positiveOwners d) (diskEdges K.1)).card) := by
  let η := ((100/451:ℝ)-r)/2
  have hη : 0 < η := by dsimp [η]; linarith [hu.trans_lt (by norm_num [Root.cap] : (Root.cap:ℝ)<100/451)]
  obtain ⟨ε,_,he,hρ,e,C,v,ha,hF,_,_,hc,hQ⟩ := A.samples η hη
  subst Q
  let : NeZero n := ⟨by have := v.val.isLt; omega⟩
  have small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*(r+2*ε) ≤ 1 := by
    dsimp [η] at he; norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q]; linarith
  obtain ⟨P⟩ := circuit ha.normalized ha.privatePoints (by linarith) C v hc
  have hsub : Finset.univ.image P.C.vertex ⊆ originalBlock v ∩ shellSites e := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact P.member i
  have hlength := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ P.C.vertex_injective] at hlength
  simp only [Finset.card_univ,Fintype.card_fin] at hlength
  rw [block_shell_labels ha C (by linarith) hF v,← ha.boundary_labels]
  constructor
  · intro hB
    have H := count_of_price ha.normalized P small hB DiskCovering.N29.Lower.Classification.ShellPrice.tree15 (by norm_num)
      (by norm_num) DiskCovering.N29.Lower.Classification.ShellPrice.checked15 (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.angleCap]; linarith [Real.pi_gt_d2])
    omega
  · intro hB
    have H := count_of_price ha.normalized P small hB DiskCovering.N29.Lower.Classification.ShellPrice.tree18 (by norm_num)
      (by norm_num) DiskCovering.N29.Lower.Classification.ShellPrice.checked18 (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.angleCap]; linarith [Real.pi_gt_d2])
    omega

theorem fifteen_block {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} {Q : Finset (Fin n)}
    (A : Autonomous d mark r K Q) (hu : r ≤ (Root.cap:ℝ))
    (hb : (positiveOwners d).card ≤ 15) : 11 ≤ Q.card := by
  have := (shell_counts A hu).1 hb
  have := A.shell_lt
  omega

end
end DiskCovering.N29.Lower.B15.Classification.FifteenRim
