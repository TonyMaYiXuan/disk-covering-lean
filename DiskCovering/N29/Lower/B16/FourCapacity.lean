module

public import DiskCovering.N29.Lower.B16.FourDeep
public import DiskCovering.N29.Lower.Classification.OriginalScaledTariff

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenCore
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow FaceSet Orientation PhysicalDiagram Rim ShellPatch cover_radius_pos diskEdges onBlock ownerShell positiveOwners tripleArea)
open Geometry.Basic (cross)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.FivePrice DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)}

private theorem four_pay (F : FaceSet n) (z : Fin n) (a θ : Finset (Fin n)→ℝ)
    (total : F.card=15) (degree : (F.filter (fun f => z∈f)).card=4)
    (turn : ∑ f∈F.filter (fun f => z∈f),θ f=2*Real.pi)
    (each : ∀ f∈F,a f≤(faceCap:ℝ)) (star : ∀ f∈F,z∈f → a f+(rate:ℝ)*θ f≤(single:ℝ)) :
    ∑ f∈F,a f≤15*(faceCap:ℝ)-1/3 := by
  let G := F.filter (fun f => z∈f)
  have sub : G⊆F := Finset.filter_subset _ _
  have count : (F \ G).card=11 := by rw [Finset.card_sdiff_of_subset sub,total,degree]
  have bound := Finset.sum_le_sum (s:=G) (fun f hf => star f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)
  change (∑ f ∈ G, (a f + (rate:ℝ) * θ f)) ≤ (∑ _f ∈ G, (single:ℝ)) at bound
  change G.card=4 at degree
  change ∑ f∈G,θ f=2*Real.pi at turn
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,turn,Finset.sum_const,degree,nsmul_eq_mul,Nat.cast_ofNat] at bound
  have out := Finset.sum_le_sum (s:=F \ G) (fun f hf => each f (Finset.mem_sdiff.mp hf).1)
  simp only [Finset.sum_const,count,nsmul_eq_mul,Nat.cast_ofNat] at out
  have eq := Finset.sum_sdiff (f:=a) sub
  norm_num [single,faceCap,rate] at bound out ⊢
  linarith only [bound,out,eq,Real.pi_gt_d6]

/-- Both independently priced signed areas are measured on this same diagram.
The normalization uses the competitor's actual positive radius. -/
theorem original_caps (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n≤29) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (q : Q.card=13) (k : P.size=9) {v o : Fin 9→Fin n} {α : Lifts 9}
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v α) (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (stokes : DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    (∑ i,cross (d (v i)) (d (v (finRotate 9 i))))/2≤(15*(faceCap:ℝ)-1/3)*r^2 ∧
    (∑ ij∈D.labels.2,cross (d ij.1) (d ij.2)/2)≤(40*(faceCap:ℝ)-1/3)*r^2 := by
  let F := onBlock D.labels.1 Q
  let a := DiskCovering.N29.Lower.Classification.OriginalScaled.value r⁻¹ T d
  have rp := cover_radius_pos M.covering
  have sp := inv_pos.mpr rp
  have unit : r⁻¹*r≤1 := (inv_mul_cancel₀ rp.ne').le
  have each (f) (hf : f∈D.labels.1) : a f≤(faceCap:ℝ) := DiskCovering.N29.Lower.Classification.OriginalScaled.cap sp unit M T hf
  have capF (f) (hf : f∈F) := each f (Finset.mem_filter.mp hf).1
  have count := P.face_count
  have ct : F.card=15 := by dsimp [F];omega
  obtain ⟨z,hz,small⟩ := low A P B q k L
  let θ := fun f => DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z
  obtain ⟨_,degrees,turn⟩ := B.star z hz
  have core : (∑ f∈F,a f)≤15*(faceCap:ℝ)-1/3 := by
    rcases small with four|five
    · exact four_pay F z a θ ct (degrees.trans four) turn capF (fun f hf zm =>
        DiskCovering.N29.Lower.Classification.OriginalScaled.at_vertex sp unit M T pos (Finset.mem_filter.mp hf).1 zm)
    · obtain ⟨J⟩ := DiskCovering.N29.Lower.B16.Classification.FiveLink.original_patch M A W hu (by omega) B L G inc hz five
      have bill := DiskCovering.N29.Lower.B16.Classification.FiveLink.seven_pay (k:=8) J ct a θ (faceCap:ℝ) capF
        (fun i => DiskCovering.N29.Lower.Classification.OriginalScaled.at_vertex sp unit M T pos (J.order.face i) (Finset.mem_insert_self _ _))
        (DiskCovering.N29.Lower.Classification.OriginalScaled.across sp unit M T pos J.order J.first J.left_face)
        (DiskCovering.N29.Lower.Classification.OriginalScaled.across sp unit M T pos J.order J.second J.right_face)
        (degrees.trans five) turn
      norm_num [single,pair,faceCap,rate] at bill ⊢
      linarith only [bill,Real.pi_gt_d6]
  have full := D.incidences.face_count
  have sub : F⊆D.labels.1 := Finset.filter_subset _ _
  have rest : (D.labels.1 \ F).card≤25 := by rw [Finset.card_sdiff_of_subset sub,ct];omega
  have un := Finset.sum_le_sum (s:=D.labels.1 \ F) (fun f hf => each f (Finset.mem_sdiff.mp hf).1)
  have lim : ((D.labels.1 \ F).card:ℝ)≤25 := by exact_mod_cast rest
  simp only [Finset.sum_const,nsmul_eq_mul] at un
  have fullCost : (∑ f∈D.labels.1,a f)≤40*(faceCap:ℝ)-1/3 := by
    have div := Finset.sum_sdiff (f:=a) sub
    linarith only [div,core,un,mul_le_mul_of_nonneg_right lim (show (0:ℝ)≤faceCap by norm_num [faceCap])]
  have unscale (S : FaceSet n) {x : ℝ} (h : (∑ f∈S,a f)≤x) : (∑ f∈S,raw T d f)≤x*r^2 := by
    change (∑ f∈S,r⁻¹^2*raw T d f)≤x at h
    rw [←Finset.mul_sum,inv_pow] at h
    have m := mul_le_mul_of_nonneg_right h (sq_nonneg r)
    rwa [mul_comm ((r^2)⁻¹) _,mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 rp.ne'),mul_one] at m
  have physical : (∑ i,cross (d (v i)) (d (v (finRotate 9 i))))/2=∑ f∈F,raw T d f := by
    unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at stokes
    rw [stokes,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f hf
    have fm := (Finset.mem_filter.mp hf).1
    rw [DiskCovering.N29.Lower.Classification.BlockStokes.mass,dite_eq_left fm,abs_of_pos (pos ⟨f,fm⟩),raw,dite_eq_left fm]
  exact ⟨physical.trans_le (unscale F core),(raw_stokes T d).symm.trans_le (unscale _ fullCost)⟩

end
end DiskCovering.N29.Lower.B16.Classification.SixteenCore
