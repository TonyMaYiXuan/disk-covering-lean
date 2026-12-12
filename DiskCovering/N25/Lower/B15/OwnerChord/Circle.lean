module

public import DiskCovering.N25.Lower.B15.OwnerChord.Block000
public import DiskCovering.N25.Lower.Classification.BoundaryArcBounds

@[expose] public section

namespace DiskCovering.N25.Lower.B15.OwnerChord
open DiskCovering.Geometry.Basic (cross dot sqNorm)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N25.Lower.Classification
open scoped BigOperators
noncomputable section

private theorem rotate_add (a b : ℝ) (x : Point) : rotatePoint a (rotatePoint b x) = rotatePoint (a+b) x := by
  apply Prod.ext <;> simp only [rotatePoint,mul_add,Real.cos_add,Real.sin_add] <;> ring

theorem step_energy (x : Point) (h : sqNorm x=1) (d : ℝ) :
    cross x (rotatePoint d x)/2 + sqDist x (rotatePoint d x)/5 =
      Real.sin (2*Real.pi*d)/2 + 4/5*(Real.sin ((2*Real.pi*d)/2))^2 := by
  let a := 2*Real.pi*d
  have cs : Real.cos a^2+Real.sin a^2=1 := Real.cos_sq_add_sin_sq a
  have half : Real.cos a=1-2*(Real.sin (a/2))^2 := by
    have e := Real.cos_add (a/2) (a/2)
    rw [show a/2+a/2=a by ring] at e
    nlinarith only [e,Real.sin_sq_add_cos_sq (a/2)]
  have c : cross x (rotatePoint d x)=Real.sin a := by
    calc
      _ = Real.sin a*sqNorm x := by dsimp [a,cross,rotatePoint,sqNorm]; ring
      _ = _ := by rw [h,mul_one]
  have l : sqDist x (rotatePoint d x) = 2-2*Real.cos a := by
    calc
      _ = (1-2*Real.cos a + (Real.cos a^2+Real.sin a^2))*sqNorm x := by
        dsimp [sqDist,rotatePoint,sqNorm,a]; ring
      _ = _ := by rw [h,cs]; ring
  rw [c,l,half]
  dsimp only [a]
  ring

theorem winding_floor (z : I → Point) (g : I → ℝ) (unit : ∀ i, sqNorm (z i)=1)
    (move : ∀ i, z (i+1)=rotatePoint (g i) (z i))
    (gap : ∀ i, 0≤g i ∧ g i≤(DiskCovering.N25.Lower.Candidate.gapCap:ℝ)) (total : ∑ i,g i=1) :
    355/100 < ∑ i : I, (cross (z i) (z (i+1))/2 + sqDist (z i) (z (i+1))/5) := by
  let a := fun i => 2*Real.pi*g i
  have ht : ∑ i,a i=2*Real.pi := by simp only [a,←Finset.mul_sum,total,mul_one]
  have bounds (i : I) : 0≤a i ∧ a i≤121/250 := by
    have h := mul_le_mul_of_nonneg_left (gap i).2 (show 0≤2*Real.pi by positivity)
    dsimp only [a]; constructor
    · exact mul_nonneg (by positivity) (gap i).1
    · norm_num [DiskCovering.N25.Lower.Candidate.gapCap] at h
      linarith [Real.pi_lt_d20]
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset I))
    (fun i _ => Classification.B14Budget.arc_energy_lower (bounds i).1 (bounds i).2)
  have variance := Finset.sum_nonneg (s:=(Finset.univ : Finset I))
    (fun i _ => sq_nonneg (a i-2*Real.pi/15))
  have ident (i : I) : (a i-2*Real.pi/15)^2=(a i)^2-(4*Real.pi/15)*a i+(2*Real.pi/15)^2 := by ring
  simp_rw [ident] at variance
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,ht] at variance
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at variance
  simp only [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,ht] at sum
  have piLo : (314159/100000:ℝ)<Real.pi := by linarith [Real.pi_gt_d20]
  have sqLo := mul_self_le_mul_self (by norm_num : (0:ℝ)≤314159/100000) piLo.le
  have term (i : I) : cross (z i) (z (i+1))/2+sqDist (z i) (z (i+1))/5 =
      Real.sin (a i)/2 + 4/5*(Real.sin (a i/2))^2 := by rw [move]; exact step_energy _ (unit i) _
  simp_rw [term]
  simp only [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
  nlinarith only [variance,sum,piLo,sqLo]

private def fourIndices : Finset I := {0,1,2,3}

theorem four_phase (z : I → Point) (g : I → ℝ) (unit : ∀ i,sqNorm (z i)=1)
    (move : ∀ i,z (i+1)=rotatePoint (g i) (z i))
    (gap : ∀ i, 0≤g i ∧ g i≤(DiskCovering.N25.Lower.Candidate.gapCap:ℝ)) (total : ∑ i,g i=1)
    (hc : DiskCovering.Geometry.Circle.RationalArcSupport.check arc=true) (i : I) :
    (arc.offset:ℝ) ≤ (arc.normalX:ℝ)*dot (z i) (z (i+4)) + (arc.normalY:ℝ)*cross (z i) (z (i+4)) := by
  let p := fun j : I => g (i+j)
  let d := ∑ j ∈ fourIndices,p j
  have hi : fourIndices.card=4 := by decide
  have ho : (Finset.univ \ fourIndices).card=11 := by decide
  have shift : Function.Injective (fun j : I => i+j) := fun _ _ h => add_left_cancel h
  have sum : ∑ j,p j=1 :=
    (Equiv.sum_comp (Equiv.ofBijective (fun j : I => i+j) ⟨shift,Finite.surjective_of_injective shift⟩) g).trans total
  have bound (s : Finset I) : ∑ j ∈ s,p j ≤ (s.card:ℝ)*(DiskCovering.N25.Lower.Candidate.gapCap:ℝ) := by
    calc
      _ ≤ ∑ _j ∈ s,(DiskCovering.N25.Lower.Candidate.gapCap:ℝ) := Finset.sum_le_sum (fun _ _ => (gap _).2)
      _ = _ := by simp
  have part : (∑ j ∈ Finset.univ \ fourIndices,p j) = (∑ j,p j)-(∑ j ∈ fourIndices,p j) :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ fourIndices)
  have low := bound (Finset.univ \ fourIndices)
  have high := bound fourIndices
  rw [ho] at low
  rw [hi] at high
  rw [sum] at part
  have hPhysical : |d-(arc.midpoint:ℝ)|≤(arc.halfwidth:ℝ) := by
    change |(∑ j ∈ fourIndices,p j)-(arc.midpoint:ℝ)|≤(arc.halfwidth:ℝ)
    norm_num [arc,DiskCovering.N25.Lower.Candidate.gapCap] at low high ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have val : d=g i+g (i+1)+g (i+2)+g (i+3) := by
    dsimp only [d, p, fourIndices]
    have h0 : (0 : I) ∉ ({1, 2, 3} : Finset I) := by decide
    have h1 : (1 : I) ∉ ({2, 3} : Finset I) := by decide
    have h2 : (2 : I) ∉ ({3} : Finset I) := by decide
    rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    simp only [add_zero]
    abel
  have turn_after (n : Nat) :
      z (i + Fin.ofNat 15 n) = rotatePoint (∑ j ∈ Finset.range n, g (i + Fin.ofNat 15 j)) (z i) := by
    induction n with
    | zero => simp [Fin.ofNat, rotatePoint]
    | succ n ih =>
      have hs : Fin.ofNat 15 (n + 1) = Fin.ofNat 15 n + 1 :=
        Fin.ext (by simp [Fin.ofNat, Fin.val_add])
      rw [hs, ←add_assoc, move, ih, rotate_add, Finset.sum_range_succ]
      congr 1
      exact add_comm _ _
  have moved : z (i+4)=rotatePoint d (z i) := by
    have h := turn_after 4
    rw [val]
    simpa [Fin.ofNat, Finset.sum_range_succ, add_assoc] using h
  have dots : dot (z i) (z (i+4))=Real.cos (2*Real.pi*d) := by
    rw [moved]
    calc
      _ = Real.cos (2*Real.pi*d)*sqNorm (z i) := by dsimp [dot,rotatePoint,sqNorm]; ring
      _ = _ := by rw [unit,mul_one]
  have turns : cross (z i) (z (i+4))=Real.sin (2*Real.pi*d) := by
    rw [moved]
    calc
      _ = Real.sin (2*Real.pi*d)*sqNorm (z i) := by dsimp [cross,rotatePoint,sqNorm]; ring
      _ = _ := by rw [unit,mul_one]
  rw [dots,turns]
  exact DiskCovering.Geometry.Circle.RationalArcSupport.sound arc hc d hPhysical

end
end DiskCovering.N25.Lower.B15.OwnerChord
