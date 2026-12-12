module

public import DiskCovering.N24.Lower.B15.Stride.Polar
public import DiskCovering.N24.Lower.B15.Stride.ActualCell

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.MeanPrice
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Stride.Cells DiskCovering.N24.Lower.B15.Stride.Polar DiskCovering.N24.Lower.B15.Rings
open scoped BigOperators
noncomputable section

private theorem subtract {k d : ℕ} (x : Fin k→ℝ) (f g : (Fin d→Fin k)→ℝ) :
    average x (fun b=>f b-g b)=average x f-average x g := by
  simp only [average,mul_sub,Finset.sum_sub_distrib]

private theorem add {k d : ℕ} (x : Fin k→ℝ) (f g : (Fin d→Fin k)→ℝ) :
    average x (fun b=>f b+g b)=average x f+average x g := by
  simp only [average,mul_add,Finset.sum_add_distrib]

private theorem strict {k d : ℕ} (x : Fin k→ℝ) (nn : ∀ i,0≤x i) (hs : ∑ i,x i=1)
    (f : (Fin d→Fin k)→ℝ) (gt : ∀ b,1<f b) : 1<average x f := by
  have weights : (∑ b : Fin d→Fin k,probability x b)=1 := by
    simpa only [average,mul_one] using constant (d:=d) x hs 1
  have nonneg (b : Fin d→Fin k) : 0≤probability x b := Finset.prod_nonneg (fun j _=>nn _)
  have pos : ∃ b : Fin d→Fin k,0<probability x b := by
    by_contra! vanishes
    have z:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin d→Fin k)))=>vanishes i)
    simp only [Finset.sum_const_zero,weights] at z
    norm_num at z
  obtain ⟨b,bp⟩:=pos
  rw [←constant (d:=d) x hs (1:ℝ)]
  unfold average
  apply Finset.sum_lt_sum
  · intro t _;exact mul_le_mul_of_nonneg_left (gt t).le (nonneg _)
  · exact ⟨b,Finset.mem_univ _,mul_lt_mul_of_pos_left (gt b) bp⟩

private theorem dual {k : ℕ} (G need : ℝ) (q s g extra : Fin k→ℝ) (hg : 0≤G) (hq : ∀ i,0≤q i)
    (mass : need≤∑ i,s i)
    (localFee : ∀ i,g i≤(s i+s (finRotate k i))/2+extra i) :
    G*need+(∑ i,q i*(g i-extra i))≤
      ∑ i,(G+(q ((finRotate k).symm i)+q i)/2)*s i := by
  have step := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
    mul_le_mul_of_nonneg_left (show g i-extra i≤(s i+s (finRotate k i))/2 by linarith only [localFee i]) (hq i))
  have cyclic : (∑ i,q ((finRotate k).symm i)*s i)=∑ i,q i*s (finRotate k i) := by
    simpa only [Equiv.symm_apply_apply] using (Equiv.sum_comp (finRotate k) (fun j=>q ((finRotate k).symm j)*s j)).symm
  have eq : (∑ i,(G+(q ((finRotate k).symm i)+q i)/2)*s i)=G*(∑ i,s i)+(∑ i,q i*(s i+s (finRotate k i))/2) := by
    simp_rw [show ∀ i,(G+(q ((finRotate k).symm i)+q i)/2)*s i=G*s i+(q ((finRotate k).symm i)*s i+q i*s i)/2 by intro;ring,
      show ∀ i,q i*(s i+s (finRotate k i))/2=(q i*s i+q i*s (finRotate k i))/2 by intro;ring]
    simp only [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,cyclic];ring
  rw [eq]
  exact add_le_add (mul_le_mul_of_nonneg_left mass hg) (by simpa only [mul_div_assoc] using step)

def w (c : Cell) (p : Pair) : ℝ := (stiffness (cellModel c) p:ℝ)/DiskCovering.N24.Lower.B15.Circle.massScale
def first (c : Cell) (p : Pair) := pairIndex c (ends (cellModel c) p).1
def last (c : Cell) (p : Pair) := pairIndex c (ends (cellModel c) p).2

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : DiskCovering.N24.Lower.B14.CentralGeometry D} {H : ActualLayer D C}
variable {hb : D.B=15} {a : DiskCovering.N24.Lower.B15.Circle.Action} {L : Circle.CoreLabels.Labels D C} {g : DiskCovering.N24.Lower.B15.Circle.Core} {c : Cell}

/-- Integrate all sample inequalities with the same barycentric coordinates,
then charge each two-ended price once to each true incident guard. -/
theorem excludes (F : Frame D C H hb a L g c) {d : ℕ}
    (x : Fin (m c)→ℝ) (nn : ∀ i,0≤x i) (hs : ∑ i,x i=1)
    (co : (Fin d→Fin (m c))→Pair→ℝ) (gap : (Fin d→Fin (m c))→Fin (m c)→ℝ)
    (G : ℝ) (q : Fin (m c)→ℝ) (hg : 0≤G) (hq : ∀ i,0≤q i)
    (angle : ∀ p,Real.cos (2*Real.pi*(F.phase (last c p).val-F.phase (first c p).val))≤
      average x (fun b=>co b p)) (fees : ∀ i,average x (fun b=>gap b i)=F.gap i)
    (cert : ∀ b,1<
       (∑ p,w c p*(F.r (first c p)^2+F.r (last c p)^2-2*(F.r (first c p)*F.r (last c p))*co b p))-
       (∑ i,(G+(q ((finRotate (m c)).symm i)+q i)/2)*F.s i)+
       (G*(1-(15-(m c:ℝ))*Rings.StrideGeometry.arcMax)+
         ∑ i,q i*(gap b i-((steps c i.val-1:ℕ):ℝ)*Rings.StrideGeometry.arcMax))) : False := by
  let E (b : Fin d→Fin (m c)):=∑ p,w c p*(F.r (first c p)^2+F.r (last c p)^2-
    2*(F.r (first c p)*F.r (last c p))*co b p)
  let extra (i : Fin (m c)):=((steps c i.val-1:ℕ):ℝ)*Rings.StrideGeometry.arcMax
  let charge:=∑ i,(G+(q ((finRotate (m c)).symm i)+q i)/2)*F.s i
  let need:=(1-(15-(m c:ℝ))*Rings.StrideGeometry.arcMax)
  have weighted : (∑ p,w c p*sqDist (F.pin (first c p)) (F.pin (last c p)))≤1 := by
    have eq : (∑ p,w c p*sqDist (F.pin (first c p)) (F.pin (last c p)))=
        (∑ p,(stiffness (cellModel c) p:ℝ)*sqDist (F.pin (first c p)) (F.pin (last c p)))/DiskCovering.N24.Lower.B15.Circle.massScale := by
      rw [Finset.sum_div];apply Finset.sum_congr rfl;intro p _;dsimp [w];ring
    rw [eq]
    apply (div_le_one (by norm_num [DiskCovering.N24.Lower.B15.Circle.massScale] : (0:ℝ)<DiskCovering.N24.Lower.B15.Circle.massScale)).mpr
    exact F.energy
  have paid : average x E≤1 := by
    unfold E
    rw [sum_average]
    apply (Finset.sum_le_sum (g:=fun p=>w c p*sqDist (F.pin (first c p)) (F.pin (last c p))) ?_).trans weighted
    intro p _
    rw [scale,subtract,constant _ hs,scale,F.chord]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [w];positivity)
    have A : 0 ≤ F.r (first c p) := (by norm_num : (0 : ℝ) ≤ 3).trans (F.radius_bounds (first c p)).1
    have B : 0 ≤ F.r (last c p) := (by norm_num : (0 : ℝ) ≤ 3).trans (F.radius_bounds (last c p)).1
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (angle p) (by positivity)) _
  have scored:=strict x nn hs (fun b=>E b-charge+(G*need+∑ i,q i*(gap b i-extra i))) cert
  have feeMean (i : Fin (m c)) :
      average x (fun b => q i * (gap b i - extra i)) = q i * (F.gap i - extra i) := by
    rw [scale, subtract, fees i, constant _ hs]
  have totalFees : average x (fun b => ∑ i, q i * (gap b i - extra i)) =
      ∑ i, q i * (F.gap i - extra i) := by
    rw [sum_average]
    exact Finset.sum_congr rfl (fun i _ => feeMean i)
  rw [add,subtract,constant _ hs,add,constant _ hs,totalFees] at scored
  have credit:=dual G need q F.s F.gap extra hg hq F.responsibility F.local_gap
  change G*need+(∑ i,q i*(F.gap i-extra i))≤charge at credit
  linarith only [scored,credit,paid]

end
end DiskCovering.N24.Lower.B15.Stride.MeanPrice
