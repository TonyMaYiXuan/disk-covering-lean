module

public import DiskCovering.N29.Lower.Classification.EightShellCone

@[expose] public section

/-! Geometric mean of the two actual shell radii of a single exterior face.
Both end rods use its one center. The weighted Cauchy bound places the
mean radius on the half-angle ray inside a unit disk at the witness radius. -/
namespace DiskCovering.N29.Lower.Classification.EightShellFace
open Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_eq sqNorm vadd vsmul)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap)
open DiskCovering.N29.Lower.Classification.EightShellCone Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

private theorem wall (p w : Point) (hp : sqDist p w ≤ 1) : length w ≤ 1+length p := by
  have ht := length_vsub_triangle w p (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap w p] at ht
  linarith [length_le_radius_of_sqDist_le (p:=p) (q:=w) (r:=1) (by norm_num) (by simpa using hp)]

/-- Requires neither equal shell radii nor a choice of argument for the
witness. Nonpositive or zero radial cases are included. -/
theorem geometric_mean {p z w : Point} {θ : ℝ}
    (hp : sqDist p w ≤ 1) (hz : sqDist z w ≤ 1)
    (hg : dot p z = length p*length z*Real.cos θ)
    (hcos : 0≤Real.cos (θ/2)) :
    let x := Real.sqrt (length p*length z)
    (x-length w*Real.cos (θ/2))^2+(length w*Real.sin (θ/2))^2 ≤ 1 := by
  let s := length p
  let t := length z
  let W := length w
  let x := Real.sqrt (s*t)
  let c := Real.cos (θ/2)
  have hs : 0≤s := length_nonneg _
  have ht : 0≤t := length_nonneg _
  have hw : 0≤W := length_nonneg _
  have hC : 0≤c := hcos
  have hx : 0≤x := Real.sqrt_nonneg _
  have xx : x^2=s*t := Real.sq_sqrt (mul_nonneg hs ht)
  have double : Real.cos θ = 2*c^2-1 := by
    calc Real.cos θ = Real.cos (2*(θ/2)) := by congr 1; ring
         _ = _ := Real.cos_two_mul _
  let u := vadd (vsmul t p) (vsmul s z)
  have U : length u=2*s*t*c := by
    apply (sq_eq_sq₀ (length_nonneg _) (by positivity : 0≤2*s*t*c)).mp
    calc
      length u^2 = t^2*sqNorm p + s^2*sqNorm z + 2*t*s*dot p z := by
        rw [length_sq]; dsimp [u,vsmul,vadd,sqNorm,dot]; ring
      _ = t^2*s^2 + s^2*t^2 + 2*t*s*(s*t*Real.cos θ) := by
        rw [← length_sq p,← length_sq z,hg]
      _ = (2*s*t*c)^2 := by rw [double]; ring
  have dotU : dot u w = t*dot p w + s*dot z w := by dsimp [u,vadd,vsmul,dot]; ring
  have cs := dot_le_length_mul u w
  rw [U,dotU] at cs
  change t*dot p w+s*dot z w≤(2*s*t*c)*W at cs
  have pDist : s^2+W^2-2*dot p w ≤ 1 := by simpa only [s,W,length_sq,sqDist_eq] using hp
  have zDist : t^2+W^2-2*dot z w ≤ 1 := by simpa only [t,W,length_sq,sqDist_eq] using hz
  have sum : (s+t)*(s*t+W^2-1) ≤ 4*(s*t)*c*W := by
    nlinarith only [mul_le_mul_of_nonneg_left pDist ht,mul_le_mul_of_nonneg_left zDist hs,cs]
  let L := s*t+W^2-1
  have main : L ≤ 2*x*c*W := by
    by_cases hL : L≤0
    · exact hL.trans (by positivity)
    have xPos : 0<x := by
      apply lt_of_le_of_ne hx
      intro eq
      have prod : s*t=0 := by rw [←xx,←eq]; norm_num
      rcases mul_eq_zero.mp prod with zero | zero
      · have le : W≤1 := by
          have zle : W≤1+s := wall p w hp
          simpa only [zero,add_zero] using zle
        have h' : W^2≤1 := by simpa using pow_le_pow_left₀ hw le 2
        exact hL (by dsimp [L]; rw [prod]; linarith)
      · have le : W≤1 := by
          have zle : W≤1+t := wall z w hz
          simpa only [zero,add_zero] using zle
        have h' : W^2≤1 := by simpa using pow_le_pow_left₀ hw le 2
        exact hL (by dsimp [L]; rw [prod]; linarith)
    have am : 2*x ≤ s+t := by
      apply (sq_le_sq₀ (by positivity) (add_nonneg hs ht)).mp
      nlinarith only [xx,sq_nonneg (s-t)]
    apply (le_of_mul_le_mul_left (a := 2*x) (by
      calc (2*x)*L ≤ (s+t)*L := mul_le_mul_of_nonneg_right am (le_of_not_ge hL)
           _ ≤ 4*(s*t)*c*W := sum
           _ = (2*x)*(2*x*c*W) := by rw [←xx]; ring) (by positivity : 0<2*x))
  have trig := congrArg (fun y : ℝ => W^2*y) (Real.sin_sq_add_cos_sq (θ/2))
  change (x-W*c)^2+(W*Real.sin (θ/2))^2≤1
  change s*t+W^2-1≤2*x*c*W at main
  change W^2*(Real.sin (θ/2)^2+c^2) = W^2*1 at trig
  nlinarith only [main,xx,trig]

/-- All three rods meet at the same witness. The endpoints may have unequal
radii and the lifted angle may have either sign. -/
theorem of_rods {left right owner w : Point} {q θ : ℝ} (hq : 0≤q)
    (hp : sqDist (vsmul q left) w≤1) (hz : sqDist (vsmul q right) w≤1)
    (ho : sqDist (vsmul q owner) w≤1)
    (angle : dot left right=length left*length right*Real.cos θ)
    (cosHalf : 0≤Real.cos (θ/2)) :
    ∃ x W : ℝ, 0≤x ∧ x^2=(q*length left)*(q*length right) ∧ q*length owner-1≤W ∧ 0≤W ∧
      (x-W*Real.cos (θ/2))^2+(W*Real.sin (θ/2))^2≤1 := by
  let p := vsmul q (left)
  let z := vsmul q (right)
  let o' := vsmul q (owner)
  have u : length p=q*length (left) := length_vsmul_nonneg _ _ hq
  have u' : length z=q*length (right) := length_vsmul_nonneg _ _ hq
  have oLen : length o'=q*length (owner) := length_vsmul_nonneg _ _ hq
  have gram : dot p z=length p*length z*Real.cos θ := by
    rw [u,u']
    calc
      _ = q^2*dot (left) (right) := by dsimp [p,z,dot,vsmul]; ring
      _ = _ := by rw [angle]; ring
  have hfar : length o' ≤ 1+length w := wall w o' (by rw [sqDist_swap]; exact ho)
  exact ⟨Real.sqrt (length p*length z),length w,Real.sqrt_nonneg _,
    by rw [Real.sq_sqrt (mul_nonneg (length_nonneg p) (length_nonneg z)),u,u'],
    by linarith [oLen],length_nonneg w,geometric_mean hp hz gram cosHalf⟩

/-- All four physical quantities come from the same original shell edge.
The target scale q is a common dilation of centers and witness. -/
theorem original {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {S O : Finset (Fin n)} {v o : Fin 8 → Fin n} {D : PhysicalDiagram d mark r} {a : AngleBox 8}
    (H : Proper S O D.labels.1 v o) (G : Geometry d r v a) (hc : covers n d r)
    (i : Fin 8) {q : ℝ} (hq : 0≤q) (hqr : q*r≤1) :
    ∃ x W : ℝ, 0≤x ∧ x^2=(q*length (d (v i)))*(q*length (d (v (finRotate 8 i)))) ∧
      q*length (d (o i))-1≤W ∧ 0≤W ∧
      (x-W*Real.cos ((a i).val/2))^2+(W*Real.sin ((a i).val/2))^2≤1 := by
  obtain ⟨w,hp,hz,ho⟩ := H.scaled_rods hc i hq hqr
  exact of_rods hq hp hz ho (G.2.2.2.2.2 i)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(a i).property.1,Real.pi_gt_three],
      by linarith [(a i).property.2,Real.pi_gt_three]⟩)

end
end DiskCovering.N29.Lower.Classification.EightShellFace
