module

public import DiskCovering.N30.Lower.B18.Fans.Three.Original

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanLocated
open Root (upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanFrame DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanMetric Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanOriginal
noncomputable section

/-- Scalar coordinates of the same original chord and shell. The two outer
radii have geometric mean g, while u is the half difference in their radii.
All squared lengths and signed products are in the common original unit U. -/
structure Geometry (g d θ : ℝ) where
  a : ℝ
  b : ℝ
  h : ℝ
  w : ℝ
  c : ℝ
  u : ℝ
  z : ℝ
  m : ℝ
  gap : 0<d ∧ d≤1.32
  shell : 0≤θ ∧ θ≤2*Real.pi
  radial : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤g ∧ g≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)
  a0 : 0<a
  half : a^2=g^2*(Real.sin (d/2))^2+u^2
  middle : w^2+c^2=g^2*(Real.cos (d/2))^2+u^2
  normal : 2*a*c=g^2*Real.sin d
  along : a * |w| = |u| * Real.sqrt (g^2+u^2)
  range : |u|≤(g^2/((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1)-((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1))/2 ∧ |u|≤((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-g^2/(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ))/2
  feet : (a+|b|)^2+h^2≤4 ∧ a^2+h^2≤4
  turns : DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanAngles.Geometry a z h θ
  middle_foot : ∃ e j k : ℝ, Ears.B18Actual.TwoEars.Fan.Single.Foot g e ∧ Ears.B18Actual.TwoEars.Fan.Single.Foot m j ∧
    Ears.B18Actual.TwoEars.Fan.Single.Foot m k ∧ d≤2*e+2*j+2*k
  middle_radius :
    let eta:=4-(a^2+b^2+h^2)
    let V:=1+(w^2+c^2)+w*b-c*h+Real.sqrt ((w+b)^2+(h-c)^2)*Real.sqrt eta
    0≤eta ∧ 0≤V ∧ m≤1+Real.sqrt V

  perpendicular : ∀(l P : ℝ),0<l → 0≤P →
    l^2≤(a+b)^2+h^2 → l^2≤(a-b)^2+h^2 →
    (w*h+c*b)^2+a^2*(h-c)^2≤P^2*l^2 →
    let eta:=4-(a^2+b^2+h^2)
    let V:=1+(w^2+c^2)+w*b-c*h+P*Real.sqrt eta
    0≤V ∧ m≤1+Real.sqrt V

theorem located_radius {A B C E S : Point} {d θ : ℝ} (L : Live A B C E S d θ) :
    let g:=Real.sqrt (length A*length E)
    ∃ T : Geometry g d θ, (g^2*Real.sin d/2-T.a*T.h=cross A E/2-orient S A E/2) ∧
      length S=Real.sqrt ((T.w+T.b)^2+(T.h-T.c)^2):=by
  let g:=Real.sqrt (length A*length E)
  have g0 : 0≤g:=Real.sqrt_nonneg _
  have g2 : g^2=length A*length E:=Real.sq_sqrt (mul_nonneg (length_nonneg _) (length_nonneg _))
  have q0 : 0<(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1:=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have qq : 0<(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by linarith only [q0]
  have lo : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤g:=by
    apply (sq_le_sq₀ q0.le g0).mp
    nlinarith only [g2,mul_le_mul L.left.1 L.right.1 q0.le (q0.le.trans L.left.1)]
  have hi : g≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by
    apply (sq_le_sq₀ g0 qq.le).mp
    nlinarith only [g2,mul_le_mul L.left.2 L.right.2 (length_nonneg E) qq.le]
  have sn:=Real.sin_pos_of_pos_of_lt_pi L.dpos (by linarith only [L.dup,Real.pi_gt_three])
  have positive : 0<cross A E:=L.crossEq.symm ▸ mul_pos (mul_pos (q0.trans_le L.left.1) (q0.trans_le L.right.1)) sn
  have cross_ : cross A (vsub E A)=cross A E:=by dsimp [cross,vsub];ring
  let F:=frame S (DiskCovering.Geometry.Basic.VectorAngle.lengths_pos_of_cross_pos (cross_.symm ▸ positive)).2
  let u:=(length E-length A)/2
  let z:=length (vsub A S)*length (vsub E S)
  have dim:=data F
  have eqs:=equations F g2 (by rw [g2];exact L.crossEq) (by rw [g2];exact L.dotEq)
  have rays:=product_lens F L.legs rfl L.shellDot
  have lengths:=budget F L.legs
  have ab : F.a * |F.w| = |u| * Real.sqrt (g^2+u^2):=by
    have id:=congrArg abs eqs.2.2.2.1
    simp only [abs_mul,abs_of_pos F.a0,abs_of_nonneg (add_nonneg (length_nonneg A) (length_nonneg E)),
      abs_of_pos (by norm_num : (0:ℝ)<2)] at id
    have root': Real.sqrt (g^2+u^2)=(length A+length E)/2:=by
      rw [←eqs.2.2.2.2,Real.sqrt_sq (div_nonneg (add_nonneg (length_nonneg _) (length_nonneg _)) (by norm_num))]
    rw [root'];dsimp only [u] at *;nlinarith only [id]
  let T : Geometry g d θ := {
    a:=F.a,b:=F.b,h:=F.h,w:=F.w,c:=F.c,u:=u,z:=z,m:=Real.sqrt (length B*length C)
    gap:=⟨L.dpos,L.dup⟩,shell:=L.theta,radial:=⟨lo,hi⟩,a0:=F.a0,half:=eqs.1,middle:=eqs.2.1
    normal:=dim.1.symm.trans (L.crossEq.trans (by rw [g2]))
    along:=ab,range:=half_difference q0 qq L.left.1 L.left.2 L.right.1 L.right.2 g2
    feet:=⟨lengths.1,lengths.2.1⟩
    turns:=⟨F.a0.le,rays.1,rays.2.1,dim.2.1.symm.trans L.shellCross,rays.2.2.1,rays.2.2.2⟩
    middle_foot:=L.footprints
    middle_radius:=by
      have src:=L.middleRadii
      have norm : length S=Real.sqrt ((F.w+F.b)^2+(F.h-F.c)^2):=by
        rw [←dim.2.2.2.2.2.2.2.2,Real.sqrt_sq (length_nonneg S)]
      have loss : (legSq A S+legSq E S)/2=F.a^2+F.b^2+F.h^2:=by linarith only [lengths.2.2]
      dsimp only at src ⊢
      rw [loss,dim.2.2.2.2.2.2.2.1,norm] at src
      have heq : 1 + (F.w ^ 2 + F.c ^ 2) + F.w * F.b - F.c * F.h =
          1 + (F.w ^ 2 + F.c ^ 2 + F.w * F.b - F.c * F.h) := by ring
      rw [heq]; exact src
    perpendicular:=by
      intro l P l0 pos left right det
      have ds : (cross A S)^2+(cross E S)^2=2*((F.w*F.h+F.c*F.b)^2+F.a^2*(F.h-F.c)^2):=by
        rw [←cross_coords F.e F.unit A S,←cross_coords F.e F.unit E S,F.left,F.right,F.shell]
        dsimp [cross];ring
      have src:=L.bisectors l P l0 pos (dim.2.2.2.1.symm ▸ left) (dim.2.2.2.2.1.symm ▸ right) (by linarith only [ds,det])
      have loss : (legSq A S+legSq E S)/2=F.a^2+F.b^2+F.h^2:=by linarith only [lengths.2.2]
      dsimp only at src ⊢
      rw [loss,dim.2.2.2.2.2.2.2.1] at src
      have heq : 1 + (F.w ^ 2 + F.c ^ 2) + F.w * F.b - F.c * F.h =
          1 + (F.w ^ 2 + F.c ^ 2 + F.w * F.b - F.c * F.h) := by ring
      rw [heq]; exact src
  }
  refine ⟨T,?_,?_⟩
  · change g^2*Real.sin d/2-F.a*F.h=cross A E/2-orient S A E/2
    rw [L.crossEq,g2,dim.2.1];ring
  · change length S=Real.sqrt ((F.w+F.b)^2+(F.h-F.c)^2)
    rw [←dim.2.2.2.2.2.2.2.2,Real.sqrt_sq (length_nonneg S)]

theorem located {A B C E S : Point} {d θ : ℝ} (L : Live A B C E S d θ) :
    let g:=Real.sqrt (length A*length E)
    ∃ T : Geometry g d θ, g^2*Real.sin d/2-T.a*T.h=cross A E/2-orient S A E/2:=by
  obtain ⟨T,area,_⟩:=located_radius L
  exact ⟨T,area⟩

end
end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanLocated
