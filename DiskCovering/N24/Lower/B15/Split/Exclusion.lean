module

public import DiskCovering.N24.Lower.B15.Split.Checks

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Split
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Circle Circle.CoreLabels Circle.CoreCatalogue B14.SupportCircle Energy.Simplex.QuinticSimplex DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

theorem impossible (z : DiskCovering.N24.Lower.B15.Circle.V → Point) (F : RadialFrame 8 z)
    (rods : ∀ e,sqDist (z (rod 35 e).1) (z (rod 35 e).2)≤1) : False := by
  obtain ⟨l,V,pass,⟨X⟩⟩:=locate_actual F.x F.nonneg F.total
  let w:=conductance (priceID l)
  have lower:=average5_mono X.y X.nonneg (fun _ _ _ _ _ => (1:ℝ)+1/100000)
    (fun a b c d e=>Circle.RadiusPrice.Tangent.quad w (rounded V (tuple a b c d e)) F.r)
    (fun a b c d e=>accepted pass (tuple a b c d e) F)
  rw [average5_const _ X.total] at lower
  unfold Circle.RadiusPrice.Tangent.quad at lower
  rw [average5_sum] at lower
  have edge (p : Pair) :
      average5 X.y (fun a b c d e => (w p:ℝ)*
        ((F.r (pair p).1)^2+(F.r (pair p).2)^2-2*(rounded V (tuple a b c d e) p:ℝ)*F.r (pair p).1*F.r (pair p).2)) ≤
      (w p:ℝ)*sqDist (z (anchor (pair p).1)) (z (anchor (pair p).2)) := by
    rw [average5_smul,F.metric]
    apply mul_le_mul_of_nonneg_left
    · let u:=F.r (pair p).1
      let v:=F.r (pair p).2
      let g:=fun a b c d e : Port=>(rounded V (tuple a b c d e) p:ℝ)
      have per (a b c d e) : u^2+v^2-2*g a b c d e*u*v =
          (u^2+v^2)+(-2*u*v)*g a b c d e := by ring
      change average5 X.y (fun a b c d e=>u^2+v^2-2*g a b c d e*u*v)≤(u-v)^2+u*v*(2*(1-mode F.x p))
      simp_rw [per]
      rw [average5_add,average5_const _ X.total,average5_smul]
      have c:=cosine_upper X F.nonneg F.total p
      have c' := average5_mono X.y X.nonneg _ g (fun a b c d e =>
        (show (cosine V p (tuple a b c d e):ℝ)≤(rounded V (tuple a b c d e) p:ℝ) by exact_mod_cast rounded_ge V _ p))
      have uv : 0≤u*v := mul_nonneg (by dsimp [u]; linarith [(F.bounds (pair p).1).1])
        (by dsimp [v]; linarith [(F.bounds (pair p).2).1])
      nlinarith only [mul_le_mul_of_nonneg_right (c.trans c') uv]
    · dsimp [w,conductance]; positivity
  have h:=(Finset.sum_le_sum (fun p _=>edge p)).trans (upper (priceID l) z rods)
  linarith

theorem excludes {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B14.CentralGeometry D)
    (H : ActualLayer D C) (L : Labels D C) (a : Action) (hR : R≤comparisonRadius)
    (hb : D.B=15) (hit : (family D C L).image vertices=pattern 35 a)
    (hk : 8≤(used D C.rim).card) : False := by
  have hu:=D.rho_lt.le.trans hR
  obtain ⟨F,_,rods⟩:=forty_rods_by D C H L 35 a hit clip (clip_contract D.radius_nonneg hu)
  obtain ⟨frame⟩:=radial_frame D C H L a hu hb F 8 hk
  exact impossible (positionBy D C H L a clip F) frame rods

end
end DiskCovering.N24.Lower.B15.Split
