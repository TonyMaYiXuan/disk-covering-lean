module

public import DiskCovering.N30.Lower.B18.Caps.Quad.Square

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutSupport
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Rod (orient orient_reverse)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.BoundaryFacePrices Classification.OwnerAreaBudget
open B16.StarFaceGeometry B18.Caps.Quad.B18Actual.QuadSquare
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- An original opposite triangle and its own cut edge share a single tangent.
The rational pair fixes both coefficients for the same three physical rods. -/
theorem face (f : D.Face) {a b : Fin D.m} (ne : a≠b) (ha : a∈f.val) (hb : b∈f.val)
    {s u : ℚ} (sp : 0<s) (up : 0<u) :
    D.rho^2*area f D.rho≤(intercept s u:ℝ)*D.rho^2+
      (coefficient s u:ℝ)*sqDist (D.center a) (D.center b):=by
  obtain ⟨c,hc,ca,cb⟩:=face_exists_third_label f a b
  have side {i j : Fin D.m} (hi : i∈f.val) (hj : j∈f.val) :=
    cap (D.witness f) (D.center i) (D.center j) (D.center c) sp up
      (D.witness_rods f hi) (D.witness_rods f hj) (D.witness_rods f hc)
  have h:=side ha hb
  have rev:=side hb ha
  rw [orient_reverse,sqDist_swap] at rev
  have eq:(2*D.rho^2)*area f D.rho=|orient (D.center a) (D.center b) (D.center c)|:=by
    rw [named_area ha hb hc ne ca.symm cb.symm,mul_div_cancel₀ _ (by have :=positive_radius D;positivity)]
  have bound:=abs_le.mpr (And.intro (by linarith only [rev]) h)
  linarith only [eq,bound]

def T (h v : ℚ):=(h/v-v/h-1/h)/2
def C (h v : ℚ):=(h+h/v)/2

theorem chain_three {a p s b : Fin D.m} (ap : a≠p) (ps : p≠s) (sb : s≠b)
    (f g j : D.Face) (af : a∈f.val) (pf : p∈f.val) (pg : p∈g.val) (sg : s∈g.val)
    (sj : s∈j.val) (bj : b∈j.val) {h v : ℚ} (hp : 0<h) (vp : 0<v) (tp : 0<T h v)
    (valid : 1<3*(T h v)^2) :
    |Classification.ThreeEdge.cutArea (D.center a) (D.center p) (D.center s) (D.center b)|+
      D.rho^2*(area f D.rho+area g D.rho+area j D.rho)≤
      3*(C h v:ℝ)*D.rho^2 - chordPrice (1/(T h v:ℝ))*sqDist (D.center a) (D.center b):=by
  let u:=h/v
  have sp:0<2*h:=by positivity
  have up:0<u:=div_pos hp vp
  have off:intercept (2*h) u=C h v:=by dsimp [intercept,u,C];ring
  have slope:coefficient (2*h) u= -T h v/4:=by
    dsimp [coefficient,T,u];field_simp [hp.ne',vp.ne'];ring
  have A:=face D f ap af pf sp up
  have B:=face D g ps pg sg sp up
  have E:=face D j sb sj bj sp up
  rw [off,slope] at A B E
  have t:0<(T h v:ℝ):=Rat.cast_pos.mpr tp
  have small:(1/(T h v:ℝ))^2<3:=by
    rw [div_pow,one_pow,div_lt_iff₀ (sq_pos_of_pos t)]
    exact_mod_cast valid
  have cut:=chain_abs (D.center a) (D.center p) (D.center s) (D.center b) (one_div_pos.mpr t) small
  have norm (x : ℝ) : x/(4*(1/(T h v:ℝ)))=(T h v:ℝ)*x/4:=by field_simp [t.ne']
  rw [norm] at cut
  push_cast at A B E
  linarith only [A,B,E,cut]

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutSupport
