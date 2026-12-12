module

public import DiskCovering.N30.Lower.B18.K9.Shell.CutPrice
meta import DiskCovering.N30.Lower.B18.K9.Shell.CutPrice

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZeroTurns
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Basic.VectorAngle B16.StarFaceGeometry Ears.TwoEars.Fan TwoEars.Fan

def test (q c l u : ℚ):=decide (|mid l u|≤7 ∧ 2*max 0 (hiSin l u)+max (q*l) (q*u)≤c)
def check (q c : ℚ) : ℕ→ℚ→ℚ→Bool
  | 0,l,u=>test q c l u
  | n+1,l,u=>test q c l u || (check q c n l (mid l u) && check q c n (mid l u) u)
theorem deep_first : check 0.434 2.729203 16 0 6.2832=true:=by native_decide
theorem deep_third : check 0.117 2.187407 16 0 6.2832=true:=by native_decide
theorem outer : check (-0.5) 1.277634 16 0 6.2832=true:=by native_decide

noncomputable section

theorem ceiling {q c : ℚ} {n : ℕ} (paid : check q c n 0 6.2832=true) {θ : ℝ}
    (nonnegative : 0≤θ) (full : θ≤2*Real.pi) : 2*max 0 (Real.sin θ)+(q:ℝ)*θ≤(c:ℝ):=by
  let goal:=2*max 0 (Real.sin θ)+(q:ℝ)*θ≤(c:ℝ)
  have cell (l u : ℚ) (lo : (l:ℝ)≤θ) (hi : θ≤(u:ℝ)) (ok : test q c l u=true) : goal:=by
    obtain ⟨dom,cert⟩:=of_decide_eq_true ok
    have delta : |θ-(mid l u:ℝ)|≤(half l u:ℝ):=by
      dsimp [mid,half];push_cast;rw [abs_le];constructor <;> linarith only [lo,hi]
    have dev:=(abs_le.mp ((Real.abs_sin_sub_sin_le θ _).trans delta)).2
    have rad:=(Exact.Interval.RationalTrig.sinRadian_enclosed _ dom).2
    have floor : Real.sin θ≤(hiSin l u:ℝ):=by
      dsimp [hiSin];push_cast
      exact le_min (Real.sin_le_one _) (by linarith only [dev,rad])
    have p : (q:ℝ)*θ≤max ((q:ℝ)*l) ((q:ℝ)*u):=by
      rcases le_total 0 (q:ℝ) with h|h
      · exact (mul_le_mul_of_nonneg_left hi h).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left lo h).trans (le_max_left _ _)
    have bound : 2*max (0:ℝ) (hiSin l u:ℝ)+max ((q:ℝ)*l) ((q:ℝ)*u)≤c:=by exact_mod_cast cert
    dsimp [goal]
    linarith only [max_le_max_left 0 floor,p,bound]
  have go (k : ℕ) (l u : ℚ) (lo : (l:ℝ)≤θ) (hi : θ≤(u:ℝ)) (ok : check q c k l u=true) : goal:=by
    induction k generalizing l u with
    | zero=>exact cell l u lo hi ok
    | succ k ih=>
      rcases Bool.or_eq_true_iff.mp ok with yes|split_
      · exact cell l u lo hi yes
      obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp split_
      rcases le_total θ (mid l u:ℝ) with h|h
      · exact ih _ _ lo h left
      · exact ih _ _ h hi right
  exact go n 0 6.2832 (by simpa using nonnegative) (by norm_num; linarith only [full,Real.pi_lt_d6]) paid

variable {n : Nat} (V : RadialStrictVoronoiCover n radius)

theorem third {f : V.Face} {a b z : Fin V.m} (edge : (a,b)∈directedEdges (positiveTriangle f))
    (zf : z∈f.val) (za : z≠a) (zb : z≠b) : 0<orient (V.center z) (V.center a) (V.center b):=by
  obtain ⟨p,pf,af,bf,ab,bp,ap,pos⟩:=directed_edge_owners V.normalizedCover f edge
  have set:=face_vertices_of_three V.normalizedCover f ab ap bp af bf pf
  rw [set,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at zf
  have eq: z=p:=(zf.resolve_left za).resolve_left zb
  rw [eq,←orient_rotate (V.center p) (V.center a) (V.center b)]
  exact pos

/-- The correction by the third-site triangle cancels when the opposite fan is
added with the two outer endpoints interchanged. -/
theorem two_faces (f g : V.Face) {d a s c : Fin V.m}
    (df : d∈f.val) (af : a∈f.val) (sf : s∈f.val)
    (dg : d∈g.val) (sg : s∈g.val) (cg : c∈g.val)
    (da : d≠a) (ds : d≠s) (dc : d≠c) (as_ : a≠s) (sc : s≠c)
    (first : 0<orient (V.center d) (V.center a) (V.center s))
    (last : 0<orient (V.center d) (V.center s) (V.center c))
    (q fee : ℚ) {depth : ℕ} (paid : check q fee depth 0 6.2832=true) :
    area f upperRadius+area g upperRadius+(q:ℝ)*(angleAt d f+angleAt d g)≤
      (fee:ℝ)+orient (V.center a) (V.center s) (V.center c)/(2*upperRadius^2):=by
  let u:=vsub (V.center a) (V.center d)
  let v:=vsub (V.center s) (V.center d)
  let w:=vsub (V.center c) (V.center d)
  let θ:=angleAt d f+angleAt d g
  have θeq : θ=angle u v+angle v w:=by
    dsimp only [θ,u,v,w]
    rw [named_angle df af sf da ds as_,named_angle dg sg cg ds dc sc]
    rfl
  have prod : length u*length w*Real.sin θ=cross u w:=by rw [θeq];exact DiskCovering.Geometry.Basic.VectorAngle.sin_sum_scaled first last
  have upper (a : Fin V.m) (b : Fin V.m) (t : V.Face) (ha : a∈t.val) (hb : b∈t.val) :
      length (vsub (V.center a) (V.center b))≤2*upperRadius:=by
    have k:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk V.radius_nonneg (V.witness_rods t ha) (V.witness_rods t hb)
    dsimp only [Energy.SupportCapacity.SupportCapacityGeometry.edgeLength] at k
    linarith only [k,V.rho_lt.trans radius_lt_upperRadius]
  have U0 : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have bound:=mul_le_mul (upper a d f af df) (upper c d g cg dg) (length_nonneg _) (by positivity)
  have maxProd : length u*length w≤4*upperRadius^2:=by dsimp [u,w];nlinarith only [bound]
  have hsin := le_max_right 0 (Real.sin θ)
  have aa := mul_le_mul (show length u*length w≤4*upperRadius^2 from maxProd)
    (le_refl (max 0 (Real.sin θ))) (le_max_left _ _) (by positivity)
  have bb := mul_le_mul_of_nonneg_left hsin (mul_nonneg (length_nonneg u) (length_nonneg w))
  have units : 0<2*upperRadius^2:=by positivity
  have sineBound : cross u w/(2*upperRadius^2)≤2*max 0 (Real.sin θ):=
    (div_le_iff₀ units).mpr (by nlinarith only [aa,bb,prod])
  have angle1:=angle_domain df;have angle2:=angle_domain dg
  have cost:=ceiling paid (show 0≤θ from add_nonneg angle1.1 angle2.1)
    (show θ≤2*Real.pi by dsimp [θ];linarith only [angle1.2,angle2.2])
  have area1:=named_area (r:=upperRadius) df af sf da ds as_
  have area2:=named_area (r:=upperRadius) dg sg cg ds dc sc
  rw [abs_of_pos first] at area1
  rw [abs_of_pos last] at area2
  have flux : area f upperRadius+area g upperRadius=cross u w/(2*upperRadius^2)+
      orient (V.center a) (V.center s) (V.center c)/(2*upperRadius^2):=by
    rw [area1,area2,←add_div,←add_div]
    congr 1
    dsimp [u,w,orient,cross,vsub];ring
  linarith only [flux,sineBound,cost]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZeroTurns
