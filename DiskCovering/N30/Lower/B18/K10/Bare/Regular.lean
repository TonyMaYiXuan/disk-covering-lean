module

public import DiskCovering.N30.Lower.B18.K10.Ears.Original
meta import DiskCovering.N30.Lower.B18.K10.Ears.Original

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.ShortCaps K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars K9.Shell.Ears.TwoEars.Fan TwoEars.Fan K9.Shell.Ears.NinePath.Ring
open Ears.B18Actual.TenEarRadius Ears.B18Actual.TenEarBox Ears.B18Actual.TenEarDirected Ears.B18Actual.TenEarVariance

def rate (s : ℚ) : K9.Shell.Ears.NinePath.Ring.Boundary.Price:=⟨s,0,0,0,0⟩
def root : K9.Shell.Ears.TwoEars.Fan.Double.Box:=⟨Classification.B17Profile.Switch.SeventeenProfile.q-1,Classification.B17Profile.Switch.SeventeenProfile.q,Classification.B17Profile.Switch.SeventeenProfile.q-1,Classification.B17Profile.Switch.SeventeenProfile.q,0,0.44⟩
def range (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) : Bool:=decide (0<r.x ∧ 0<r.y ∧ r.X≤Classification.B17Profile.Switch.SeventeenProfile.q ∧ r.Y≤Classification.B17Profile.Switch.SeventeenProfile.q ∧ 0≤r.t ∧ r.T≤0.566)
def leaf (s fee : ℚ) (b : K9.Shell.Ears.TwoEars.Fan.Double.Box) : Bool:=
  decide (b.T<b.t ∨ 81/100<gapSq b ∨ 1<K9.Shell.Ears.NinePath.Ring.Boundary.near b) ||
    Ears.B18Actual.TenEarArcPrice.check (K9.Shell.Ears.NinePath.Ring.Boundary.near b) (farSq b) (fee-K9.Shell.Ears.NinePath.Ring.Boundary.amount (rate s) b) 18 0 1.571

def tree (s fee : ℚ) : Nat→K9.Shell.Ears.TwoEars.Fan.Double.Box→Bool
  | 0,r=>let b:=trimmed false r
    range r && leaf s fee b
  | n+1,r=>let b:=trimmed false r
    range r && (leaf s fee b || (tree s fee n (b.children (axis b)).1 && tree s fee n (b.children (axis b)).2))

noncomputable section
variable {g a c V d x y : ℝ} (edge : Edge false g a c V d x y)
variable (var : (x-y)^2≤81/100) (feet : ∃u v : ℝ,Foot x u ∧ Foot y v ∧ g≤u+v+(if false then 0.44 else 0))

include feet in
theorem cut_box (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) (fits : K9.Shell.Ears.TwoEars.Fan.Double.Fits r x y g) (ok : range r=true) :
    K9.Shell.Ears.TwoEars.Fan.Double.Fits (trimmed false r) x y g:=by
  obtain ⟨lx,ly,hx,hy,_,_⟩:=of_decide_eq_true ok
  exact ⟨fits.1,fits.2.1,fits.2.2.1,(show g≤((min r.T (footCap false r):ℚ):ℝ) by
    rw [Rat.cast_min];exact le_min fits.2.2.2 (foot_bound r fits lx hx ly hy feet))⟩

include edge var in
theorem leaf_bound (s fee : ℚ) (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) (fits : K9.Shell.Ears.TwoEars.Fan.Double.Fits r x y g) (lx : 0<r.x) (ly : 0<r.y)
    (gl : 0≤r.t) (gh : r.T≤0.566) (ok : leaf s fee r=true) :
    (s:ℝ)*g-fee≤V-chordCapacity (9/20) (Real.sqrt d):=by
  obtain ⟨S,_,_,eq,_⟩:=edge.located
  have d0 : 0≤d:=by linarith only [eq,sq_nonneg S.rod]
  have d1 : d≤1:=by linarith only [eq,pow_le_pow_left₀ S.rod_pos.le S.rod_hi 2]
  have sq:=Real.sq_sqrt d0
  have top : Real.sqrt d≤1:=(sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤1)).mp (by simpa [sq] using d1)
  obtain ⟨lower,_,raw⟩:=K9.Shell.Ears.NinePath.Ring.Boundary.box_bounds edge r fits lx ly gl gh
  obtain ⟨gap,upper⟩:=tighter edge r fits lx ly gl gh var
  obtain dead|paid:=Bool.or_eq_true_iff.mp ok
  · rcases of_decide_eq_true dead with T|q|h
    · exact ((not_lt_of_ge (fits.2.2.1.trans fits.2.2.2)) (Rat.cast_lt.mpr T)).elim
    · have flag : (81:ℝ)/100<(gapSq r:ℝ):=by
        have h' : ((81/100:ℚ):ℝ)<(gapSq r:ℝ):=Rat.cast_lt.mpr q
        push_cast at h'; exact h'
      exact ((not_lt_of_ge gap) flag).elim
    · have flag : (1:ℝ)<(K9.Shell.Ears.NinePath.Ring.Boundary.near r:ℝ):=by exact_mod_cast h
      exact ((not_lt_of_ge (lower.trans d1)) flag).elim
  · have buy:=Ears.B18Actual.TenEarArcPrice.sound (K9.Shell.Ears.NinePath.Ring.Boundary.near r) (farSq r) (fee-K9.Shell.Ears.NinePath.Ring.Boundary.amount (rate s) r)
        18 0 1.571 paid (Real.sqrt d) (Real.sqrt_nonneg _) top (by rwa [sq]) (by rw [sq];exact upper) (by decide)
        (by simp [Real.arcsin_nonneg.mpr (Real.sqrt_nonneg d)])
        (by push_cast;linarith only [Real.arcsin_le_pi_div_two (Real.sqrt d),Real.pi_lt_d6])
    have cost:=raw (rate s)
    have h1 : ((rate s).slope:ℝ)=(s:ℝ):=rfl
    have h2 : ((rate s).last:ℝ)=0:=by norm_num [rate]
    have h3 : ((rate s).side:ℝ)=0:=by norm_num [rate]
    rw [h1,h2,h3] at cost
    dsimp only [Ears.B18Actual.TenEarArcPrice.price] at buy
    push_cast at buy
    linarith only [cost,buy]

include edge var feet in
theorem sound (s fee : ℚ) (n : Nat) (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) (fits : K9.Shell.Ears.TwoEars.Fan.Double.Fits r x y g) (accepted : tree s fee n r=true) :
    (s:ℝ)*g-fee≤V-chordCapacity (9/20) (Real.sqrt d):=by
  induction n generalizing r with
  | zero=>
    obtain ⟨lim,pay⟩:=Bool.and_eq_true_iff.mp accepted
    obtain ⟨lx,ly,_,_,gl,gh⟩:=of_decide_eq_true lim
    exact leaf_bound edge var s fee _ (cut_box feet r fits lim) lx ly gl ((min_le_left _ _).trans gh) pay
  | succ n ih=>
    obtain ⟨lim,pays⟩:=Bool.and_eq_true_iff.mp accepted
    obtain ⟨lx,ly,_,_,gl,gh⟩:=of_decide_eq_true lim
    have fit:=cut_box feet r fits lim
    rcases Bool.or_eq_true_iff.mp pays with pay|sub
    · exact leaf_bound edge var s fee _ fit lx ly gl ((min_le_left _ _).trans gh) pay
    · obtain ⟨p,q⟩:=Bool.and_eq_true_iff.mp sub
      rcases K9.Shell.Ears.TwoEars.Fan.Double.choose_half (trimmed false r) (axis (trimmed false r)) fit with h|h
      · exact ih _ h p
      · exact ih _ h q

theorem original {n : Nat} (D : RadialStrictVoronoiCover n Root.radius) (i : Fin D.B) {s fee : ℚ}
    (book : tree s fee 55 root=true) :
    (s:ℝ)*edgeTurn D i-fee ≤ edgeCross D i/(2*upperRadius^2)-chordCapacity (9/20) (Classification.B17Profile.Switch.SeventeenProfile.chord D i):=by
  let k:=N D i
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have e:=ordinary_edge D hU i
  have f:=Ears.B18Actual.TenEarVariance.original_ordinary D hU i
  have fit : K9.Shell.Ears.TwoEars.Fan.Double.Fits root (outerRadius D i) (outerRadius D k) (edgeTurn D i):=by
    obtain ⟨S,_,_,_,_⟩:=e.located
    dsimp only [K9.Shell.Ears.TwoEars.Fan.Double.Fits, root]; push_cast
    exact ⟨e.xrange,e.yrange,S.tx.le,by
      have hs := e.short; simp only [Bool.false_eq_true, ↓reduceIte] at hs; norm_num at hs ⊢; exact hs⟩
  have h:=sound e (Ears.B18Actual.TenEarVariance.square_gap D hU.le i k) (by simpa using f) s fee 55 root fit book
  rw [Ears.B18Actual.TenEarOriginal.half D i k] at h
  exact h

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular
