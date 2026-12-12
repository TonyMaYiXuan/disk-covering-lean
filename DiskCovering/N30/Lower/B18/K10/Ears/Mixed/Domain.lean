module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Price

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedDomain
open Root (upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile K9.Shell.Ears.NinePath K9.Shell.Ears.TwoEars.Fan TwoEars.Fan K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox
open DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedEdges DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedBounds DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance

abbrev Box := Fin 5→ℚ×ℚ
def initial : Box:=![⟨0,0.456⟩,⟨0,1.58⟩,⟨0,1.58⟩,⟨0,0.5654⟩,⟨0,0.44⟩]
def base (r : Box) (i j k : Fin 5) : K9.Shell.Ears.TwoEars.Fan.Double.Box:=⟨(r i).1,(r i).2,(r j).1,(r j).2,(r k).1,(r k).2⟩
def left (r : Box) : K9.Shell.Ears.TwoEars.Fan.Double.Box:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDirected.trimmed true (image (base r 0 1 3))
def right (r : Box) : K9.Shell.Ears.TwoEars.Fan.Double.Box:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDirected.trimmed false (image (base r 1 2 4))
def joined (a b : K9.Shell.Ears.TwoEars.Fan.Double.Box) : K9.Shell.Ears.TwoEars.Fan.Double.Box:=⟨a.x,a.X,b.y,b.Y,a.t+b.t,a.T+b.T⟩
def shape (r : Box) : Prop:=∀i:Fin 3,0≤(r ⟨i.val,by omega⟩).1 ∧ (r ⟨i.val,by omega⟩).2≤2
instance (r : Box) : Decidable (shape r):=by unfold shape;infer_instance
def wedgeCaps (a b : K9.Shell.Ears.TwoEars.Fan.Double.Box) :=
  net a+net b-DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCap.cap (lowSq a/4) (highSq a/4) DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcAtlas.bank-
    DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCap.cap (lowSq b/4) (highSq b/4) DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcAtlas.bank
def fitsShape (r : Box) : Bool:=
  let a:=left r;let b:=right r
  decide (shape r ∧ 0<a.x ∧ 0<a.y ∧ 0<b.x ∧ 0<b.y ∧ a.X≤Classification.B17Profile.Switch.SeventeenProfile.q ∧ a.Y≤Classification.B17Profile.Switch.SeventeenProfile.q ∧
    b.X≤Classification.B17Profile.Switch.SeventeenProfile.q ∧ b.Y≤Classification.B17Profile.Switch.SeventeenProfile.q)
def accepted (r : Box) : Bool:=
  let a:=left r;let b:=right r;let t:=joined a b
  let v:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedPrice.lower (r 2).1 (r 2).2
  fitsShape r && (decide (a.T<a.t ∨ b.T<b.t) ||
    (decide (valid a ∧ valid b ∧ valid t) &&
      (decide (4<lowSq a ∨ 4<lowSq b ∨ 16<lowSq t ∨ DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCell.tariff≤wedgeCaps a b+v) ||
        DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCell.angles a b t v 9 || DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCell.angles a b t v 13)))
def weight (r : Box) (i : Fin 5) : ℚ:=(if i.val<3 then 1 else 5)*((r i).2-(r i).1)
def axis (r : Box) : Fin 5:=([1,2,3,4]:List (Fin 5)).foldl (fun i j=>if weight r i<weight r j then j else i) 0
def side (r : Box) (j : Fin 5) (upper : Bool) : Box:=fun i=>
  if i=j then let m:=((r i).1+(r i).2)/2; if upper then (m,(r i).2) else ((r i).1,m) else r i
def check : Nat→Box→Bool
  | 0,r=>accepted r
  | k+1,r=>accepted r || (check k (side r (axis r) false) && check k (side r (axis r) true))

noncomputable section
structure Actual (A B C S : Point) (z θ V e f : ℝ) where
  center : Original A B C S z θ V
  ab : Polar A B e
  bc : Polar B C f
  radiusA : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤length A ∧ length A≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)
  radiusB : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤length B ∧ length B≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)
  radiusC : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤length C ∧ length C≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)
  cut : 0≤e ∧ e≤0.5654
  ordinary : 0≤f ∧ f≤0.44
  cutFoot : ∃s t,Foot (length A) s ∧ Foot (length B) t ∧ e≤s+t+0.44
  plainFoot : ∃s t,Foot (length B) s ∧ Foot (length C) t ∧ f≤s+t
  rods : sqDist A B≤4 ∧ sqDist B C≤4
  twoFaces : cross A B/2+cross B C/2-chordCapacity (9/20) (Real.sqrt (sqDist A B/4))-
    chordCapacity (9/20) (Real.sqrt (sqDist B C/4))≤V-0.45*θ

variable {A B C S : Point} {z θ V e f : ℝ} (J : Actual A B C S z θ V e f)
def here (A B C : Point) (e f : ℝ) : Fin 5→ℝ:=![coordinate (length A),coordinate (length B),coordinate (length C),e,f]
def Fits (r : Box) (u : Fin 5→ℝ) :=∀i,((r i).1:ℝ)≤u i ∧ u i≤((r i).2:ℝ)

include J in
theorem step (r : Box) (fit : Fits r (here A B C e f)) (pay : accepted r=true) :
    (DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCell.tariff:ℝ)≤V-0.45*θ-7.85*(e+f)+potential 3 (length C):=by
  let a:=left r
  let b:=right r
  let t:=joined a b
  let v:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedPrice.lower (r 2).1 (r 2).2
  obtain ⟨shape',Yes⟩:=Bool.and_eq_true_iff.mp pay
  obtain ⟨ranges,ax,ay,bx,by_,aX,aY,bX,bY⟩:=of_decide_eq_true shape'
  have q1:1<(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have ra:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox.radius J.radiusA.1 J.radiusA.2 (ranges 0).1 (ranges 0).2 (fit 0).1 (fit 0).2
  have rb:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox.radius J.radiusB.1 J.radiusB.2 (ranges 1).1 (ranges 1).2 (fit 1).1 (fit 1).2
  have rc:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox.radius J.radiusC.1 J.radiusC.2 (ranges 2).1 (ranges 2).2 (fit 2).1 (fit 2).2
  have ab0:K9.Shell.Ears.TwoEars.Fan.Double.Fits (image (base r 0 1 3)) (length A) (length B) e:=⟨ra,rb,fit 3⟩
  have bc0:K9.Shell.Ears.TwoEars.Fan.Double.Fits (image (base r 1 2 4)) (length B) (length C) f:=⟨rb,rc,fit 4⟩
  have cf:=foot_bound (cut:=true) _ ab0 ax aX ay aY J.cutFoot
  have ofoot : ∃s t,Foot (length B) s ∧ Foot (length C) t ∧ f≤s+t+(if false then 0.44 else 0):=by
    simpa only [Bool.false_eq_true,ite_false,add_zero] using J.plainFoot
  have pf:=foot_bound (cut:=false) _ bc0 bx bX by_ bY ofoot
  have fa:K9.Shell.Ears.TwoEars.Fan.Double.Fits a (length A) (length B) e:=⟨ra,rb,(fit 3).1,by
    change e≤((min _ _ :ℚ):ℝ);rw [Rat.cast_min];exact le_min (fit 3).2 cf⟩
  have fb:K9.Shell.Ears.TwoEars.Fan.Double.Fits b (length B) (length C) f:=⟨rb,rc,(fit 4).1,by
    change f≤((min _ _ :ℚ):ℝ);rw [Rat.cast_min];exact le_min (fit 4).2 pf⟩
  have ft:K9.Shell.Ears.TwoEars.Fan.Double.Fits t (length A) (length C) (e+f):=⟨ra,rc,by
    change ((a.t+b.t:ℚ):ℝ)≤e+f;rw [Rat.cast_add];exact add_le_add fa.2.2.1 fb.2.2.1,by
    change e+f≤((a.T+b.T:ℚ):ℝ);rw [Rat.cast_add];exact add_le_add fa.2.2.2 fb.2.2.2⟩
  rcases Bool.or_eq_true_iff.mp Yes with dead|ok
  · rcases of_decide_eq_true dead with bad|bad
    · exact False.elim ((not_lt_of_ge (fa.2.2.1.trans fa.2.2.2)) (Rat.cast_lt.mpr bad))
    · exact False.elim ((not_lt_of_ge (fb.2.2.1.trans fb.2.2.2)) (Rat.cast_lt.mpr bad))
  obtain ⟨geometry,kind⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨va,vb,vt⟩:=of_decide_eq_true geometry
  have a':=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedBounds.measured a va fa J.ab
  have b':=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedBounds.measured b vb fb J.bc
  have t':=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedBounds.measured t vt ft (J.ab.join (by linarith only [q1,J.radiusB.1]) J.bc)
  have pv : (v:ℝ)≤potential 3 (length C):=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedPrice.physical J.radiusC.1 J.radiusC.2 _ _ (fit 2).1 (fit 2).2
  have term : (DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCell.tariff:ℝ)≤V-0.45*θ-7.85*(e+f)+v:=by
    rcases Bool.or_eq_true_iff.mp kind with rest|angular
    · rcases Bool.or_eq_true_iff.mp rest with test|angular
      · rcases of_decide_eq_true test with bad|bad|bad|paid
        · exact False.elim ((not_lt_of_ge (a'.sl.trans J.rods.1)) (Rat.cast_lt.mpr (by exact_mod_cast bad)))
        · exact False.elim ((not_lt_of_ge (b'.sl.trans J.rods.2)) (Rat.cast_lt.mpr (by exact_mod_cast bad)))
        · have cap:sqDist A C≤16:=by nlinarith only [J.center.chord,J.center.outerLegs,sq_nonneg J.center.h]
          have flag:(16:ℝ)<(lowSq t:ℝ):=by exact_mod_cast bad
          exact False.elim ((not_lt_of_ge (t'.sl.trans cap)) flag)
        · have face (U W : Point) (p : K9.Shell.Ears.TwoEars.Fan.Double.Box) {i : ℝ} (q:Encloses p U W i) (legs : sqDist U W≤4) :
              chordCapacity (9/20) (Real.sqrt (sqDist U W/4))≤
              (DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCap.cap (lowSq p/4) (highSq p/4) DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcAtlas.bank:ℝ):=by
            have n : 0≤sqDist U W/4:=by unfold sqDist;positivity
            have sq:=Real.sq_sqrt n
            have one : Real.sqrt (sqDist U W/4)≤1:=(sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by nlinarith only [sq,legs])
            exact DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCap.sound _ _ (Real.sqrt_nonneg _) one
              (by push_cast;linarith only [q.sl,sq]) (by push_cast;linarith only [q.sh,sq])
          have E:=face A B a a' J.rods.1
          have F:=face B C b b' J.rods.2
          have K:(DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCell.tariff:ℝ)≤(wedgeCaps a b:ℝ)+v:=by exact_mod_cast paid
          dsimp only [wedgeCaps] at K
          push_cast at K
          linarith only [K,a'.wedge,b'.wedge,J.twoFaces,E,F]
      · exact DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCell.paid J.center a b t a' b' t' v 9 angular
    · exact DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCell.paid J.center a b t a' b' t' v 13 angular
  linarith only [term,pv]

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedDomain
