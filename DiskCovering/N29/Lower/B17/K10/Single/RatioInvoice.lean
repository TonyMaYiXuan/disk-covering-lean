module

public import DiskCovering.N29.Lower.B17.K10.Single.Seams
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner far inner outside ratio shellR testR)
open Geometry.Basic (cross length length_nonneg length_sq sqNorm)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.Energy.Schur.Exact.HermitianSchur Geometry.Basic.OrthogonalPhase
open scoped BigOperators Classical

def unitBox:Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box:=⟨1,1,0,0⟩
def radiusGood (v:Leaf):=decide (0<v.radius ∧ (shellR≤v.radius ∨
    (v.u^2+v.v^2=1 ∧ Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.outside v.window v.u v.v v.radius ∧ Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.outside unitBox v.u v.v v.radius)))
def rectanglePrice (a:Rule) (s:Book) (v:Leaf):Polynomial:=
  let X:=coreNode (nearLabel s.swap);let Y:=coreNode (farLabel s.swap);let b:=v.window
  let A:=b.a;let B:=b.b;let C:=b.c;let D:=b.d;let H:=(A+B)/2;let J:=(C+D)/2
  match a.kind with
  | 52=>norm X++times (H^2+J^2-((B-A)^2+(D-C)^2)/4) (norm Y)++times (-2*H) (re X Y)++times (2*J) (im X Y)
  | 53=>norm Y
  | 54=>re X Y++times (-B) (norm Y)
  | 55=>times A (norm Y)++times (-1) (re X Y)
  | 56=>times (-1) (im X Y)++times (-D) (norm Y)
  | 57=>im X Y++times C (norm Y)
  | _=>[]
def rectangleValid (a:Rule) (s:Book) (v:Leaf):Bool:=if 52≤a.kind ∧ a.kind≤57 then
    !a.equality && decide ((if a.kind=53 then v.radius^2 else 0)≤a.cost) &&
      DiskCovering.Energy.Schur.Exact.HermitianSchur.check (rectanglePrice a s v++times (-1) (a.terms s.key)) else true

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem radius_bound (W:Drawn C) (inner:Inner D S) (v:Leaf) (ok:radiusGood v=true)
    (actual:v.window.contains (boxPoint W)) : length (far W)≤(v.radius:ℝ):=by
  obtain ⟨pos,global|⟨un,xb,yb⟩⟩:=of_decide_eq_true ok
  · exact (deep_geometry W).2.2.1.le.trans (by exact_mod_cast global)
  let X:=near W;let Y:=far W;let z:=boxPoint W
  have yp:0<length Y:=by simpa only [Y,far,deep_nodes,reflected_length] using W.sector.1
  have two:∀ p:Point,length p≤(testR:ℝ)→sqDist p X<1 ∨ sqDist p Y<1:=by
    intro p h
    have raw:=Twin.Classification.SeventeenTen.FanLength.ZeroSource.two_site_disk inner W.deep (reflected W.direction p) (by rwa [reflected_length])
    rw [show X=reflected W.direction (scaled d (sites C (nearLabel W.swap))) from deep_nodes W _,
      show Y=reflected W.direction (scaled d (sites C (farLabel W.swap))) from deep_nodes W _]
    have eq (u : Point) : sqDist p (reflected W.direction u) = sqDist (reflected W.direction p) u := by
      cases b : W.direction
      · simp [reflected]
      · simpa [reflected,b] using (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.distance p u).symm
    rwa [eq,eq]
  have unit:(v.u:ℝ)^2+(v.v:ℝ)^2=1:=by exact_mod_cast un
  have Rpos:(0:ℝ)<testR:=by norm_num [testR,q]
  let P:=Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.chart Y ((testR:ℝ)/length Y*v.u,(testR:ℝ)/length Y*v.v)
  have rr:length P=(testR:ℝ):=Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.point_radius _ _ _ _ yp Rpos.le unit
  have original:=two P rr.le
  have identity:Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.chart Y (1,0)=Y:=by ext <;> simp [Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.chart]
  have possible {b:Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box} {s:Point} (inBox:b.contains s) (out:Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.outside b v.u v.v v.radius)
      (hit:sqDist P (Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.chart Y s)<1) : length Y≤(v.radius:ℝ):=by
    by_contra! high
    have pos':(0:ℝ)<v.radius:=by exact_mod_cast pos
    have area:0≤1-(testR:ℝ)^2:=by norm_num [testR,q]
    have cost:1-(testR:ℝ)^2<(b.floor:ℝ)*(v.radius:ℝ)^2-(2*(testR:ℝ)*(b.slope v.u v.v:ℝ))*(v.radius:ℝ):=by exact_mod_cast out
    have sign:(0:ℝ)≤b.floor:=by dsimp [Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box.floor,Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.floorSq];positivity
    have beyond:=Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.monotone_outside sign pos' area cost high.le
    obtain ⟨lo,sup⟩:=b.wallet inBox v.u v.v
    have low:=mul_le_mul_of_nonneg_right lo (sq_nonneg (length Y))
    have support:=mul_le_mul_of_nonneg_left sup (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) Rpos.le) yp.le)
    change sqDist (Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.chart Y ((testR:ℝ)/length Y*v.u,(testR:ℝ)/length Y*v.v)) (Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.chart Y s)<1 at hit
    rw [Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.distance _ _ _ _ _ yp unit] at hit
    nlinarith only [beyond,low,support,hit]
  rcases original with near|far
  · exact possible actual xb (by
      change sqDist P (Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.chart Y (ratio X Y))<1
      rwa [Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.represent X Y yp])
  · exact possible (s:=(1,0)) (by norm_num [unitBox,Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box.contains,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.InRectangle]) yb (by rwa [identity])

theorem im_value (V:Node→Point) (a b:Node):eval V (im a b)=cross (V a) (V b):=by simp [im,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval]
theorem rect_price (W:Drawn C) (inner:Inner D S) (s:Book) (v:Leaf) (key:s.key=C.key) (sw:s.swap=W.swap)
    (inBox:v.window.contains (boxPoint W)) (rad:radiusGood v=true) (a:Rule) (good:rectangleValid a s v=true)
    (range:52≤a.kind ∧ a.kind≤57) : a.holds C.key W.V:=by
  have packed : (!a.equality && decide ((if a.kind=53 then v.radius^2 else 0)≤a.cost) &&
      DiskCovering.Energy.Schur.Exact.HermitianSchur.check (rectanglePrice a s v++times (-1) (a.terms s.key)))=true := by
    simpa only [rectangleValid,ite_eq_left range] using good
  obtain ⟨first,cp⟩:=Bool.and_eq_true_iff.mp packed
  obtain ⟨plain,fee⟩:=Bool.and_eq_true_iff.mp first
  have rr:=radius_bound W inner v rad inBox
  have yp:0<sqNorm (far W):=by rw [←length_sq];exact sq_pos_of_pos (by simpa only [far,deep_nodes,reflected_length] using W.sector.1)
  obtain ⟨disk,xlo,xhi,ylo,yhi⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.far_rows yp inBox
  let price:ℚ:=if a.kind=53 then v.radius^2 else 0
  have bound:eval W.V (rectanglePrice a s v)≤(price:ℝ):=by
    have tags : a.kind=52 ∨ a.kind=53 ∨ a.kind=54 ∨ a.kind=55 ∨ a.kind=56 ∨ a.kind=57:=by omega
    rcases tags with h|h|h|h|h|h
    all_goals simp only [rectanglePrice,h,sw,eval_add,eval_times,re_value,im_value,norm_value,price,↓reduceIte]
    all_goals push_cast
    all_goals change _≤_
    · dsimp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.row,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.centerSq,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.halfWidthSq,near,far] at disk;linarith only [disk]
    · simpa only [←length_sq,far] using pow_le_pow_left₀ (length_nonneg _) rr 2
    · dsimp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.row,near,far] at xhi;linarith only [xhi]
    · dsimp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.row,near,far] at xlo;linarith only [xlo]
    · dsimp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.row,near,far] at yhi;linarith only [yhi]
    · dsimp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.row,near,far] at ylo;linarith only [ylo]
  have shape:=DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ cp W.V
  rw [eval_add,eval_times,key] at shape
  have g:(price:ℝ)≤(a.cost:ℝ):=by exact_mod_cast of_decide_eq_true fee
  have clear:a.equality=false:=by simpa using plain
  simp only [Rule.holds,clear,Bool.false_eq_true,ite_false]
  norm_num only [Rat.cast_neg,Rat.cast_one,neg_one_mul] at shape
  linarith only [bound,g,shape]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
