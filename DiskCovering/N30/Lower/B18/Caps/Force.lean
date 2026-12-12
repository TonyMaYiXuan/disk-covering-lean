module

public import DiskCovering.N30.Lower.B18.Fans.Window.Closure
public import DiskCovering.Energy.Graph.Force
public import DiskCovering.Geometry.Basic.Rotation

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapForce
open Root (upperRadius upperRadiusQ)
open Energy.Graph (divergence force_work_upper scalarDivergence)
open DiskCovering.Geometry.Basic (cap_force_lower dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq sqNorm vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Fans.Window.B18Actual.FanMount
open scoped BigOperators
abbrev Node := Fin 40
def micro (a : Int) : ℚ:=(a:ℚ)/1000000
def nano (a : Int) : ℚ:=(a:ℚ)/1000000000
structure Leg where
  a : Node
  b : Node
  x : Int
  y : Int
  cost : Nat
  deriving Inhabited
inductive Offer where
  | none
  | first
  | free (error : Nat)
  | sector (lo hi : Nat) (x y offset : Int) (mult error : Nat)
  deriving Inhabited
structure Price where
  word : List Nat
  ear : Int
  lo : Nat
  hi : Nat
  edges : List Leg
  offers : List Offer
  deriving Inhabited

def arc (lo hi : Nat) (x y offset : Int) : DiskCovering.Geometry.Circle.RationalArcSupport.Certificate :=
  ⟨(micro lo+micro hi)/2,(micro hi-micro lo)/2,nano x,nano y,nano offset,2/1000000000⟩
def fits (x y b : ℚ) := decide (0≤b ∧ x^2+y^2≤b^2)
def Leg.check (e : Leg) := fits e.x e.y (micro e.cost)
def Price.h (p : Price) := p.word.sum+1
abbrev Edges (p : Price) := Fin p.edges.length
def Price.edge (p : Price) (i : Edges p) := p.edges.get i
def Price.total (p : Price) (v : Node) (coord : Leg→Int) :=
  (∑i : Edges p,if (p.edge i).a=v then coord (p.edge i) else 0) -
  ∑i : Edges p,if (p.edge i).b=v then coord (p.edge i) else 0
def Price.x (p : Price) (v : Node) := p.total v Leg.x
def Price.y (p : Price) (v : Node) := p.total v Leg.y
def Price.offer (p : Price) (v : Node) := p.offers.getD v.val .none
def Offer.check (o : Offer) (p : Price) (v : Node) :=
  let x : ℚ:=p.x v
  let y : ℚ:=p.y v
  match o with
  | .none=>decide (x=0 ∧ y=0)
  | .first=>decide (v.val=0)
  | .free err=>fits x y (micro err)
  | .sector lo hi a b off k err=>
    decide (v.val≤p.h ∧ lo≤hi ∧ lo≤p.lo-(p.h-v.val)*69967 ∧ min p.hi (v.val*69967)≤hi) &&
    DiskCovering.Geometry.Circle.RationalArcSupport.check (arc lo hi a b off) &&
    fits ((k:ℚ)*nano a-x) ((k:ℚ)*nano b-y) (micro err)
def Offer.lower (o : Offer) (x : Int) : ℚ :=
  match o with
  | .none=>0
  | .first=>x
  | .free err=>-micro err
  | .sector _ _ _ _ off k err=>(k:ℚ)*nano off-micro err

def Price.check (p : Price) :=
  decide (p.h<40 ∧ p.lo≤p.hi ∧ (∑i : Edges p,micro (p.edge i).cost)*upperRadiusQ <
    ∑ v : Node,(p.offer v).lower (p.x v)) &&
    p.edges.all Leg.check && (List.finRange 40).all (fun v=>(p.offer v).check p v)

noncomputable section
def point (x y : Int) : Point:=((x:ℝ),(y:ℝ))
private theorem norm_bound {x y b : ℚ} (ok : fits x y b=true) :
    length ((x:ℝ),(y:ℝ))≤(b:ℝ) := by
  obtain ⟨positive,sq⟩:=of_decide_eq_true ok
  apply length_le_of_sq_le (by exact_mod_cast positive)
  change (x:ℝ)^2+(y:ℝ)^2≤(b:ℝ)^2
  exact_mod_cast sq

private theorem negative (x y : Int) (z : Point) (inside : length z≤1) {b : ℚ}
    (ok : fits x y b=true) : -(b:ℝ)≤dot (point x y) z := by
  have h:=dot_le_length_mul (vsmul (-1) (point x y)) z
  have norm : length (vsmul (-1) (point x y))=length (point x y):=by
    unfold length;congr 1;dsimp [sqNorm,vsmul];ring
  rw [norm] at h
  have n : length (point x y)≤(b:ℝ):=by simpa only [point,Rat.cast_intCast] using norm_bound ok
  have budget:=mul_le_mul_of_nonneg_left inside (length_nonneg (point x y))
  dsimp [dot,vsmul] at h ⊢
  linarith only [h,budget,n]

private theorem anchored (lo hi : Nat) (x y off : Int) (k err : Nat) (a b : Int) (t : ℝ)
    (cap : DiskCovering.Geometry.Circle.RationalArcSupport.check (arc lo hi x y off)=true)
    (residual : fits ((k:ℚ)*nano x-a) ((k:ℚ)*nano y-b) (micro err)=true)
    (left : (micro lo:ℝ)≤t) (right : t≤(micro hi:ℝ)) :
    (((k:ℚ)*nano off-micro err:ℚ):ℝ)≤dot (point a b) (boundaryPoint t) := by
  let d:=arc lo hi x y off
  have bounds : |t-(d.midpoint:ℝ)|≤(d.halfwidth:ℝ):=by
    dsimp [d,arc];push_cast;exact abs_le.mpr ⟨by linarith only [left],by linarith only [right]⟩
  have hyp:=DiskCovering.Geometry.Circle.RationalArcSupport.sound d cap t bounds
  have unit : length (boundaryPoint t)=1:=by
    have h:=length_sq (boundaryPoint t);rw [boundaryPoint_sqNorm] at h
    nlinarith only [h,length_nonneg (boundaryPoint t)]
  have h:=cap_force_lower (f:=point a b) (by positivity : 0≤(k:ℝ)) unit hyp
  have debt : length (vsub (vsmul (k:ℝ) (DiskCovering.Geometry.Circle.RationalArcSupport.normal d)) (point a b))≤(micro err:ℝ):=by
    simpa only [d,arc,DiskCovering.Geometry.Circle.RationalArcSupport.normal,vsub,vsmul,point,Rat.cast_mul,Rat.cast_sub,
      Rat.cast_intCast,Rat.cast_natCast] using norm_bound residual
  change (k:ℝ)*(nano off:ℝ)-_≤_ at h
  push_cast
  linarith only [h,debt]

theorem sound (p : Price) (accepted : p.check=true) (z : Node→Point) (theta : Nat→ℝ)
    (disk : ∀v,length (z v)≤1) (cost : ∀i : Edges p,length (vsub (z (p.edge i).a) (z (p.edge i).b))≤upperRadius)
    (pins : ∀v : Node,v.val≤p.h → z v=boundaryPoint (theta v.val))
    (base : theta 0=0)
    (windows : ∀v : Node,v.val≤p.h →
      (micro ((p.lo-(p.h-v.val)*69967:ℕ)):ℝ)≤theta v.val ∧ theta v.val≤(micro (min p.hi (v.val*69967)):ℝ)) : False := by
  obtain ⟨first,offers⟩:=Bool.and_eq_true_iff.mp accepted
  obtain ⟨price,edges⟩:=Bool.and_eq_true_iff.mp first
  obtain ⟨_,_,gap⟩:=of_decide_eq_true price
  let force (i : Edges p) := point (p.edge i).x (p.edge i).y
  let head (i : Edges p) := (p.edge i).a
  let tail (i : Edges p) := (p.edge i).b
  have net (v : Node) : divergence head tail force v=point (p.x v) (p.y v):=by
    apply Prod.ext <;> simp [divergence,scalarDivergence,head,tail,force,point,Price.x,Price.y,Price.total]
  have budgets (i : Edges p) : length (force i)≤(micro (p.edge i).cost:ℝ):=by
    have good:=List.all_eq_true.mp edges _ (List.get_mem p.edges i)
    simpa only [force,point,Rat.cast_intCast,Price.edge] using norm_bound good
  have lower (v : Node) : (((p.offer v).lower (p.x v):ℚ):ℝ)≤dot (point (p.x v) (p.y v)) (z v):=by
    have c:=List.all_eq_true.mp offers v (List.mem_finRange v)
    cases ty : p.offer v with
    | none=>
      rw [ty] at c
      obtain ⟨hx,hy⟩:=of_decide_eq_true c
      have x : p.x v=0:=by exact_mod_cast hx
      have y : p.y v=0:=by exact_mod_cast hy
      simp [Offer.lower,x,y,point,dot]
    | first=>
      rw [ty] at c
      have iz : v.val=0:=of_decide_eq_true c
      rw [pins v (by omega),iz,base]
      simp [Offer.lower,point,dot,boundaryPoint]
    | free r=>
      rw [ty] at c
      simpa only [Offer.lower,Rat.cast_neg] using negative (p.x v) (p.y v) (z v) (disk v) c
    | sector lo hi a b off k err=>
      rw [ty] at c
      obtain ⟨hy,range⟩:=Bool.and_eq_true_iff.mp c
      obtain ⟨fields,proof⟩:=Bool.and_eq_true_iff.mp hy
      obtain ⟨index,_,l,r⟩:=of_decide_eq_true fields
      have w:=windows v index
      have L : (micro lo:ℝ)≤(micro ((p.lo-(p.h-v.val)*69967:ℕ)):ℝ):=by
        unfold micro;gcongr
      have R : (micro (min p.hi (v.val*69967)):ℝ)≤(micro hi:ℝ):=by unfold micro;push_cast;gcongr; exact_mod_cast r
      rw [pins v index]
      exact anchored _ _ _ _ _ _ _ _ _ _ proof range (L.trans w.1) (w.2.trans R)
  have work:=force_work_upper head tail force z cost
  simp_rw [net] at work
  have inequality:= (Finset.sum_le_sum (fun v _=>lower v)).trans work
  have debt:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>budgets i))
    (show 0≤upperRadius by norm_num [upperRadius,upperRadiusQ])
  have realGap : upperRadius*(∑i : Edges p,(micro (p.edge i).cost:ℝ))<
      ∑v : Node,(((p.offer v).lower (p.x v):ℚ):ℝ):=by
    rw [mul_comm]
    unfold upperRadius
    exact_mod_cast gap
  exact (not_lt_of_ge (inequality.trans debt)) realGap

end
end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapForce
