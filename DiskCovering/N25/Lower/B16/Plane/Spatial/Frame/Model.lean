module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Model
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Diameter

@[expose] public section

/-! A column-bound certificate names an actual coordinate, a preceding
physical window or a product on one ray. Intersections can improve either
endpoint only when the underlying column is identical. -/

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Frame
open Root (radius)

open DiskCovering.Exact.Interval DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.B16.Plane.Entrance
open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi

def primitiveRadius (g : Family) : Ray → Bounds
  | .inner i => ⟨1/Classification.AngularCaps.upper-(if i.val%2=0 then 3 else 2),radiusUpper g i⟩
  | .outer => ⟨1/Classification.AngularCaps.upper-1,1/Classification.AngularCaps.upper⟩

inductive Origin where
  | scalar (v : ℚ)
  | half (i : Fin 16)
  | arc (i : Fin 8)
  | edge (a b : Fin 10) (f : FaceId)
  | angle (a b : Fin 10)
  | coord (k : Knot) (first : Bool)
  | radius (v : Ray)
  | previous (index : Nat)
  | extra
  | meet (a b : Origin)
  | product (v : Ray) (radius angle : Origin)
  deriving Inhabited

def interval (v : Limit) : Bounds := ⟨v.lo,v.hi⟩

def Origin.limit (g : Family) (prior : Array Limit) (other : Limit) : Origin → Limit
  | .scalar v => ⟨.scalar v,v,v⟩
  | .half i => ⟨.half i,-1/12,1/12⟩
  | .arc i => ⟨.arc i,0,768676/10000000⟩
  | .edge a b _ => ⟨.chord a b,0,1⟩
  | .angle a b => ⟨.angle a b,0,1/2⟩
  | .coord k b => ⟨if b then .x k else .y k,-5,5⟩
  | .radius v => ⟨.radius v,(primitiveRadius g v).lo,(primitiveRadius g v).hi⟩
  | .previous j => prior.getD j other
  | .extra => other
  | .meet a b =>
    let l:=a.limit g prior other
    let r:=b.limit g prior other
    ⟨l.col,max l.lo r.lo,min l.hi r.hi⟩
  | .product v a b =>
    let box:=mulBounds (interval (a.limit g prior other)) (interval (b.limit g prior other))
    ⟨.product v,box.lo,box.hi⟩

def Origin.check (g : Family) (prior : Array Limit) (other : Limit) : Origin → Bool
  | .edge a b f => decide (f.sees g a ∧ f.sees g b)
  | .meet a b => a.check g prior other && b.check g prior other &&
      decide ((a.limit g prior other).col=(b.limit g prior other).col)
  | .product v a b => a.check g prior other && b.check g prior other &&
      decide ((a.limit g prior other).col=.radius v ∧ (b.limit g prior other).col=.phase v)
  | _ => true

def check (g : Family) (prior : Array Limit) (other : Limit) (cols : Array Column)
    (lower upper : Array ℚ) (origins : Array Origin) : Bool :=
  (List.finRange lower.size).all fun i=>
    let o:=origins.getD i.val (.scalar 0)
    let l:=o.limit g prior other
    o.check g prior other && decide
      (l.col=cols.getD i.val (.scalar 0) ∧ lower[i]≤l.lo ∧ l.hi≤upper.getD i.val 0)

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)

include H in
theorem radial (v : Ray) : Contains (primitiveRadius g v) (v.rad (P:=P)) := by
  cases v with
  | inner i =>
    refine ⟨?_,radius_upper H i⟩
    by_cases even : i.val%2=0
    · simpa [primitiveRadius,Contraction.Ray.rad,even,U,Residual.Capacity.upper] using DiskCovering.N25.Lower.B16.Plane.Short.radius_min P i.val
    · simpa [primitiveRadius,Contraction.Ray.rad,even,U,Residual.Capacity.upper] using DiskCovering.N25.Lower.B16.Plane.Short.radius_min P i.val
  | outer =>
    have t:=Contraction.Owner.radial_window (P:=P)
    constructor
    · simpa [primitiveRadius,Contraction.Ray.rad,U,Residual.Capacity.upper] using t.1
    · simpa [primitiveRadius,Contraction.Ray.rad,U,Residual.Capacity.upper] using t.2.2

theorem exterior_turn (paired : g≠.distinct) (i : Fin 16) (a : Contraction.Owner.active i) :
    |Contraction.Owner.zeta H-(theta P g.gauge i.val+(Contraction.Owner.wrap i:ℝ))|≤
      (if i.val%2=0 then 108193/1000000 else 50889/1000000 : ℝ) := by
  apply (Contraction.Owner.calibrated H paired i a).trans
  by_cases even : i.val%2=0
  · simp only [Contraction.Owner.cap,even,ite_true]
    have b : DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤((108193/500000:ℚ):ℝ)-((0:ℚ):ℝ)*P.arc 0 :=
      P.cap_price 32 0 .G rfl
    norm_num at b ⊢
    linarith only [b]
  · simp only [Contraction.Owner.cap,even,ite_false]
    have b : DiskCovering.Energy.SupportCapacity.D U (P.arc 0)≤((50889/500000:ℚ):ℝ)-((0:ℚ):ℝ)*P.arc 0 :=
      P.cap_price 24 0 .D rfl
    norm_num at b ⊢
    linarith only [b]

theorem Origin.sound (prior : Array Limit) (other : Limit) (ready : Ready H prior)
    (add : other.contains H) (o : Origin) (ok : o.check g prior other=true) :
    (o.limit g prior other).contains H := by
  induction o with
  | scalar v => exact ⟨le_rfl,le_rfl⟩
  | half i =>
    have b:=P.half_box (shellSlot i.val)
    by_cases even : i.val%2=0
    · simpa [Origin.limit,Contraction.Limit.contains,Contraction.Column.val,DiskCovering.N25.Lower.B16.Plane.half,even,neg_div,one_div] using And.intro b.1 b.2.1
    · simpa [Origin.limit,Contraction.Limit.contains,Contraction.Column.val,DiskCovering.N25.Lower.B16.Plane.half,even,neg_div,one_div] using b.2.2
  | arc i => simpa [Origin.limit,Contraction.Limit.contains,Contraction.Column.val] using P.arc_box i
  | edge a b f =>
    obtain ⟨ha,hb⟩:=of_decide_eq_true ok
    simpa [Origin.limit,Contraction.Limit.contains,Contraction.Column.val] using chord_box H f a b ha hb
  | angle a b => simpa [Origin.limit,Contraction.Limit.contains,Contraction.Column.val] using DiskCovering.N25.Lower.B16.Plane.Faces.angle_box P a b
  | coord k first =>
    have h:=coord_box H k
    cases first
    · simpa [Origin.limit,Contraction.Limit.contains,Contraction.Column.val] using abs_le.mp h.2
    · simpa [Origin.limit,Contraction.Limit.contains,Contraction.Column.val] using abs_le.mp h.1
  | radius v => exact radial H v
  | previous i =>
    by_cases hi : i<prior.size
    · simpa [Origin.limit,Array.getD,hi] using ready ⟨i,hi⟩
    · simpa [Origin.limit,Array.getD,hi] using add
  | extra => exact add
  | meet a b ia ib =>
    have paid:=Bool.and_eq_true_iff.mp ok
    have sub:=Bool.and_eq_true_iff.mp paid.1
    obtain ⟨al,au⟩:=ia sub.1
    obtain ⟨bl,bu⟩:=ib sub.2
    have eqn : (a.limit g prior other).col=(b.limit g prior other).col:=of_decide_eq_true paid.2
    rw [←eqn] at bl bu
    change ((max _ _:ℚ):ℝ)≤_ ∧ _≤((min _ _:ℚ):ℝ)
    push_cast
    exact ⟨max_le al bl,le_min au bu⟩
  | product v a b ia ib =>
    have paid:=Bool.and_eq_true_iff.mp ok
    have sub:=Bool.and_eq_true_iff.mp paid.1
    obtain ⟨rad,angle⟩:=of_decide_eq_true paid.2
    have first:=ia sub.1
    have second:=ib sub.2
    change Contains (interval (a.limit g prior other)) ((a.limit g prior other).col.val H) at first
    change Contains (interval (b.limit g prior other)) ((b.limit g prior other).col.val H) at second
    rw [rad] at first
    rw [angle] at second
    exact mulBounds_contains first second

theorem sound (prior : Array Limit) (other : Limit) (cols : Array Column) (lower upper : Array ℚ)
    (origins : Array Origin) (ok : check g prior other cols lower upper origins=true)
    (ready : Ready H prior) (add : other.contains H) (i : Fin lower.size) :
    (lower[i]:ℝ)≤coordinates H cols i.val ∧ coordinates H cols i.val≤(upper.getD i.val 0:ℝ) := by
  let o:=origins.getD i.val (.scalar 0)
  let l:=o.limit g prior other
  have bound:=List.all_eq_true.mp ok i (List.mem_finRange i)
  have parts:=Bool.and_eq_true_iff.mp bound
  obtain ⟨eqn,lo,hi⟩ : l.col=cols.getD i.val (.scalar 0) ∧ lower[i]≤l.lo ∧ l.hi≤upper.getD i.val 0 :=
    of_decide_eq_true parts.2
  have paid : l.contains H:=Origin.sound H prior other ready add o parts.1
  change (l.lo:ℝ)≤l.col.val H ∧ l.col.val H≤(l.hi:ℝ) at paid
  rw [eqn, ← fastGetD_eq_array_getD (.scalar 0) cols i.val] at paid
  exact ⟨(Rat.cast_le.mpr lo).trans paid.1,paid.2.trans (Rat.cast_le.mpr hi)⟩

end DiskCovering.N25.Lower.B16.Plane.Spatial.Frame
