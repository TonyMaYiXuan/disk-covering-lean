module

public import DiskCovering.N25.Lower.B15.NonWheel.PhysicalGraph
public import DiskCovering.N25.Lower.B15.K8.Annulus.WindowBounds

@[expose] public section

/-! Short paths through actual centers put pairs of original unit-circle
switches in one of the two complementary arc intervals. -/
namespace DiskCovering.N25.Lower.B15.NonWheel.PathGeometry
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi K9.Exterior.NineExterior K9.Exterior.NineExterior.WindowFrame K9.Exterior.NineExterior.WindowReplay
open K9.Exterior.NineExterior.SwitchPaths
abbrev I := Fin 15
abbrev Site := Fin 25

structure Path where
  a : I
  b : I
  first : I
  last : I
  next : List Site
  cost : Fin 4
  deriving Inhabited

def follows (e : Site → Site → Bool) (v : Site) : List Site → Site → Bool
  | [],last=>decide (v=last)
  | n::ns,last=>e v n && follows e n ns last

def Path.valid (p : Path) (e : Site → Site → Bool) : Bool :=
  decide ((p.first=p.a ∨ p.first=nextOuter p.a) ∧ (p.last=p.b ∨ p.last=nextOuter p.b) ∧
     p.next.length=p.cost.val) && follows e (out p.first) p.next (out p.last)

noncomputable section
variable {ρ : ℝ} {C : Prepared25 ρ} {w : Word} {T : SparseOriginal C w}

theorem consecutive (z : Site → Fin C.m) (es : Site→Site→Bool)
    (real : ∀u v,es u v=true → K8.Annulus.EightAnnulus.Touch C (z u) (z v))
    (a : Site) (vs : List Site) (b : Site) (path : follows es a vs b=true) :
    length (vsub (C.center (z a)) (C.center (z b)))≤2*(vs.length:ℝ)*ρ := by
  induction vs generalizing a with
  | nil=>
    have same : a=b := of_decide_eq_true path
    simp [same,length,vsub,sqNorm]
  | cons h hs ih=>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp path
    have t := ih h tail
    have step : length (vsub (C.center (z a)) (C.center (z h)))≤2*ρ := by
      rcases real _ _ first with eqn|link
      · rw [eqn]; simpa [length,vsub,sqNorm] using (show (0:ℝ)≤2*ρ by linarith only [C.cover.1])
      · exact DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length C.cover link
    have tri := length_vsub_triangle (C.center (z a)) (C.center (z h)) (C.center (z b))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [step,t,tri]

structure Sites (C : Prepared25 ρ) where
  site : Site → Fin C.m
  count : C.boundary.count=15
  ownerIndex : I → Fin C.boundary.count
  owner : ∀i,C.boundary.owner (ownerIndex i)=site (out i)

def place (T : SparseOriginal C w) (m : K8.Annulus.EightAnnulus.Layout.Map) : Sites C where
  site := fun v=>T.site (m.apply v)
  count := T.count
  ownerIndex := fun i=>T.ownerIndex (image m.owners i)
  owner := by
    intro i
    have h : m.apply (out i)=out (image m.owners i) := by
      simp [K8.Annulus.EightAnnulus.Layout.Map.apply,K8.Annulus.EightAnnulus.Layout.out,out,image,i.isLt]
    rw [h]
    exact T.owner _

def compose (a b : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15 :=
  ⟨image a b.shift,if a.reversed then !b.reversed else b.reversed⟩

theorem compose_index (a b : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (i : I) :
    (compose a b).index i.val=a.index (b.index i.val) := by
  have := a.shift.isLt; have := b.shift.isLt; have := i.isLt
  cases ha : a.reversed <;> cases hb : b.reversed <;>
    simp [compose,image,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,ha,hb] <;> omega

variable (T : Sites C) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (fr : ∀i,(T.ownerIndex i).val=m.index i.val)
def anchor (a : I) := original C T.count (image (K9.Exterior.NineExterior.NormalizedWindows.switches m) a)

include fr in
theorem rod (a o : I) (h : o=a ∨ o=nextOuter a) :
    length (vsub (C.boundary.switch (anchor T m a)) (C.center (T.site (out o))))≤ρ := by
  have coord : m.index o.val=(K9.Exterior.NineExterior.NormalizedWindows.switches m).index a.val ∨
      m.index o.val=((K9.Exterior.NineExterior.NormalizedWindows.switches m).index a.val+1)%15 := by
    have := m.shift.isLt; have := a.isLt
    rcases h with rfl|rfl <;> cases hr : m.reversed <;>
      simp [K9.Exterior.NineExterior.NormalizedWindows.switches,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr,nextOuter] <;> omega
  have rods := (DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover (anchor T m a)
  rw [←T.owner]
  apply DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le C.cover.1
  rcases coord with l|r
  · have loc : T.ownerIndex o=anchor T m a := Fin.ext ((fr o).trans l)
    simpa only [loc] using rods.1
  · have loc : T.ownerIndex o=C.boundary.next (anchor T m a) := by
      apply Fin.ext
      simpa only [anchor,original,image,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,Fin.val_mk,
        Fin.val_cast,T.count] using (fr o).trans r
    simpa only [loc] using rods.2

include fr in
theorem dichotomy (p : Path) (es : Site→Site→Bool)
    (real : ∀u v,es u v=true → K8.Annulus.EightAnnulus.Touch C (T.site u) (T.site v))
    (valid : p.valid es=true) :
    let gapValue := gap (K9.Exterior.NineExterior.NormalizedWindows.angles C T.count m) p.a p.b
    gapValue≤(ticks p.cost : ℝ) ∨ (scale:ℝ)-(ticks p.cost : ℝ)<gapValue := by
  obtain ⟨ends,chain⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨first,last,count⟩ := of_decide_eq_true ends
  let A := C.boundary.switch (anchor T m p.a)
  let B := C.boundary.switch (anchor T m p.b)
  let u := C.center (T.site (out p.first))
  let v := C.center (T.site (out p.last))
  have row := consecutive T.site es real _ _ _ chain
  rw [count] at row
  have top := rod T m fr p.a p.first first
  have bot := rod T m fr p.b p.last last
  have l := length_vsub_triangle A u B
  have r := length_vsub_triangle u v B
  rw [length_vsub_swap v B] at r
  have near : length (vsub A B)≤2*((p.cost.val+1:Nat):ℝ)*ρ := by
    push_cast
    change length (vsub A u)≤ρ at top
    change length (vsub B v)≤ρ at bot
    change length (vsub u v)≤_ at row
    linarith only [l,r,top,bot,row]
  let M := K9.Exterior.NineExterior.NormalizedWindows.switches m
  let i := original C T.count (start M p.a p.b)
  let j := original C T.count (stop M p.a p.b)
  have direct : length (vsub (C.boundary.switch i) (C.boundary.switch j))≤2*((p.cost.val+1:Nat):ℝ)*ρ := by
    cases h : M.reversed
    · simpa only [i,j,start,stop,h,Bool.false_eq_true,ite_false,A,B,anchor,M] using near
    · simpa only [i,j,start,stop,h,ite_true,A,B,anchor,M] using
        (show length (vsub B A)≤_ by rw [length_vsub_swap]; exact near)
  dsimp only
  rw [K9.Exterior.NineExterior.NormalizedWindows.gap_original,ticks_eq]
  have dich := angular_gap C p.cost i j (turn_cos C i j) direct
  have hp : (0:ℝ)<(scale:ℝ) := by norm_num [scale]
  rcases dich with a|b
  · exact Or.inl (mul_le_mul_of_nonneg_left a.le hp.le)
  · right
    have payment := mul_lt_mul_of_pos_left b hp
    change _<((scale:ℝ)*turn C i j)
    linarith only [payment]

end
end DiskCovering.N25.Lower.B15.NonWheel.PathGeometry
