module

public import DiskCovering.N25.Lower.B15.NonWheel.Source
public import DiskCovering.N25.Lower.B15.K8.Annulus.Layout

@[expose] public section

/-! The full 15-plus-10 labels of a marked nine-shell fan may also serve as
images of the centers of a different stress. Equalities and true graph
adjacencies suffice for every active pair or triple. -/
namespace DiskCovering.N25.Lower.B15.NonWheel.PhysicalGraph
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi K9.Exterior.NineExterior
open K8.Annulus.EightAnnulus (Star Touch)
open scoped Classical

inductive Vertex
  | outer (a : Fin 15)
  | center (v : Fin 10)
  deriving Inhabited

def encode : Vertex → Fin 25
  | .outer a=>out a
  | .center v=>inner v

def decode (v : Fin 25) : Vertex :=
  if h : v.val<15 then .outer ⟨v.val,h⟩ else .center ⟨v.val-15,by have := v.isLt; omega⟩

private theorem encode_decode : ∀v : Fin 25,encode (decode v)=v := by decide +kernel

def ownerEdge (tip : Option (Fin 15)) (a b : Fin 15) : Bool := decide
  (nextOuter a=b ∨ nextOuter b=a ∨
   (tip=some (nextOuter a) ∧ nextOuter (nextOuter a)=b) ∨
   (tip=some (nextOuter b) ∧ nextOuter (nextOuter b)=a))

def fan (w : Word) (tip : Option (Fin 15)) (o : Fin 15) (v : Fin 10) : Bool :=
  if h : v.val<9 then
    let j : Fin 9 := ⟨v.val,h⟩
    K9.Exterior.NineExterior.CommonSupport.seesEnd w o j ||
      decide (K9.Exterior.SupportOrder.NineExterior.Arc.position (fanStart w j) o≤w j ∧ tip≠some o)
  else false

abbrev InnerTest := Fin 10 → Fin 10 → Bool

def typed (w : Word) (core : InnerTest) (tip : Option (Fin 15)) : Vertex → Vertex → Bool
  | .outer a,.outer b=>ownerEdge tip a b
  | .center a,.center b=>core a b
  | .outer a,.center b | .center b,.outer a=>fan w tip a b

def edge (w : Word) (core : InnerTest) (tip : Option (Fin 15)) (a b : Fin 25) : Bool :=
  decide (a=b) || typed w core tip (decode a) (decode b)

noncomputable section
variable {ρ : ℝ} {C : Prepared25 ρ} {w : Word} {T : SparseOriginal C w}
variable (B : K9.Exterior.NineExterior.FanBook.Book C T) {core : InnerTest}
    (fits : ∀a b,core a b=true → VoronoiAdjacent C.center (T.site (inner a)) (T.site (inner b)))

theorem owners {a b : Fin 15} (ok : ownerEdge B.mark a b=true) :
    VoronoiAdjacent C.center (T.site (out a)) (T.site (out b)) := by
  have prev (p : Fin 15) : K9.Exterior.NineExterior.FanBook.prev (nextOuter p)=p := by
    apply Fin.ext
    have := p.isLt
    simp only [K9.Exterior.NineExterior.FanBook.prev,nextOuter,Fin.val_mk]; omega
  obtain h|h|⟨mark,h⟩|⟨mark,h⟩ := of_decide_eq_true ok
  · exact h ▸ T.owner_adj a
  · exact h ▸ (T.owner_adj b).symm
  · subst b
    have h := B.skip _ mark
    change VoronoiAdjacent C.center (T.site (out (K9.Exterior.NineExterior.FanBook.prev (nextOuter a)))) _ at h
    simpa only [prev] using h
  · subst a
    have h := B.skip _ mark
    change VoronoiAdjacent C.center (T.site (out (K9.Exterior.NineExterior.FanBook.prev (nextOuter b)))) _ at h
    simpa only [prev] using h.symm

theorem fans {o : Fin 15} {v : Fin 10} (ok : fan w B.mark o v=true) :
    VoronoiAdjacent C.center (T.site (out o)) (T.site (inner v)) := by
  by_cases small : v.val<9
  · let i : Fin 9 := ⟨v.val,small⟩
    change VoronoiAdjacent C.center _ (T.site (shell i))
    simp only [fan,dite_eq_left small] at ok
    obtain e|m := Bool.or_eq_true_iff.mp ok
    · exact shoulder T e
    · obtain ⟨mem,kept⟩ := of_decide_eq_true m
      have eqn := K9.Exterior.SupportOrder.NineExterior.Arc.point_position (fanStart w i) o
      have found : K9.Exterior.NineExterior.FanBook.slot w i (K9.Exterior.SupportOrder.NineExterior.Arc.position (fanStart w i) o)=o := eqn
      have keepSlot : B.mark ≠ some (K9.Exterior.NineExterior.FanBook.slot w i (K9.Exterior.SupportOrder.NineExterior.Arc.position (fanStart w i) o)) := by
        rw [found]
        exact kept
      have adjacent := B.kept i (K9.Exterior.SupportOrder.NineExterior.Arc.position (fanStart w i) o) mem keepSlot
      rw [found] at adjacent
      exact adjacent
  · simp [fan,small] at ok

include fits in
theorem genuine (u v : Fin 25) (ok : edge w core B.mark u v=true) :
    Touch C (T.site u) (T.site v) := by
  obtain eqn|adj := Bool.or_eq_true_iff.mp ok
  · exact Or.inl (congrArg T.site (of_decide_eq_true eqn))
  right
  rw [←encode_decode u,←encode_decode v]
  cases hu : decode u with
  | outer a=>
    cases hv : decode v with
    | outer b=>exact owners B (by simpa only [hu,hv,typed] using adj)
    | center b=>exact fans B (by simpa only [hu,hv,typed] using adj)
  | center a=>
    cases hv : decode v with
    | outer b=>exact (fans B (by simpa only [hu,hv,typed] using adj)).symm
    | center b=>exact fits a b (by simpa only [hu,hv,typed] using adj)

def test (w : Word) (core : InnerTest) (tip : Option (Fin 15)) (m : K8.Annulus.EightAnnulus.Layout.Map) : Star → Bool
  | .empty | .single _=>true
  | .edge a b=>edge w core tip (m.apply a) (m.apply b)
  | .triangle a b c=>edge w core tip (m.apply a) (m.apply b) &&
    edge w core tip (m.apply b) (m.apply c) && edge w core tip (m.apply c) (m.apply a)

include fits in
theorem paid (m : K8.Annulus.EightAnnulus.Layout.Map) (star : Star) (ok : test w core B.mark m star=true) :
    star.Actual C (fun v=>T.site (m.apply v)) := by
  cases star with
  | empty | single _=>trivial
  | edge _ _=>exact genuine B fits _ _ ok
  | triangle a b c=>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ab,bc⟩ := Bool.and_eq_true_iff.mp left
    exact ⟨genuine B fits _ _ ab,genuine B fits _ _ bc,genuine B fits _ _ right⟩

include fits in
theorem impossible (e : Entry) (price : entryCheck e=true) (stars : Array Star)
    (header : K8.Annulus.EightAnnulus.check e stars=true) (m : K8.Annulus.EightAnnulus.Layout.Map)
    (actual : (List.finRange stars.size).all (fun i=>test w core B.mark m stars[i.val]!)=true) : False := by
  obtain ⟨frame,placed⟩ := T.order
  have bind (a : Fin 15) : T.site (out a)=C.boundary.owner
      (Fin.cast T.count.symm (⟨frame.index a.val,frame.index_lt _⟩ : Fin 15)) :=
    (T.owner a).symm.trans (congrArg C.boundary.owner (Fin.ext (placed a)))
  apply K9.Exterior.NineExterior.impossible e.pairs price
  apply K8.Annulus.EightAnnulus.ofNeighbors C T.count e stars header (switchFrame frame m.owners)
    (fun i=>T.site (m.apply i)) (K8.Annulus.EightAnnulus.Layout.mapped_owner T.site frame bind m)
  intro f
  have count : stars.size=e.stars := of_decide_eq_true (Bool.and_eq_true_iff.mp header).1
  let i : Fin stars.size := ⟨f.val,count.symm ▸ f.isLt⟩
  exact paid B fits m stars[i.val]! (List.all_eq_true.mp actual i (List.mem_finRange _))

end
end DiskCovering.N25.Lower.B15.NonWheel.PhysicalGraph
