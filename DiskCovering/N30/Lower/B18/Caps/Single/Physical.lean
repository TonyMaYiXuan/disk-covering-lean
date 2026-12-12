module

public import DiskCovering.N30.Lower.B18.Caps.Single.Frame
meta import DiskCovering.N30.Lower.B18.Caps.Single.Frame

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.Single.B18Actual.OneCap.Physical
open DiskCovering.N30.Lower.B18.Caps.B18Actual.OneCap (deep ports)
open Planar.B18Actual (TenFacts)

open DiskCovering.N30.Lower.B18.Caps.Single.B18Actual.OneCap.Frame K10.B18Actual.TenOuter DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical

def active (t : Fin 10) := Finset.univ.erase t
def fan (A : Finset (Fin 10)) (p q : Fin 10) := {p,q} ∪ (Planar.B18Actual.ArcOrder.arc A p q).toFinset
def pattern (t p q : Fin 10) : Finset (Finset Site) :=
  let A:=active t
  (K10.Bare.B18Actual.BareGrammar.rows A (fan A p q) (fan A q p) ∅).image (Finset.image Sum.inr)

private theorem no_double : ∀t : Fin 10,DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts (active t)=∅ := by native_decide

private theorem available : ∀t p q : Fin 10, p≠q → p∈active t → q∈active t →
    (fan (active t) p q).card=5 → (fan (active t) q p).card=6 →
    ∃ (m : Fin 5) (s : Fin 10) (r : Bool),pattern t p q=DiskCovering.N30.Lower.B18.Caps.Single.B18Actual.OneCap.Frame.original m s r := by native_decide

private theorem both_sides : ∀p q v : Fin 10, p≠q → v≠p → v≠q →
    Planar.B18Actual.ActiveCycle.between p q v ∨ Planar.B18Actual.ActiveCycle.between q p v := by native_decide

theorem fan_complete (A X Y : Finset (Fin 10)) (p q : Fin 10) (pq : p≠q)
    (union : X∪Y=A) (ports : X∩Y={p,q})
    (left : ∀v∈Planar.B18Actual.ArcOrder.arc A p q,v∈X) (right : ∀v∈Planar.B18Actual.ArcOrder.arc A q p,v∈Y) :
    X=fan A p q := by
  have endpoint (v : Fin 10) (h : v=p ∨ v=q) : v∈X∩Y:=by
    rw [ports];simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  have ep:=endpoint p (Or.inl rfl)
  have eq:=endpoint q (Or.inr rfl)
  have pa : p∈A:=union ▸ Finset.mem_union_left _ (Finset.mem_inter.mp ep).1
  have qa : q∈A:=union ▸ Finset.mem_union_left _ (Finset.mem_inter.mp eq).1
  have ab:=(Planar.B18Actual.ArcOrder.walk (Or.inl rfl) A p q pa qa pq).2
  have ba:=(Planar.B18Actual.ArcOrder.walk (Or.inl rfl) A q p qa pa pq.symm).2
  ext v
  simp only [fan,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset]
  constructor
  · intro vx
    by_cases endpt : v=p ∨ v=q
    · exact Or.inl endpt
    · have va : v∈A:=union ▸ Finset.mem_union_left _ vx
      obtain ⟨vp,vq⟩:=not_or.mp endpt
      rcases both_sides p q v pq vp vq with a|b
      · exact Or.inr ((ab v).mpr ⟨va,a⟩)
      · have inside:=Finset.mem_inter.mpr ⟨vx,right v ((ba v).mpr ⟨va,b⟩)⟩
        rw [ports,Finset.mem_insert,Finset.mem_singleton] at inside
        exact (endpt inside).elim
  · rintro (endpt|on)
    · exact (Finset.mem_inter.mp (endpoint v endpt)).1
    · exact left v on

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include whole hb in
/-- On the actual two deep sites their five and six shell neighbours meet at the
two actual ports. Their union misses exactly the true cap tip, and the remaining
positive cycle fixes both deep fans up to a single dihedral marking. -/
theorem chart (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (dx : (neighbors M.diagram.center x).card=6) (dy : (neighbors M.diagram.center y).card=7) :
    ∃ (m : Fin 5) (s : Fin 10) (r : Bool),DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y=DiskCovering.N30.Lower.B18.Caps.Single.B18Actual.OneCap.Frame.original m s r := by
  let A:=Planar.B18Actual.ActiveCycle.labels M P hk x y
  let X:=Planar.Deep.B18Actual.DeepArcs.near M P hk x
  let Y:=Planar.Deep.B18Actual.DeepArcs.near M P hk y
  have u : X∪Y=A:=Planar.Deep.B18Actual.DeepArcs.cover M P hk x y
  have xcount:=Planar.Deep.B18Actual.DeepArcs.source_count M P hk whole pair edge
  have ycount:=Planar.Deep.B18Actual.DeepArcs.source_count M P hk whole (pair.trans (Finset.pair_comm x y)) edge.symm
  have cx : X.card=5:=by change (Planar.Deep.B18Actual.DeepArcs.near M P hk x).card=5;omega
  have cy : Y.card=6:=by change (Planar.Deep.B18Actual.DeepArcs.near M P hk y).card=6;omega
  have meet : (X∩Y).card=2:=Planar.Deep.B18Actual.DeepArcs.ports M P hk whole pair edge
  have count:=Finset.card_union_add_card_inter X Y
  rw [u,meet,cx,cy] at count
  have minus:=Finset.card_sdiff_of_subset (Finset.subset_univ A)
  have one : (Finset.univ\A).card=1:=by rw [minus,Finset.card_univ,Fintype.card_fin];omega
  obtain ⟨t,miss⟩:=Finset.card_eq_one.mp one
  have exactA : A=active t:=by
    ext j
    have h : j∉A ↔ j=t:=by
      have iff:=Finset.ext_iff.mp miss j
      simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_singleton] using iff
    simpa [active] using not_congr h
  have span:=(DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1
  obtain ⟨p,q,pq,ends,left,right⟩:=Planar.Deep.B18Actual.DeepArcs.original_fans M P hk (Or.inl rfl) hm (Or.inr hb) span whole pair edge
  have xfan:=fan_complete A X Y p q pq u ends left right
  have yfan:=fan_complete A Y X q p pq.symm ((Finset.union_comm Y X).trans u)
    ((Finset.inter_comm Y X).trans (ends.trans (Finset.pair_comm p q))) right left
  have pA : p∈A:=u ▸ Finset.mem_union_left _ (Finset.mem_inter.mp
    (show p∈X∩Y by rw [ends];simp)).1
  have qA : q∈A:=u ▸ Finset.mem_union_left _ (Finset.mem_inter.mp
    (show q∈X∩Y by rw [ends];simp)).1
  have diag : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapPhysical.diagonal M P hk x y=∅:=by
    unfold DiskCovering.N30.Lower.B18.Caps.B18Actual.CapPhysical.diagonal
    change (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A).filter _=∅
    rw [exactA,no_double];simp
  rw [exactA] at xfan yfan pA qA
  obtain ⟨m,s,r,form⟩:=available t p q pq pA qA (xfan ▸ cx) (yfan ▸ cy)
  refine ⟨m,s,r,?_⟩
  change (K10.Bare.B18Actual.BareGrammar.rows A X Y _).image _=_
  rw [exactA,xfan,yfan,diag]
  exact form

include hb hk in
/-- Unconditional within the degree-(6,7) no-ear, at-most-two-width layer:
no numbered model, admissible word, priced placement or cap marking is supplied. -/
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (dx : (neighbors M.diagram.center x).card=6) (dy : (neighbors M.diagram.center y).card=7)
    (zero : ears D=0) (small : ∀i,B15.PositiveCells.ShellFan.width M P whole i≤2) : False := by
  obtain ⟨m,s,r,center⟩:=chart M P hk whole hb x y hm pair edge dx dy
  exact DiskCovering.N30.Lower.B18.Caps.Single.B18Actual.OneCap.Frame.excluded M P hk whole hb x y hm pair edge m s r center zero small

include hb in
/-- A surviving no-ear original disk with one triangular cap and a degree-six
deep site must have a run of at least three original SOO ports. Both deep
sites and their order are recovered from the actual diagram. -/
theorem forced_receiver (hm : M.diagram.m=30) (ten : TenFacts M P) (zero : ears D=0)
    (one : (shellTriangles D).card=1)
    (six : ∃d∈deepSites M.diagram.center,(neighbors M.diagram.center d).card=6) :
    ∃i,B15.PositiveCells.ShellFan.width M P whole i≥3 := by
  by_contra! small
  obtain ⟨a,b,ne,pair,_⟩:=ten.deep
  have edge:=(K10.B18Actual.TenPorts.physical_ports M hm hb whole ne pair).1
  obtain ⟨u,v,_,_,_,sum,order⟩:=K10.B18Actual.TenPorts.degree_census M hm hb P whole ten.size ne pair
  have total : (neighbors M.diagram.center a).card+(neighbors M.diagram.center b).card=13:=by
    rcases order with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have widths : ∀i,B15.PositiveCells.ShellFan.width M P whole i≤2:=fun i=>by have h:=small i;omega
  obtain ⟨d,on,high⟩:=six
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at on
  rcases on with da|db
  · rw [da] at high
    exact excluded M P ten.size whole hb a b hm pair edge high (by omega) zero widths
  · rw [db] at high
    exact excluded M P ten.size whole hb b a hm (pair.trans (Finset.pair_comm a b)) edge.symm high (by omega) zero widths

end
end DiskCovering.N30.Lower.B18.Caps.Single.B18Actual.OneCap.Physical
