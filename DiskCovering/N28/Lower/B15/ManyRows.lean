module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion
public import DiskCovering.N28.Lower.B15.ManyAreas

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManyRows
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius)
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Classification
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open B16.LowDegree.UnmarkedRing Classification.AnnularReading Classification.OneDeepPatch
open DiskCovering.N28.Lower.B15.ManyChart (Node Tile)
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
open DiskCovering.N28.Lower.B15.ManyShapes Geometry.Basic.OrthogonalPhase
open scoped BigOperators

def first (k : Nat) (s : Shape) := 30+k+deepCount s
def before (k : Nat) (s : Shape) (a : Site) := if a.val<30+k then a else siteAt (a.val-deepCount s)
def rods {k : Nat} (g : Fin k→Nat) (s : Shape) (a b : Site) : Prop :=
  (b.val<30+k ∧ (a.val<15 ∨ (first k s≤a.val ∧ a.val<first k s+15+k)) ∧ Classification.AnnularRodRows.rod 15 g (before k s a) b) ∨
  (first k s+15+k≤a.val ∧ ∃ l∈((ends k s)[a.val-(first k s+15+k)]?).toList,∃ x∈l,b=DiskCovering.N28.Lower.B15.ManyNodes.site x)
instance {k : Nat} (g : Fin k→Nat) (s : Shape) (a b : Site) : Decidable (rods g s a b) :=by unfold rods; infer_instance

def test {k : Nat} (g : Fin k→Nat) (s : Shape) : Charge→Bool
  | .rod a b _ l => decide (l=1 ∧ rods g s a b)
  | .diagonal a _ => decide (a.val<15)
  | .lowerArea p _ _ => decide (p=DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.cycle 0 15)
  | .upperArea p _ c => decide
      ((p=DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.cycle 15 15 ∧ c=39*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-67/250) ∨
       (p=DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.cycle 30 k ∧ c=(24-(k:ℚ))*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap) ∨
       ∃ e∈cuts k s,p=emitted k s e ∧ c=(e.count:ℚ)*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap)
  | _ => false

open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {k : Nat} [NeZero k] {rev : Bool} (S : Reading k A.rim.size rev) (O : Reading 15 C.count rev)
variable (L : DiskCovering.N28.Lower.B15.ManyChart.FrameSites S) (M : Mark)

def supported (l : List Node) := ∃ f : VoronoiFace d,∀ x∈l,L.T.node (place k M x)∈f.val
def witness (l : List Node) : Point := if hl : supported S L M l then reflected rev hl.choose.witness else (0,0)
def point (a : Site) :=
  if a.val<30+k then Classification.AnnularRodRows.point A S O a
  else if a.val<first k M.shape then DiskCovering.N28.Lower.B15.ManyAreas.original L (moveSite k M a)
  else if a.val<first k M.shape+15+k then Classification.AnnularRodRows.point A S O (before k M.shape a)
  else match (ends k M.shape)[a.val-(first k M.shape+15+k)]? with
    | some l=>witness S L M l | none=>(0,0)

theorem coordinates (limit : k+deepCount M.shape≤13) (a : Site) (ha : legitimate k M.shape a) :
    point S O L M a=DiskCovering.N28.Lower.B15.ManyAreas.original L (moveSite k M a) :=by
  obtain ⟨lo,hi⟩:=ha
  by_cases small : a.val<30+k
  · let j : Fin k:=⟨a.val-30,by omega⟩
    have eq : a=siteAt (30+j.val):=by apply Fin.ext; dsimp [siteAt,j,Fin.ofNat]; rw [Nat.mod_eq_of_lt (by have:=a.isLt; omega)]; omega
    have nodeEq : node (a.val-30)=DiskCovering.N28.Lower.B15.ManyChart.sh j:=rfl
    have val : (node (a.val-30)).val=a.val-30:=Nat.mod_eq_of_lt (by omega)
    rw [point,ite_eq_left small,moveSite,DiskCovering.N28.Lower.B15.ManyAreas.at_node,place,ite_eq_left (by rw [val]; omega),nodeEq,L.onShell,eq]
    exact Classification.AnnularRodRows.rim A S O (by omega) j
  · simp [point,small,show a.val<first k M.shape by exact hi]

omit [NeZero k] in
private theorem hub_supported (good : safe k M L.T.patch=true) {l : List Node} (hl : l∈ends k M.shape) :
    (∀ x∈l,x.val<k+deepCount M.shape) ∧ supported S L M l:=by
  obtain ⟨bounds,hit⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).1 l hl)
  obtain ⟨t,ht,leg⟩:=List.any_eq_true.mp hit
  have ins : t∈L.T.patch:=DiskCovering.N28.Lower.B15.ManyNodes.series_set L.T.patch ▸ List.mem_toFinset.mpr ht
  let f : VoronoiFace d:=⟨L.T.push t,(Finset.mem_filter.mp (Finset.mem_filter.mp ins).2).1⟩
  refine ⟨fun x hx=>of_decide_eq_true (List.all_eq_true.mp bounds x hx),f,?_⟩
  exact fun x hx=>Finset.mem_map.mpr ⟨_,of_decide_eq_true (List.all_eq_true.mp leg x hx),rfl⟩

theorem legs (hn : NormalizedCover d upperRadius) (H : Faces A S O)
    (limit : k+deepCount M.shape≤13) (good : safe k M L.T.patch=true) {a b : Site}
    (ok : rods (fun j=>A.advance (S.map j)) M.shape a b) :
    sqDist (point S O L M a) (point S O L M b)≤upperRadius^2:=by
  rcases ok with ⟨b0,ar,ab⟩|⟨lo,l,hl,x,hx,rfl⟩
  · have h:=Classification.AnnularRodRows.leg A S O H hn (before k M.shape a) b ab
    rw [point,point,ite_eq_left b0]
    rcases ar with sm|⟨_,hi⟩
    · simpa [before,show a.val<30+k by omega] using h
    · have bound : 30+k≤first k M.shape:=by unfold first; omega
      simp only [show ¬a.val<30+k by omega,ite_false,show ¬a.val<first k M.shape by omega,hi,ite_true]
      exact h
  · cases eq : (ends k M.shape)[a.val-(first k M.shape+15+k)]? with
    | none=>simp [eq] at hl
    | some real=>
      have same : l=real:=by simpa [eq] using hl
      subst real
      obtain ⟨bounds,sup⟩:=hub_supported S L M good (List.mem_of_getElem? eq)
      have ix : (DiskCovering.N28.Lower.B15.ManyNodes.site x).val=30+x.val:=Nat.mod_eq_of_lt (by have:=x.isLt; omega)
      have legit : legitimate k M.shape (DiskCovering.N28.Lower.B15.ManyNodes.site x):=by unfold legitimate; rw [ix]; have:=bounds x hx; omega
      rw [coordinates S O L M limit _ legit,moveSite,DiskCovering.N28.Lower.B15.ManyAreas.at_node,ix,
        show node (30+x.val-30)=x by apply Fin.ext; simp [node,Fin.ofNat,Nat.mod_eq_of_lt x.isLt]]
      have base : 30+k≤first k M.shape:=by unfold first; omega
      rw [point,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),eq]
      change sqDist (witness S L M l) (reflected rev (d (L.T.node (place k M x)))) ≤ upperRadius^2
      have value : witness S L M l = reflected rev sup.choose.witness := dite_eq_left sup
      rw [value, reflected_distance]
      exact cell_distance_le hn.covering (sup.choose.witness_mem hn.no_three_collinear _ (sup.choose_spec x hx))

private theorem same_cycle {arcs : List Arc}
    (small : ∀ e∈arcs,e.i.val<30+k ∧ e.j.val<30+k) :
    area arcs (point S O L M)=area arcs (Classification.AnnularRodRows.point A S O):=by
  unfold area
  congr 2
  apply List.map_congr_left
  intro e he
  simp only [point,(small e he).1,(small e he).2,ite_true]

theorem physical (size : k=10 ∨ k=11) (h15 : C.count=15) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    {z : Fin 28} (zi : z∉unitBoundaryCells d)
    (small : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) (H : Faces A S O) (limit : k+deepCount M.shape≤13) (good : safe k M L.T.patch=true)
    {q : Charge} (ok : test (fun j=>A.advance (S.map j)) M.shape q=true) : q.Physical (point S O L M):=by
  have radius : (U : ℝ) = upperRadius := rfl
  cases q with
  | rod a b n l=>
    obtain ⟨rfl,h⟩:=of_decide_eq_true (p:=l=1 ∧ rods _ M.shape a b) ok
    simpa [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical,DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,radius] using legs S O L M hn H limit good h
  | diagonal a w=>
    have sm : a.val<15:=of_decide_eq_true ok
    have h:=Classification.AnnularRodRows.physical A S O (by omega) h15 hu.le hn H (.diagonal a w) (decide_eq_true sm)
    change sqNorm (Classification.AnnularRodRows.point A S O a) = 1 at h
    change sqNorm (point S O L M a)=1
    simpa only [point, ite_eq_left (show a.val<30+k by omega)] using h
  | lowerArea p u c=>
    obtain rfl:=of_decide_eq_true (p:=p=DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.cycle 0 15) ok
    have ax (j : Fin 15) : point S O L M (siteAt j.val)=reflected rev (C.switch (O.edge j)):=by
      have small : (siteAt j.val).val<30+k:=by simp [siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show j.val<86 by omega)]; omega
      simpa [point,small] using Classification.AnnularRodRows.anchor A S O (by omega) j
    obtain ⟨g,lo,tot,read⟩:=B16.LowDegree.UnmarkedRing.Layout.anchor_winding O _ ax hn
    exact ⟨g,lo,tot,fun j=>(read j).1⟩
  | upperArea p w c=>
    rcases of_decide_eq_true (p:=(p=DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.cycle 15 15 ∧ c=39*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-67/250) ∨
      (p=DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.cycle 30 k ∧ c=(24-(k:ℚ))*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap) ∨
      ∃ e∈cuts k M.shape,p=emitted k M.shape e ∧ c=(e.count:ℚ)*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap) ok with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨e,he,rfl,rfl⟩
    · change area _ _≤_
      rw [same_cycle S O L M (by rcases size with rfl|rfl <;> decide),Classification.AnnularRodRows.cycle_area A S O _ (Classification.AnnularRodRows.owner A S O (by omega)),
        area_read O (fun j=>d (C.owner j))]
      simp only [←(boundary_next_eq_finRotate C), radius]
      push_cast
      have h:=B16.StarArea.owner_budget_faces C hn 39 (by omega) zi small
      have cap : 3 * Real.sqrt 3 / 4 * upperRadius^2 ≤
          (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap : ℝ) * upperRadius^2 :=
        mul_le_mul_of_nonneg_right B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg upperRadius)
      dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.A] at h
      linarith only [h,cap,sq_nonneg upperRadius]
    · change area _ _≤_
      rw [same_cycle S O L M (by rcases size with rfl|rfl <;> decide)]
      let p:=DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.cycle 30 k
      have ok' : Classification.AnnularRodRows.test 15 (fun j=>A.advance (S.map j)) (.upperArea p w ((24-(k:ℚ))*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap))=true:=by
        apply decide_eq_true
        right
        refine ⟨rfl, ?_⟩
        have same : DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap = Classification.AnnularRodRows.areaCap := by decide +kernel
        rw [same]
        norm_num
      exact Classification.AnnularRodRows.physical A S O (by omega) h15 hu.le hn H _ ok'
    · change area _ _≤_
      rw [radius]
      push_cast
      exact DiskCovering.N28.Lower.B15.ManyAreas.cut L hn M good _ (coordinates S O L M limit) e he
  | _ => simp only [test, Bool.false_eq_true] at ok

end
end DiskCovering.N28.Lower.B15.ManyRows
