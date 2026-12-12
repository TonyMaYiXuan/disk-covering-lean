module

public import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing
public import DiskCovering.N28.Lower.B17.K10.PortShape

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenPortShape
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle)
open DiskCovering.N28.Lower.B17.K10.TenChart DiskCovering.N28.Lower.B17.K10.TenOrientation
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Classification.ActualCentral B16.Classification.ActualCentral Classification.AnnularReading
open Classification.OneDeepPatch (chart)
open Geometry.Basic.OrthogonalPhase
open Classification.OrientedPatch (patch outerArea)
open B16.LowDegree.ElevenShell.StarExclusion (triangleCap)
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} {r : Bool}
variable (S : Reading 10 A.rim.size r) (O : Reading 17 C.count r) (D : deepSites d={A.root.val})
variable (s : Spec)

def family (ls : List Triple):Finset Tile:=(ls.map corners).toFinset

private theorem cone_area (B : Balanced (chart S D).patch) (use : usable (chart S D).patch s) {t : Triple}
    (ht:t∈s.fixed) :
    area (cone t) (assignment S O D s)= -integral S D (corners t) :=by
  have physical:=use.2 t ht
  obtain ⟨_,ab,ac,bc⟩:=B.1 _ physical.1
  rw [physical.2] at ab ac bc
  have h1 : (t.1,t.2.1)≠(t.2.1,t.2.2):=fun e=>ab (congrArg Prod.fst e)
  have h2 : (t.1,t.2.1)≠(t.2.2,t.1):=fun e=>ac (congrArg Prod.fst e)
  have h3 : (t.2.1,t.2.2)≠(t.2.2,t.1):=fun e=>bc (congrArg Prod.fst e)
  have aa:=at_node S O D s ht (show t.1∈labels t by simp [labels])
  have bb:=at_node S O D s ht (show t.2.1∈labels t by simp [labels])
  have cc:=at_node S O D s ht (show t.2.2∈labels t by simp [labels])
  simp only [area,cone,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,aa,bb,cc,
    Classification.OrientedPatch.integral,physical.2,Classification.OrientedPatch.edges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,h1,h2,h3,
    not_false_eq_true,or_self,Finset.sum_singleton,Int.cast_neg,Int.cast_one]
  ring

private theorem shellArea : area (cycle 34 10) (assignment S O D s)=outerArea A:=by
  have same (i : Fin 10) : assignment S O D s (siteAt (34+i.val))=
      reflected r (d (A.rim.vertex (S.map i))) :=by
    rw [low S O D s _ (by have:=i.isLt; simp [siteAt,Fin.ofNat]; omega)]
    exact Classification.AnnularRodRows.rim A S O (by decide) i
  rw [B16.LowDegree.UnmarkedRing.Layout.cycle_points _ _ same,area_read S (fun j => d (A.rim.vertex j))]; rfl

private theorem subtract_area (B : Balanced (chart S D).patch) (use : usable (chart S D).patch s)
    (ls : List Triple) (sub : ∀t∈ls,t∈s.fixed) (nd : (ls.map corners).Nodup) :
    area (subtract ls) (assignment S O D s)=outerArea A-∑ f∈family ls,integral S D f :=by
  have aux (l : List Triple) (inside : ∀t∈l,t∈s.fixed) (unique : (l.map corners).Nodup) :
      area (l.flatMap cone) (assignment S O D s)= -(∑ f∈family l,integral S D f) :=by
    induction l with
    | nil=>simp [area,family]
    | cons a l ih=>
      obtain ⟨fresh,unique'⟩:=List.nodup_cons.mp unique
      have dis : corners a∉family l:=by simpa [family] using fresh
      rw [List.flatMap_cons,B16.LowDegree.PortBalance.area_append,cone_area S O D s B use (inside a (by simp)),
        ih (fun t ht=>inside t (by simp [ht])) unique']
      have cons : family (a::l) = insert (corners a) (family l) := by simp [family]
      rw [cons]
      rw [Finset.sum_insert dis]; ring
  rw [subtract,B16.LowDegree.PortBalance.area_append,shellArea S O D s,aux ls sub nd]; ring

private theorem unchanged (v : List Arc) (safe:∀ e∈v,e.i.val<44 ∧ e.j.val<44) :
    area v (assignment S O D s)=area v (Classification.AnnularRodRows.point A S O):=by
  unfold area; congr 2
  apply List.map_congr_left
  intro e he
  rw [low S O D s _ (safe e he).1,low S O D s _ (safe e he).2]

private theorem bounded : (∀ e∈cycle 0 17,e.i.val<44 ∧ e.j.val<44) ∧
    (∀ e∈cycle 17 17,e.i.val<44 ∧ e.j.val<44) ∧ (∀ e∈cycle 34 10,e.i.val<44 ∧ e.j.val<44) :=by decide +kernel

theorem paid (h17 : C.count=17) (h10 : A.rim.size=10) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (H : Faces A S O)
    (degree : 4≤(neighbors d A.root.val).card ∧ (neighbors d A.root.val).card≤8)
    (B : Balanced (chart S D).patch) (use : usable (chart S D).patch s)
    (value:s.saving≤DiskCovering.N28.Lower.B17.K10.TenPortBudget.saved (neighbors d A.root.val).card)
    (q : Charge) (h : shape s (fun i=>A.advance (S.map i)) q=true) :
    q.Physical (assignment S O D s) :=by
  have Q := DiskCovering.N28.Lower.B17.K10.TenChart.full S D h17
  have saving : (s.saving:ℝ)≤(DiskCovering.N28.Lower.B17.K10.TenPortBudget.saved (neighbors d A.root.val).card:ℝ):=by exact_mod_cast value
  have hz : A.root.val∈deepSites d := by simp [D]
  have lo := DiskCovering.N28.Lower.B17.StarLoss.patch A h17 Q hn hz degree.1 (by omega)
  have loss : (s.saving:ℝ)*upperRadius^2≤DiskCovering.N28.Lower.B17.AnnularDeficit.deficit A :=
    (mul_le_mul_of_nonneg_right saving (sq_nonneg _)).trans (by simpa [DiskCovering.N28.Lower.B17.K10.TenPortBudget.saved,DiskCovering.N28.Lower.B17.DegreePrice.saving] using lo)
  have base := DiskCovering.N28.Lower.B17.AnnularDeficit.paid A S O h17 (by decide) Q hn hu.le H s.saving loss
  have inside (l : List Triple) (sub : ∀t∈l,t∈s.fixed) : family l⊆(chart S D).patch:=by
    intro f hf; obtain ⟨t,ht,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hf)
    exact (use.2 _ (sub t ht)).1
  have radiusEq : (U:ℝ) = upperRadius := by norm_num [U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]
  cases q with
  | rod a c w l=>
    obtain ⟨len,leg⟩:=Bool.and_eq_true_iff.mp h
    obtain rfl:=of_decide_eq_true (p:=l=1) len
    simpa only [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical,DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,radiusEq,Rat.cast_one,one_mul] using physical_leg S O D s hn H use a c
      ((Bool.or_eq_true_iff.mp leg).imp of_decide_eq_true id)
  | diagonal a w=>
    change sqNorm (assignment S O D s a)=1
    have small:a.val<17:=of_decide_eq_true h
    rw [low S O D s _ (by omega)]
    exact base (.diagonal a w) (Bool.or_eq_true_iff.mpr (Or.inl h))
  | lowerArea as w c=>
    have eq : as=cycle 0 17:=of_decide_eq_true h
    obtain rfl:=eq
    obtain ⟨g,gn,ang,eg⟩:=base (.lowerArea (cycle 0 17) w c) (Bool.or_eq_true_iff.mpr (Or.inl h))
    refine ⟨g,gn,ang,fun j=>?_⟩
    have small:=bounded.1 _ (List.getElem_mem j.isLt)
    rw [low S O D s _ small.1,low S O D s _ small.2]; exact eg j
  | upperArea as w c=>
    rcases of_decide_eq_true (p:=(_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)) h with e|e|e|e
    · obtain ⟨rfl,rfl⟩:=e
      change area _ _≤_
      rw [unchanged S O D s _ bounded.2.1]
      exact base (.upperArea (cycle 17 17) w (37*triangleCap-s.saving))
        (Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (Or.inl ⟨rfl,rfl⟩))))
    · obtain ⟨rfl,rfl⟩:=e
      change area _ _≤_
      rw [unchanged S O D s _ bounded.2.2]
      exact base (.upperArea (cycle 34 10) w (10*triangleCap-s.saving))
        (Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (Or.inr ⟨rfl,by norm_num [triangleCap, DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap]⟩))))
    · obtain ⟨rfl,rfl⟩:=e
      let l:=pure s
      have sub : ∀ t∈l,t∈s.fixed:=fun t ht=>(List.mem_filter.mp ht).1
      have nd : (l.map corners).Nodup:=List.Nodup.sublist (List.filter_sublist.map corners) use.1
      have count : (family l).card=l.length:=by simpa [family] using List.toFinset_card_of_nodup nd
      have onlyShell (f : Tile) (hf:f∈family l) : (10:Node)∉f:=by
        obtain ⟨t,ht,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hf)
        exact of_decide_eq_true (List.mem_filter.mp ht).2
      have cash:=DiskCovering.N28.Lower.B17.K10.TenPortBudget.shell_remainder S D h17 h10 hu hn hp degree (inside l sub) onlyShell B
      rw [count] at cash
      change area (subtract l) _ ≤ _
      rw [subtract_area S O D s B use l sub nd]
      push_cast
      rw [radiusEq]
      have capEq : (triangleCap:ℝ) = 129903810568 / 10^11 := by norm_num [triangleCap]
      rw [←capEq]
      exact cash.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left saving _) (sq_nonneg _))
    · obtain ⟨rfl,rfl⟩:=e
      have count : (family s.fixed).card=s.fixed.length:=by simpa [family] using List.toFinset_card_of_nodup use.1
      have cash:=DiskCovering.N28.Lower.B17.K10.TenPortBudget.remainder S D h17 h10 hn (inside s.fixed (fun _ h=>h)) B
      rw [count] at cash
      change area (subtract s.fixed) _≤_
      rw [subtract_area S O D s B use _ (fun _ h=>h) use.1]
      push_cast
      rw [radiusEq]
      have capEq : (triangleCap:ℝ) = 129903810568 / 10^11 := by norm_num [triangleCap]
      rwa [←capEq]
  | _=>simp [shape,Classification.AnnularRodRows.test] at h

end
end DiskCovering.N28.Lower.B17.K10.TenPortShape
