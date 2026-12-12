module

public import DiskCovering.N27.Lower.B17.RingArea.Bundle02
meta import DiskCovering.N27.Lower.B17.RingArea.Bundle02
public import DiskCovering.N27.Lower.B17.RingArea.ActualSector
meta import DiskCovering.N27.Lower.B17.RingArea.ActualSector

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (cross length)

open DiskCovering.N27.Lower.Classification.OuterFanGrammar DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedTriangle DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedDisk DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators

def ownerSides (n : Nat) : Finset (Fin n × Fin n) :=
  (FanArea.boundary n).filter (fun e => 0<e.1.val ∧ 0<e.2.val)

def fanMarkCheck {n : Nat} (g : Faces n) : Bool :=
  decide ((ownerSides n).card=n-2 ∧ ownerSides n ⊆ allEdges g FanArea.edges) &&
    g.checkAll (fun t => decide (¬ ((t.1,t.2.1)∈ownerSides n ∧
      (t.2.1,t.2.2)∈ownerSides n ∧ (t.2.2,t.1)∈ownerSides n)))

private theorem marked_catalog :
    (catalog 3).checkAll fanMarkCheck=true ∧ (catalog 4).checkAll fanMarkCheck=true ∧
    (catalog 5).checkAll fanMarkCheck=true ∧ (catalog 6).checkAll fanMarkCheck=true ∧
    (catalog 7).checkAll fanMarkCheck=true := by native_decide

theorem fan_bound {n : Nat} (hn : 3≤n ∧ n≤7) (g : Faces n) (hg : g∈catalog n)
    (z : Fin n → Point) (r : ℝ) (p : Price)
    (hubs : ∀ t∈g, ∃ v, sqDist v (z t.1)≤r^2 ∧ sqDist v (z t.2.1)≤r^2 ∧ sqDist v (z t.2.2)≤r^2) :
    (∑ e∈FanArea.boundary n, cross (z e.1) (z e.2)/2) -
      coeff p/4*(∑ e∈ownerSides n,sqDist (z e.1) (z e.2)) ≤ ((n-2:Nat):ℝ)*intercept p*r^2 := by
  obtain ⟨hc,hf⟩ := Bool.and_eq_true_iff.mp (FanArea.checked hn g hg)
  obtain ⟨card,bnd⟩ := (of_decide_eq_true hc : g.card=n-2 ∧ _)
  have marks : (catalog n).checkAll fanMarkCheck=true := by
    rcases marked_catalog with ⟨a,b,c,d,e⟩
    obtain ⟨hlo,hhi⟩ := hn
    interval_cases n
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
  obtain ⟨hm,hn3⟩ := Bool.and_eq_true_iff.mp ((Finset.checkAll_eq_true _ _).mp marks g hg)
  obtain ⟨mc,ms⟩ := (of_decide_eq_true hm : (ownerSides n).card=n-2 ∧ _)
  have atFace := (Finset.checkAll_eq_true _ _).mp hf
  have hh := MarkedDisk.polygon g id z (ownerSides n) p r
    (fun t ht => of_decide_eq_true (Bool.and_eq_true_iff.mp (atFace t ht)).1)
    (fun t ht u hu e he he' =>
      (of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp
        ((Finset.checkAll_eq_true _ _).mp (Bool.and_eq_true_iff.mp (atFace t ht)).2 u hu) e he)) he')
    ms (fun t ht => of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp hn3 t ht)) hubs
  change (∑ e∈boundaryEdges g FanArea.edges,cross (z e.1) (z e.2)/2) -
      coeff p/4*(∑ e∈ownerSides n,sqDist (z e.1) (z e.2)) ≤ cap g.card (ownerSides n).card p*r^2 at hh
  rw [bnd,card,mc] at hh
  unfold cap at hh
  linarith only [hh]

def ownerChain (w : List Nat) (j : Nat) : List Arm :=
  let h := (w.take j).sum
  (List.range (w.getD j 0)).map (fun t => (.owner (oi (h+t)),.owner (oi (h+(t+1)))))

def numericSides (n : Nat) : Finset (Nat × Nat) :=
  (ownerSides n).image (fun e => (e.1.val,e.2.val))

private theorem consecutive_small : ∀ n : Fin 8, 3≤n.val →
    numericSides n.val = (Finset.range (n.val-2)).image (fun t => (t+1,t+2)) := by native_decide

theorem original_fan_marks {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (j : Nat) (hj : j<P.word.length) (hd : 0<P.word.getD j 0) (p : Price) :
    area (sectorBoundary P.word j) (point P hc)/2 -
      coeff p/4*distances (ownerChain P.word j) (point P hc) ≤
      (P.word.getD j 0 : ℝ)*intercept p*C.coveringRadius^2 := by
  classical
  have len : P.word.length = P.D.size := Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f
  let i : Fin P.D.size := ⟨j,len ▸ hj⟩
  have eqv : widthAt P i=P.word.getD j 0 := width_eq P i
  let n := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count C P.D P.L (P.A.sectorIndex i)
  have en : n=P.word.getD j 0+2 := by change 1+(widthAt P i+1)=_; omega
  have hn : 3≤n ∧ n≤7 := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count_bounds C P.D P.L (P.A.sectorIndex i) P.hp (by change 0<widthAt P i; omega)
  obtain ⟨g,hg,real⟩ := sector_original P hc i (by omega)
  let z (t : Nat) := point P hc (sectorPort P.word j t)
  have bd := fan_bound hn g hg (fun t => z t.val) C.coveringRadius p (fun t ht => by
    obtain ⟨v,hv⟩ := real t ht
    exact ⟨v,(hv _ (by simp)).1,(hv _ (by simp)).1,(hv _ (by simp)).1⟩)
  let cost (e : Nat×Nat) := sqDist (z e.1) (z e.2)
  have ids := consecutive_small (⟨n,by omega⟩ : Fin 8) hn.1
  have vv : Function.Injective (fun e : Fin n×Fin n => (e.1.val,e.2.val)) := by
    intro a b he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  have ds : (∑ e∈ownerSides n,cost (e.1.val,e.2.val))=
      distances (ownerChain P.word j) (point P hc) := by
    change (∑ e∈ownerSides n,cost ((fun a : Fin n×Fin n => (a.1.val,a.2.val)) e))=_
    calc
      _ = ∑ e∈numericSides n,cost e := (Finset.sum_image (fun a _ b _ h => vv h)).symm
      _ = ∑ t∈Finset.range (n-2),cost (t+1,t+2) := by
        rw [ids,Finset.sum_image]
        exact fun a _ b _ h => by have := congrArg Prod.fst h; omega
      _ = _ := by
        simp only [distances,ownerChain,List.map_map,Function.comp_def,sum_range,en,Nat.add_sub_cancel]
        simp [cost,z,sectorPort,certificateSum]
  have ars : (∑ e∈FanArea.boundary n,cross (z e.1.val) (z e.2.val)/2)=
      area (sectorBoundary P.word j) (point P hc)/2 := by
    rw [FanArea.boundary,Finset.sum_image]
    · rw [←Finset.sum_div]
      change (∑ i : Fin n, cross (z i.val) (z (finRotate n i).val)) / 2 = _
      simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => cross (z t) (z ((t + 1) % n))) n]
      simp only [area,sectorBoundary,List.map_map,Function.comp_def,←en,sum_range,z]
    · exact fun a _ b _ h => congrArg Prod.fst h
  change (∑ e∈FanArea.boundary n,cross (z e.1.val) (z e.2.val)/2) -
    coeff p/4*(∑ e∈ownerSides n,cost (e.1.val,e.2.val)) ≤ ((n-2:Nat):ℝ)*intercept p*C.coveringRadius^2 at bd
  simpa only [ds,ars,en,Nat.add_sub_cancel] using bd

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
