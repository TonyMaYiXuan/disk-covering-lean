module

public import DiskCovering.N28.Lower.B17.K9.Ports

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K9.NineUnmarked
open Root (upperRadius)
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Energy.Area.Network
open Classification.AnnularReading DiskCovering.N28.Lower.B17.K9.NineBodies
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle siteAt triangleCap)
open Geometry.Basic.OrthogonalPhase
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} {r : Bool}
variable {S : Reading 9 A.rim.size r} (X : Chart S) (p : Action) (s : Spec) (O : Reading 17 C.count (r != p.flip))

private theorem unchanged (xs : List Arc) (safe : ∀e∈xs,e.i.val<43 ∧ e.j.val<43) :
    area xs (assignment X p s O)=area xs (Classification.AnnularRodRows.point A (p.read S) O):=by
  apply congrArg (·/2)
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [low X p s O _ (safe e he).1,low X p s O _ (safe e he).2]

private theorem bound : (∀e∈cycle 0 17,e.i.val<43 ∧ e.j.val<43) ∧
    (∀e∈cycle 17 17,e.i.val<43 ∧ e.j.val<43) ∧ (∀e∈cycle 34 9,e.i.val<43 ∧ e.j.val<43):=by decide +kernel

private theorem area_bound (shape : Shape) (ok : shape∈shapes) (side : Bool) (z : Site→Point) {r : ℝ}
    (hs : ∀ t,sound shape t → ∃ p : Point,sqDist p (z t.vertices.1.site)≤r^2 ∧
      sqDist p (z t.vertices.2.1.site)≤r^2 ∧ sqDist p (z t.vertices.2.2.site)≤r^2) :
    area (arcs shape side) z≤(span shape side:ℝ)*(triangleCap:ℝ)*r^2 := by
  obtain ⟨eq,good⟩:=Bool.and_eq_true_iff.mp (partition ok side)
  have each (t : Triangle) (ht : sound shape t) : area (tri t) z≤(triangleCap:ℝ)*r^2 := by
    obtain ⟨p,l,m,n⟩:=hs t ht
    have bound:=Classification.FaceBudget.triangle_bound l m n
    have cap:=mul_le_mul_of_nonneg_right B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg r)
    unfold tri area
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,one_mul,add_zero]
    have cap' : 3 * Real.sqrt 3 / 4 * r^2 ≤ (triangleCap:ℝ) * r^2 := cap
    linarith only [bound,cap']
  have all (l : List Triangle) (g : ∀ t∈l,sound shape t) :
      area (l.flatMap tri) z≤(l.length:ℝ)*(triangleCap:ℝ)*r^2 := by
    induction l with
    | nil=>simp [area]
    | cons t l ih=>
      rw [List.flatMap_cons,B16.LowDegree.PortBalance.area_append]
      have h:=each t (g t List.mem_cons_self)
      have b:=ih (fun f hf=>g f (List.mem_cons_of_mem _ hf))
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [h,b]
  rw [B16.LowDegree.PortBalance.sound _ _ eq z]
  simpa only [cells,List.length_map,List.length_range] using all _ (fun t ht=>of_decide_eq_true (List.all_eq_true.mp good t ht))

private theorem pair_area (H : Faces A (p.read S) O) (hn : NormalizedCover d upperRadius)
    (ready : Labelled s=true) (fit : s.fit X.shape p=true) (caps : s.caps=true) (side : Bool) :
    area (arcs s.endpoints side) (assignment X p s O)≤
      ((span s.endpoints side:ℝ)*(triangleCap:ℝ))*upperRadius^2 :=by
  have same:=of_decide_eq_true (show decide (s.a=X.shape.a ∧ s.b=X.shape.b ∧ p=⟨false,0,false⟩)=true by
    simpa only [caps,Bool.not_true,Bool.false_or] using (Bool.and_eq_true_iff.mp fit).2)
  obtain ⟨ea,eb,rfl⟩:=same
  have start: s.start=45:=(of_decide_eq_true (Bool.and_eq_true_iff.mp ready).1).2.2 caps
  have within (v : DiskCovering.N28.Lower.B17.K9.NineBodies.Vertex) : v.site.val<s.start:=by
    rw [start]
    cases v with
    | rim i=>have :=i.isLt;change (34+i.val)%86<45;omega
    | deep b=>cases b <;> decide
  have origin (v : DiskCovering.N28.Lower.B17.K9.NineBodies.Vertex) : (Action.mk false 0 false).node v=v :=by
    cases v with
    | rim i=>simp [Action.node,Action.index,perm]
    | deep b=>cases b <;> rfl
  let z:=assignment X ⟨false,0,false⟩ s O
  have rod (t : Triangle) (ht : sound X.shape t) (v : DiskCovering.N28.Lower.B17.K9.NineBodies.Vertex) (hv : v∈SetOf t) :
      sqDist (reflected (r != false) ((originalFace X) t ht).witness) (z v.site)≤upperRadius^2:=by
    change sqDist _ (assignment X ⟨false,0,false⟩ s O v.site)≤_
    rw [at_node X _ s O v (within v),origin,reflected_distance]
    exact cell_distance_le hn.covering (((originalFace X) t ht).witness_mem hn.no_three_collinear _ (originalMember X t ht hv))
  have ps:=area_bound X.shape X.admissible side z (r:=upperRadius) (by
    intro t ht
    exact ⟨_,rod t ht _ (by simp [SetOf]),rod t ht _ (by simp [SetOf]),rod t ht _ (by simp [SetOf])⟩)
  simpa only [arcs,sideVertices,slot,span,Spec.endpoints,ea,eb,z] using ps

theorem paid (h17 : C.count=17) (_h9 : A.rim.size=9) (Q : originalBlock A.root=interiorSites d)
    (hu : σ≤upperRadius) (hn : NormalizedCover d upperRadius)
    (H : Faces A (p.read S) O) (ok : Labelled s=true) (fit : s.fit X.shape p=true)
    (q : Charge) (accept : s.test (fun i=>A.advance ((p.read S).map i)) q=true) :
    q.Physical (assignment X p s O):=by
  have le:=of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp fit).1).1
  have price : (s.cost:ℝ)*upperRadius^2≤DiskCovering.N28.Lower.B17.AnnularDeficit.deficit A:=by
    have t : (s.save:ℝ)≤loss X.shape:=by exact_mod_cast le
    apply le_trans _ X.payment
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa [Spec.cost] using (div_le_div_of_nonneg_right t (by norm_num : 0≤(10000:ℝ)))
  have base:=DiskCovering.N28.Lower.B17.AnnularDeficit.paid A (p.read S) O h17 (by decide) Q hn hu H s.cost price
  cases q with
  | rod a c w l=>
    obtain ⟨scale,ch⟩:=Bool.and_eq_true_iff.mp accept
    obtain rfl:=of_decide_eq_true scale
    simpa only [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical,DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,Rat.cast_one,one_mul] using leg X p s O H hn ok fit a c ((Bool.or_eq_true_iff.mp ch).imp of_decide_eq_true id)
  | diagonal a w=>
    have small:a.val<17:=of_decide_eq_true accept
    change sqNorm (assignment X p s O a)=1
    rw [low X p s O _ (by omega)]
    exact base (.diagonal a w) (Bool.or_eq_true_iff.mpr (Or.inl accept))
  | lowerArea as w c=>
    obtain rfl:as=cycle 0 17:=of_decide_eq_true accept
    obtain ⟨g,gn,ang,eg⟩:=base (.lowerArea (cycle 0 17) w c) (Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl)))
    refine ⟨g,gn,ang,fun j=>?_⟩
    have small:=bound.1 _ (List.getElem_mem j.isLt)
    rw [low X p s O _ small.1,low X p s O _ small.2];exact eg j
  | upperArea as w c=>
    rcases of_decide_eq_true (p:=(_∧_)∨(_∧_)∨(_∧_)) accept with e|e|⟨caps,side,e⟩
    · obtain ⟨rfl,rfl⟩:=e
      change area _ _≤_
      rw [unchanged X p s O _ bound.2.1]
      exact base (.upperArea (cycle 17 17) w (37 * triangleCap - s.cost))
        (Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (Or.inl ⟨rfl,rfl⟩))))
    · obtain ⟨rfl,rfl⟩:=e
      change area _ _≤_
      rw [unchanged X p s O _ bound.2.2]
      exact base (.upperArea (cycle 34 9) w (11 * triangleCap - s.cost))
        (Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (Or.inr ⟨rfl,by norm_num [triangleCap]⟩))))
    · obtain ⟨rfl,rfl⟩:=e
      change area _ _≤_
      push_cast;exact pair_area X p s O H hn ok fit caps side
  | _=>simp [Spec.test,Classification.AnnularRodRows.test] at accept

end
end DiskCovering.N28.Lower.B17.K9.NineUnmarked
