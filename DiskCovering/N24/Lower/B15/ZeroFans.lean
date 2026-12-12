module

public import DiskCovering.N24.Lower.B15.GuardRuns
public import DiskCovering.N24.Lower.B15.Circle.SixGuardMultiplicity

@[expose] public section

namespace DiskCovering.N24.Lower.B15.ZeroFans
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.GuardRuns DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
variable (H : ActualLayer D C)

def coreFaces (s : Fin C.rim.size) := Finset.univ.filter (fun f : D.Face=>
  C.rim.vertex s∈f.val ∧ f.val⊆originalBlock C.root)

/-- When the two bounding guards coincide, the injective exterior link has
only three vertices. Its two end faces are the only possible exterior faces. -/
theorem zero_degree (s : Fin C.rim.size) (eq : guard D C (previous C.rim s)=guard D C s) :
    (star D C s).length=3 ∧ 2≤(coreFaces D C s).card := by
  let P := star D C s
  let v := C.rim.vertex s
  obtain ⟨long,left,right⟩:=end_supports D C s
  have e := congrArg D.boundary.owner eq
  rw [guard_label,guard_label,←left,←right] at e
  have idx := congrArg Fin.val (P.vertex.injective e)
  change 1=P.length-2 at idx
  change 3≤P.length at long
  have len : P.length=3 := by omega
  let Q:=originalBlock C.root
  let whole:=Finset.univ.filter (fun f : D.Face=>v∈f.val)
  let outer:=whole.filter (fun f=>¬f.val⊆Q)
  have sub : outer⊆Finset.univ.image P.face := by
    intro f hf
    obtain ⟨wf,notin⟩:=Finset.mem_filter.mp hf
    obtain ⟨i,hit⟩:=P.face_complete f notin (Finset.mem_filter.mp wf).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hit⟩
  have upper : outer.card≤2 := by
    have h: outer.card≤(Finset.univ : Finset (Fin (P.length-1))).card :=
      (Finset.card_le_card sub).trans Finset.card_image_le
    simpa only [len,Finset.card_univ,Fintype.card_fin,Nat.reduceSub] using h
  have vid : v∉unitBoundaryCells D.center:=vertex_internal C.root C.rim s
  have lower := interior_degree_at_least_four D.normalizedCover D.prepared.private_points v vid
  have num := incident_card_eq_neighbor_card D.normalizedCover vid
  change Fintype.card {f : D.Face // v∈f.val}=_ at num
  rw [Fintype.card_subtype] at num
  change whole.card=_ at num
  have split := Finset.card_filter_add_card_filter_not (s:=whole) (fun f=>f.val⊆Q)
  have real : whole.filter (fun f=>f.val⊆Q)=coreFaces D C s := by ext f; simp [whole,coreFaces,v,Q]
  rw [real] at split
  change (coreFaces D C s).card+outer.card=whole.card at split
  exact ⟨len,by omega⟩

include H in
theorem fiber_at_most_two (hr : R≤comparisonRadius) (hb : D.B=15)
    (six : (B14.SupportCircle.used D C.rim).card=6) (v : Fin D.B) (hv : v∈B14.SupportCircle.used D C.rim) :
    (B14.SupportCircle.hits D C.rim v).card≤2 := by
  have m:=((Circle.SixGuardMultiplicity.actual D C H hb (D.rho_lt.le.trans hr) six).2 v hv)
  split_ifs at m <;> omega

include H in
theorem separated (hr : R≤comparisonRadius) (hb : D.B=15) (six : (B14.SupportCircle.used D C.rim).card=6)
    (V : Cut D C) (i : Fin 8) (hi : i∈zeros D C V) : finRotate 8 i∉zeros D C V := by
  intro hnext
  let prev:=(finRotate 8).symm i
  let next:=finRotate 8 i
  let j:=value D C V i
  have a : value D C V prev=j := (Finset.mem_filter.mp hi).2
  have b : value D C V next=j := by
    simpa only [next,j,Equiv.symm_apply_apply] using ((Finset.mem_filter.mp hnext).2).symm
  let U:=B14.SupportCircle.hits D C.rim j
  have mem (t : Fin 8) (e : value D C V t=j) : V.site t∈U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
  have subset : ({V.site prev,V.site i,V.site next}:Finset _)⊆U := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact mem _ a
    · exact mem _ rfl
    · exact mem _ b
  have sep : prev≠i ∧ prev≠next ∧ i≠next := by dsimp only [prev,next];fin_cases i <;> decide +kernel
  have count := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem (by simp [V.site.injective.ne sep.1,V.site.injective.ne sep.2.1]),
      Finset.card_insert_of_notMem (by simp [V.site.injective.ne sep.2.2]),Finset.card_singleton] at count
  have le:=fiber_at_most_two D C H hr hb six j (Finset.mem_image_of_mem _ (Finset.mem_univ (V.site i)))
  change U.card ≤ 2 at le
  omega

structure Facts (V : Cut D C) : Prop where
  runs : DiskCovering.N24.Lower.B15.GuardRuns.Facts D C V
  central : ∀ s∈zeros D C V,(star D C (V.site s)).length=3 ∧ 2≤(coreFaces D C (V.site s)).card
  nonadjacent : (B14.SupportCircle.used D C.rim).card=6 →
    ∀ s∈zeros D C V,finRotate 8 s∉zeros D C V

include H in
theorem actual (hr : R≤comparisonRadius) (hb : D.B=15) : ∃ V : Cut D C,Facts D C V := by
  obtain ⟨V,runs⟩:=DiskCovering.N24.Lower.B15.GuardRuns.actual D C H hr hb
  refine ⟨V,runs,?_,fun six s hs=>separated D C H hr hb six V s hs⟩
  intro s hs
  apply zero_degree
  have e := (Finset.mem_filter.mp hs).2
  have rev : V.site ((finRotate 8).symm s)=previous C.rim (V.site s) := by
    apply (finRotate _).injective
    rw [←V.next,Equiv.apply_symm_apply,next_previous]
  change guard D C (V.site ((finRotate 8).symm s))=guard D C (V.site s) at e
  rwa [rev] at e

end
end DiskCovering.N24.Lower.B15.ZeroFans
