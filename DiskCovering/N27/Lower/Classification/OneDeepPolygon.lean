module

public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section


/-! Complete Catalan generation from the finite semantics of an actual
empty shell polygon.  The input is its full triangle set, noninterleaving
edges, and the F₂ boundary equation.  The recursive completeness proof
does not assume a triangulation or a selected diagonal. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepPolygon
open scoped BigOperators

abbrev Vertex := Fin 13
abbrev Edge := Vertex × Vertex
abbrev Triangle := Finset Vertex

def interval (l h : Vertex) : Finset Vertex := Finset.Icc l h

def allTriangles : Finset Triangle :=
  (Finset.univ.filter (fun t : Vertex × Vertex × Vertex => t.1<t.2.1 ∧ t.2.1<t.2.2)).image
    (fun t => {t.1,t.2.1,t.2.2})

def edges (f : Triangle) : Finset Edge :=
  Finset.univ.filter (fun e => e.1<e.2 ∧ e.1∈f ∧ e.2∈f)

def Cross (e d : Edge) : Prop :=
  (e.1<d.1 ∧ d.1<e.2 ∧ e.2<d.2) ∨ (d.1<e.1 ∧ e.1<d.2 ∧ d.2<e.2)

instance (e d : Edge) : Decidable (Cross e d) := inferInstanceAs (Decidable (_ ∨ _))

def Compatible (f g : Triangle) : Prop := ∀ e∈edges f, ∀ d∈edges g, ¬Cross e d
instance (f g : Triangle) : Decidable (Compatible f g) :=
  decidable_of_iff
    (((edges f).checkAll fun e => (edges g).checkAll fun d => decide (¬Cross e d)) = true)
    (by simp [Compatible])

def Noncrossing (F : Finset Triangle) : Prop := ∀ f∈F, ∀ g∈F, Compatible f g

def triangleBoundary (f : Triangle) (e : Edge) : ZMod 2 := if e∈edges f then 1 else 0
def boundary (F : Finset Triangle) (e : Edge) : ZMod 2 := ∑ f∈F, triangleBoundary f e

def polygonBoundary (l h : Vertex) (e : Edge) : ZMod 2 :=
  (if l≤e.1 ∧ e.2.val=e.1.val+1 ∧ e.2≤h then 1 else 0) +
    if l<h ∧ e=(l,h) then 1 else 0

def InsideEdge (l h : Vertex) (e : Edge) : Prop :=
  e.1<e.2 ∧ e.1∈interval l h ∧ e.2∈interval l h
instance (l h : Vertex) (e : Edge) : Decidable (InsideEdge l h e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Valid (l h : Vertex) (F : Finset Triangle) : Prop :=
  (∀ f∈F, f∈allTriangles ∧ f⊆interval l h) ∧ Noncrossing F ∧
    ∀ e, boundary F e=polygonBoundary l h e

def TriangleMembership : Prop := ∀ f : Triangle, f∈allTriangles ↔ f.card=3

opaque TriangleMembership.decision : Decidable TriangleMembership := by
  unfold TriangleMembership
  infer_instance

def triangleCheck : Bool := @decide TriangleMembership TriangleMembership.decision
theorem triangle_check : triangleCheck=true := by native_decide

private theorem triangle_decided : TriangleMembership :=
  @of_decide_eq_true TriangleMembership TriangleMembership.decision triangle_check

theorem mem_allTriangles (f : Triangle) : f∈allTriangles ↔ f.card=3 := by
  exact triangle_decided f

def SmallIntervalCheck : Prop := ∀ l h : Vertex, h.val≤l.val+1 →
    (allTriangles.checkAll fun f => decide (¬f⊆interval l h)) = true

opaque SmallIntervalCheck.decision : Decidable SmallIntervalCheck := by
  unfold SmallIntervalCheck
  infer_instance

def localCheck1 : Bool := @decide SmallIntervalCheck SmallIntervalCheck.decision

def RootIntervalCheck : Prop := ∀ l h : Vertex, l.val+1<h.val →
    polygonBoundary l h (l,h)=1 ∧
    (allTriangles.checkAll fun f =>
      decide (f⊆interval l h → (l,h)∈edges f →
        ∃ m : Vertex, l<m ∧ m<h ∧ f={l,m,h})) = true

opaque RootIntervalCheck.decision : Decidable RootIntervalCheck := by
  unfold RootIntervalCheck
  infer_instance

def localCheck2 : Bool := @decide RootIntervalCheck RootIntervalCheck.decision

def SplitRootOutside : Prop := ∀ l m h : Vertex, l<m → m<h →
    ¬({l,m,h} : Triangle)⊆interval l m ∧
    ¬({l,m,h} : Triangle)⊆interval m h

opaque SplitRootOutside.decision : Decidable SplitRootOutside := by
  unfold SplitRootOutside
  infer_instance

def localCheck3a : Bool := @decide SplitRootOutside SplitRootOutside.decision

def SplitDisjoint : Prop := ∀ l m h : Vertex, l<m → m<h →
    (allTriangles.checkAll fun f => decide (¬(f⊆interval l m ∧ f⊆interval m h))) = true

opaque SplitDisjoint.decision : Decidable SplitDisjoint := by
  unfold SplitDisjoint
  infer_instance

def localCheck3b : Bool := @decide SplitDisjoint SplitDisjoint.decision

def SplitCompatible : Prop := ∀ l m h : Vertex, l<m → m<h →
    (allTriangles.checkAll fun f =>
      decide (f⊆interval l h → Compatible {l,m,h} f →
        f={l,m,h} ∨ f⊆interval l m ∨ f⊆interval m h)) = true

opaque SplitCompatible.decision : Decidable SplitCompatible := by
  unfold SplitCompatible
  infer_instance

def localCheck3c : Bool := @decide SplitCompatible SplitCompatible.decision

def localCheck3 : Bool := (localCheck3a && localCheck3b) && localCheck3c

def localCheck : Bool := (localCheck1 && localCheck2) && localCheck3

theorem local_check1 : localCheck1=true := by native_decide

private theorem smallInterval_decided : SmallIntervalCheck :=
  @of_decide_eq_true SmallIntervalCheck SmallIntervalCheck.decision local_check1

theorem local_check2 : localCheck2=true := by native_decide

private theorem rootInterval_decided : RootIntervalCheck :=
  @of_decide_eq_true RootIntervalCheck RootIntervalCheck.decision local_check2

theorem local_check3a : localCheck3a=true := by native_decide

theorem splitRootOutside_decided : SplitRootOutside :=
  @of_decide_eq_true SplitRootOutside SplitRootOutside.decision local_check3a

theorem local_check3b : localCheck3b=true := by native_decide

theorem splitDisjoint_decided : SplitDisjoint :=
  @of_decide_eq_true SplitDisjoint SplitDisjoint.decision local_check3b

theorem local_check3c : localCheck3c=true := by native_decide

private theorem splitCompatible_decided : SplitCompatible :=
  @of_decide_eq_true SplitCompatible SplitCompatible.decision local_check3c


theorem local_check3 : localCheck3=true := by
  simp [localCheck3,local_check3a,local_check3b,local_check3c]

theorem local_check : localCheck=true := by
  simp [localCheck,local_check1,local_check2,local_check3]

def BoundaryFacts : Prop := (∀ l h : Vertex, ∀ e : Edge, ¬InsideEdge l h e → polygonBoundary l h e=0) ∧
   (∀ l m h : Vertex, l<m → m<h → ∀ e : Edge,
      polygonBoundary l h e=
        triangleBoundary {l,m,h} e+polygonBoundary l m e+polygonBoundary m h e) ∧
   (∀ l m h : Vertex, l<m → m<h → ∀ e : Edge,
      InsideEdge l m e → ¬InsideEdge m h e)

opaque BoundaryFacts.decision : Decidable BoundaryFacts := by
  unfold BoundaryFacts
  infer_instance

def boundaryCheck : Bool := @decide BoundaryFacts BoundaryFacts.decision

theorem boundary_check : boundaryCheck=true := by native_decide

theorem boundary_decided : BoundaryFacts :=
  @of_decide_eq_true BoundaryFacts BoundaryFacts.decision boundary_check


theorem small_empty {l h : Vertex} {F : Finset Triangle}
    (hsmall : h.val≤l.val+1) (hvalid : Valid l h F) : F=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  have hc := (Finset.checkAll_eq_true _ _).mp (smallInterval_decided l h hsmall)
    f (hvalid.1 f hf).1
  exact of_decide_eq_true hc (hvalid.1 f hf).2

theorem root_triangle {l h : Vertex} {F : Finset Triangle}
    (hlong : l.val+1<h.val) (hvalid : Valid l h F) :
    ∃ m : Vertex, l<m ∧ m<h ∧ ({l,m,h} : Triangle)∈F := by
  have hlocal := rootInterval_decided l h hlong
  have hboundary := hvalid.2.2 (l,h)
  rw [hlocal.1] at hboundary
  have hex : ∃ f∈F, (l,h)∈edges f := by
    by_contra! hn
    have hz : boundary F (l,h)=0 := by
      apply Finset.sum_eq_zero
      intro f hf
      simp only [triangleBoundary, hn f hf, ite_false]
    rw [hz] at hboundary
    exact zero_ne_one hboundary
  obtain ⟨f,hf,hfe⟩ := hex
  have hfCheck := (Finset.checkAll_eq_true _ _).mp hlocal.2 f (hvalid.1 f hf).1
  obtain ⟨m,hlm,hmh,he⟩ := of_decide_eq_true hfCheck (hvalid.1 f hf).2 hfe
  exact ⟨m,hlm,hmh,he ▸ hf⟩

def leftFaces (F : Finset Triangle) (l m : Vertex) : Finset Triangle :=
  F.filter (fun f => f⊆interval l m)
def rightFaces (F : Finset Triangle) (m h : Vertex) : Finset Triangle :=
  F.filter (fun f => f⊆interval m h)

theorem split_faces {l m h : Vertex} {F : Finset Triangle}
    (hlm : l<m) (hmh : m<h) (hvalid : Valid l h F) (hroot : ({l,m,h} : Triangle)∈F) :
    F=insert {l,m,h} (leftFaces F l m ∪ rightFaces F m h) ∧
      ({l,m,h} : Triangle)∉leftFaces F l m ∪ rightFaces F m h ∧
      Disjoint (leftFaces F l m) (rightFaces F m h) := by
  have hs1 := splitRootOutside_decided l m h hlm hmh
  have hs2 : ∀ f∈allTriangles, ¬(f⊆interval l m ∧ f⊆interval m h) := fun f hf =>
    of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp
      (splitDisjoint_decided l m h hlm hmh) f hf)
  have hs3 : ∀ f∈allTriangles, f⊆interval l h → Compatible {l,m,h} f →
      f={l,m,h} ∨ f⊆interval l m ∨ f⊆interval m h := fun f hf =>
    of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp
      (splitCompatible_decided l m h hlm hmh) f hf)
  have hs : ¬({l,m,h} : Triangle)⊆interval l m ∧
      ¬({l,m,h} : Triangle)⊆interval m h ∧
      (∀ f∈allTriangles, ¬(f⊆interval l m ∧ f⊆interval m h)) ∧
      (∀ f∈allTriangles, f⊆interval l h → Compatible {l,m,h} f →
        f={l,m,h} ∨ f⊆interval l m ∨ f⊆interval m h) := ⟨hs1.1,hs1.2,hs2,hs3⟩
  have hno : ({l,m,h} : Triangle)∉leftFaces F l m ∪ rightFaces F m h := by
    simp only [Finset.mem_union, leftFaces, rightFaces, Finset.mem_filter, not_or]
    exact ⟨fun h => hs.1 h.2, fun h => hs.2.1 h.2⟩
  have hdis : Disjoint (leftFaces F l m) (rightFaces F m h) := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    have hf' := Finset.mem_filter.mp hf
    have hg' := Finset.mem_filter.mp hg
    exact hs.2.2.1 f (hvalid.1 f hf'.1).1 ⟨hf'.2,hg'.2⟩
  refine ⟨?_,hno,hdis⟩
  ext f
  constructor
  · intro hf
    rcases hs.2.2.2 f (hvalid.1 f hf).1 (hvalid.1 f hf).2
      (hvalid.2.1 _ hroot f hf) with he | hleft | hright
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hf,hleft⟩))))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hf,hright⟩))))
  · intro hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact hroot
    · rcases Finset.mem_union.mp hf with hf | hf <;> exact (Finset.mem_filter.mp hf).1

theorem boundary_zero_outside {l h : Vertex} {F : Finset Triangle}
    (hsub : ∀ f∈F, f⊆interval l h) {e : Edge} (he : ¬InsideEdge l h e) :
    boundary F e=0 := by
  apply Finset.sum_eq_zero
  intro f hf
  have hn : e∉edges f := by
    intro hm
    have hh := (Finset.mem_filter.mp hm).2
    exact he ⟨hh.1, hsub f hf hh.2.1, hsub f hf hh.2.2⟩
  simp only [triangleBoundary, hn, ite_false]

theorem split_valid {l m h : Vertex} {F : Finset Triangle}
    (hlm : l<m) (hmh : m<h) (hvalid : Valid l h F) (hroot : ({l,m,h} : Triangle)∈F) :
    Valid l m (leftFaces F l m) ∧ Valid m h (rightFaces F m h) := by
  obtain ⟨hF,hnot,hdis⟩ := split_faces hlm hmh hvalid hroot
  have hleftSub : leftFaces F l m⊆F := Finset.filter_subset _ _
  have hrightSub : rightFaces F m h⊆F := Finset.filter_subset _ _
  have hleftBound : ∀ f∈leftFaces F l m, f⊆interval l m := by
    intro f hf
    exact (Finset.mem_filter.mp hf).2
  have hrightBound : ∀ f∈rightFaces F m h, f⊆interval m h := by
    intro f hf
    exact (Finset.mem_filter.mp hf).2
  have boundaryFacts := boundary_decided
  have heq (e : Edge) :
      boundary (leftFaces F l m) e+boundary (rightFaces F m h) e=
        polygonBoundary l m e+polygonBoundary m h e := by
    have hb := hvalid.2.2 e
    have hid := boundaryFacts.2.1 l m h hlm hmh e
    have hsum : boundary F e=triangleBoundary {l,m,h} e+
        boundary (leftFaces F l m) e+boundary (rightFaces F m h) e := by
      conv_lhs => rw [hF]
      simp only [boundary, Finset.sum_insert hnot, Finset.sum_union hdis]
      ring
    rw [hsum,hid] at hb
    exact add_left_cancel (by simpa only [add_assoc] using hb)
  have hsupport := boundaryFacts.1
  have hseparate := boundaryFacts.2.2 l m h hlm hmh
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro f hf
      exact ⟨(hvalid.1 f (hleftSub hf)).1, hleftBound f hf⟩
    · intro f hf g hg
      exact hvalid.2.1 f (hleftSub hf) g (hleftSub hg)
    · intro e
      by_cases hi : InsideEdge l m e
      · have hout := hseparate e hi
        have hr := boundary_zero_outside hrightBound hout
        have hpr := hsupport m h e hout
        simpa only [hr,hpr,add_zero] using heq e
      · rw [boundary_zero_outside hleftBound hi, hsupport l m e hi]
  · refine ⟨?_,?_,?_⟩
    · intro f hf
      exact ⟨(hvalid.1 f (hrightSub hf)).1, hrightBound f hf⟩
    · intro f hf g hg
      exact hvalid.2.1 f (hrightSub hf) g (hrightSub hg)
    · intro e
      by_cases hi : InsideEdge m h e
      · have hout : ¬InsideEdge l m e := fun hleft => hseparate e hleft hi
        have hl := boundary_zero_outside hleftBound hout
        have hpl := hsupport l m e hout
        simpa only [hl,hpl,zero_add] using heq e
      · rw [boundary_zero_outside hrightBound hi, hsupport m h e hi]

def triangulations : ℕ → Vertex → Vertex → Finset (Finset Triangle)
  | 0, l, h => if h.val≤l.val+1 then {∅} else ∅
  | fuel+1, l, h => if h.val≤l.val+1 then {∅} else
      (Finset.Ioo l h).biUnion (fun m =>
        ((triangulations fuel l m).product (triangulations fuel m h)).image
          (fun FG => insert {l,m,h} (FG.1∪FG.2)))

/-- Completeness, including every empty-polygon triangulation.  The
chosen root triangle is an actual input face, and both recursive pieces
retain exactly the corresponding original input triangles. -/
theorem triangulations_complete (fuel : ℕ) (l h : Vertex) (F : Finset Triangle)
    (hsize : h.val-l.val≤fuel) (hvalid : Valid l h F) :
    F∈triangulations fuel l h := by
  induction fuel generalizing l h F with
  | zero =>
      have hs : h.val≤l.val+1 := by omega
      rw [small_empty hs hvalid]
      simp only [triangulations, ite_eq_left hs, Finset.mem_singleton]
  | succ fuel ih =>
      by_cases hs : h.val≤l.val+1
      · rw [small_empty hs hvalid]
        simp only [triangulations, ite_eq_left hs, Finset.mem_singleton]
      · have hlong : l.val+1<h.val := by omega
        obtain ⟨m,hlm,hmh,hroot⟩ := root_triangle hlong hvalid
        have hparts := split_valid hlm hmh hvalid hroot
        have hlm' : l.val<m.val := hlm
        have hmh' : m.val<h.val := hmh
        have hL := ih l m (leftFaces F l m) (by omega) hparts.1
        have hR := ih m h (rightFaces F m h) (by omega) hparts.2
        simp only [triangulations, ite_eq_right hs]
        apply Finset.mem_biUnion.mpr
        refine ⟨m,Finset.mem_Ioo.mpr ⟨hlm,hmh⟩,?_⟩
        apply Finset.mem_image.mpr
        exact ⟨(leftFaces F l m,rightFaces F m h),Finset.mem_product.mpr ⟨hL,hR⟩,
          (split_faces hlm hmh hvalid hroot).1.symm⟩

def triangulationsList : ℕ → Vertex → Vertex → List (Finset Triangle)
  | 0, l, h => if h.val ≤ l.val + 1 then [∅] else []
  | fuel + 1, l, h =>
      if h.val ≤ l.val + 1 then [∅] else
        ((List.finRange 13).filter (fun m => decide (l < m ∧ m < h))).flatMap (fun m =>
          (triangulationsList fuel l m).flatMap (fun L =>
            (triangulationsList fuel m h).map (fun R =>
              insert {l, m, h} (L ∪ R))))

theorem mem_triangulationsList (fuel : ℕ) (l h : Vertex)
    (F : Finset Triangle) :
    F ∈ triangulationsList fuel l h ↔ F ∈ triangulations fuel l h := by
  induction fuel generalizing l h F with
  | zero =>
      by_cases hs : h.val ≤ l.val + 1 <;>
        simp [triangulationsList, triangulations, hs]
  | succ fuel ih =>
      by_cases hs : h.val ≤ l.val + 1
      · simp [triangulationsList, triangulations, hs]
      · simp only [triangulationsList, triangulations, ite_eq_right hs,
          List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, List.mem_map, Finset.mem_biUnion, Finset.mem_Ioo,
          Finset.mem_image]
        constructor
        · rintro ⟨m, hm, L, hL, R, hR, rfl⟩
          exact ⟨m, hm, ⟨L, R⟩, Finset.mem_product.mpr ⟨(ih l m L).mp hL, (ih m h R).mp hR⟩, rfl⟩
        · rintro ⟨m, hm, ⟨L, R⟩, hLR, rfl⟩
          obtain ⟨hL, hR⟩ := Finset.mem_product.mp hLR
          exact ⟨m, hm, L, (ih l m L).mpr hL, R, (ih m h R).mpr hR, rfl⟩



end DiskCovering.N27.Lower.Classification.OneDeepPolygon
