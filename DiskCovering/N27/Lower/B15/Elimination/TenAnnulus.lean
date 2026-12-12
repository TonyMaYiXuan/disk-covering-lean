module

public import DiskCovering.N27.Lower.B15.Elimination.TenTargets
meta import DiskCovering.N27.Lower.B15.Elimination.TenTargets
public import DiskCovering.N27.Lower.B15.Elimination.TenNetwork
meta import DiskCovering.N27.Lower.B15.Elimination.TenNetwork
public import DiskCovering.N27.Lower.Residual.ActiveDiagram
meta import DiskCovering.N27.Lower.Residual.ActiveDiagram
public import DiskCovering.N27.Lower.B15.OwnerEars
meta import DiskCovering.N27.Lower.B15.OwnerEars

@[expose] public section


/-! The full B15 ten-shell collar.  The active owner subset is derived
from the actual graph: all fifteen owners, or the complement of the
unique actual owner ear.  No owner is removed from the physical map.
The color and neighbor gates are finite identities, not cover premises. -/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenAnnulus
open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N27.Lower.Classification.BoundarySourceRealization DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 65536

abbrev EarChoice := Option (Fin 15)
def nextOwner (a : Fin 15) := finRotate 15 a
def prevOwner (a : Fin 15) := (finRotate 15).symm a
def present : EarChoice → Finset (Fin 15)
  | none => Finset.univ
  | some a => Finset.univ.erase a

def GoodSupport (S : Finset (Fin 15)) (w : Fin 2967) : Prop :=
  ∀ j,DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets.support w j∈S
instance (S : Finset (Fin 15)) (w : Fin 2967) : Decidable (GoodSupport S w) := by
  unfold GoodSupport
  infer_instance

def rawColor (w : Fin 2967) (a : Fin 15) : Fin 10 :=
  finRotate 10 (((List.finRange 10).find? (fun j =>
    decide ((a.val+15-(DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets.support w j).val)%15<
      (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets.word w j).val))).getD 0)

def color (S : Finset (Fin 15)) (w : Fin 2967) (a : Fin S.card) : Fin 10 :=
  rawColor w (subsetOrder S a)
def rankSupport (S : Finset (Fin 15)) (w : Fin 2967) (h : GoodSupport S w)
    (j : Fin 10) : Fin S.card := subsetRank S (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets.support w j) (h j)

def supportFaces (w : Fin 2967) : Finset (Finset ℕ) :=
  Finset.univ.image (fun j : Fin 10 =>
    {15+j.val,15+(finRotate 10 j).val,(DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets.support w j).val})
def mixedFaces (S : Finset (Fin 15)) (w : Fin 2967) : Finset (Finset ℕ) :=
  Finset.univ.image (fun a : Fin S.card =>
    {(subsetOrder S a).val,(subsetOrder S (finRotate S.card a)).val,
      15+(color S w a).val})
def earFaces : EarChoice → Finset (Finset ℕ)
  | none => ∅
  | some a => {{(prevOwner a).val,a.val,(nextOwner a).val}}
def collarFaces (S : Finset (Fin 15)) (w : Fin 2967) : Finset (Finset ℕ) :=
  supportFaces w ∪ mixedFaces S w
def annulus (w : Fin 2967) (e : EarChoice) : Finset (Finset ℕ) :=
  collarFaces (present e) w ∪ earFaces e
def nearGeneral (S : Finset (Fin 15)) (w : Fin 2967) (j : Fin 10) : Finset (Fin 15) :=
  Finset.univ.filter (fun a => ∃ f∈collarFaces S w,a.val∈f ∧ 15+j.val∈f)
def near (w : Fin 2967) (e : EarChoice) (j : Fin 10) := nearGeneral (present e) w j

def geometryCheck (S : Finset (Fin 15)) (w : Fin 2967) : Bool :=
  if h : GoodSupport S w then
    collarBoundaryCheck (rankSupport S w h) (color S w) &&
    decide (∀ a : Fin 15,∀ j : Fin 10,a∈nearGeneral S w j ↔
      ∃ i : Fin S.card,subsetOrder S i=a ∧
        collarRelated (rankSupport S w h) (color S w) i j)
  else false

def formatBlock (w : Fin 2967) : Bool := decide (
  6≤(Finset.univ.image (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets.support w)).card ∧
  ∀ e : EarChoice,GoodSupport (present e) w → geometryCheck (present e) w=true)

noncomputable section
open scoped Classical
variable {R : ℝ} {C : ActualCompetitor R} {w : Fin 2967}
variable (E : ActualTwoDeepDiagram C (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets.support w))
variable (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.Data) (hr : E.boundary.relabel=DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.toBoundary r)

include hr in
theorem owner_binding (a : Fin 15) : E.boundary.owner a=
    Classification.FifteenOwnerEars.site C E.boundary.count (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner r a) := by
  rw [E.boundary.owner_binding,hr]
  rfl

theorem owner_ear_pair (a : Fin 15) :
    (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner r (prevOwner a)=prevOwner (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner r a) ∧
      DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner r (nextOwner a)=nextOwner (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner r a)) ∨
    (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner r (prevOwner a)=nextOwner (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner r a) ∧
      DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner r (nextOwner a)=prevOwner (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner r a)) := by
  have h : ∀ reverse : Bool,∀ base a : Fin 15,
      let q : DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.Data := ⟨reverse,base,false,0⟩
      (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner q (prevOwner a)=prevOwner (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner q a) ∧
        DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner q (nextOwner a)=nextOwner (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner q a)) ∨
      (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner q (prevOwner a)=nextOwner (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner q a) ∧
        DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner q (nextOwner a)=prevOwner (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner q a)) := by native_decide
  exact h r.ownerReverse r.ownerBase a

def EarRealized : EarChoice → Prop
  | none => True
  | some a => ∃ f : C.Face,f.val={E.boundary.owner (prevOwner a),
      E.boundary.owner a,E.boundary.owner (nextOwner a)}

include hr in
/-- Global physical owner ears determine the entire missing-owner set. -/
theorem actual_choice : ∃ e : EarChoice,
    DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary=present e ∧ EarRealized E e := by
  have hactive : ∀ a : Fin 15,a∈DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary ↔
      ¬Classification.FifteenOwnerEars.Ear C E.boundary.count (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner r a) := by
    intro a
    rw [DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet_iff_nonowner,owner_binding E r hr]
    exact Classification.FifteenOwnerEars.has_nonowner_neighbor_iff C E.boundary.count _
  by_cases he : ∃ a : Fin 15,Classification.FifteenOwnerEars.Ear C E.boundary.count (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.owner r a)
  · obtain ⟨a,ha⟩ := he
    refine ⟨some a,?_,?_⟩
    · ext b
      rw [hactive]
      simp only [present,Finset.mem_erase,Finset.mem_univ,and_true]
      constructor
      · intro hb hba
        subst b
        exact hb ha
      · intro hba hb
        apply hba
        exact (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.ownerEquiv r).injective
          (Classification.FifteenOwnerEars.ear_unique C E.boundary.count hb ha)
    · obtain ⟨f,hf⟩ := Classification.FifteenOwnerEars.ear_face C E.boundary.count _ ha
      refine ⟨f,?_⟩
      rw [owner_binding E r hr,owner_binding E r hr,owner_binding E r hr]
      rcases owner_ear_pair r a with ⟨hl,hr⟩|⟨hl,hr⟩
      · rw [hl, hr]
        exact hf
      · rw [hl, hr]
        simpa only [prevOwner, nextOwner, AdditionalPath.Residual.FifteenTwoEars.prev,
          AdditionalPath.Residual.FifteenTwoEars.next, Finset.insert_comm, Finset.pair_comm] using hf
  · refine ⟨none,?_,True.intro⟩
    ext a
    rw [hactive]
    simp only [present,Finset.mem_univ]
    exact iff_true_intro (fun ha => he ⟨a,ha⟩)

variable (e : EarChoice) (he : DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary=present e)
variable (hformat : formatBlock w=true)

include he in
theorem good_support : GoodSupport (present e) w := by
  intro j
  rw [← he]
  exact DiskCovering.N27.Lower.Residual.ActiveDiagram.support_mem E.boundary j

include hformat in
theorem used_ge_six : 6≤(Finset.univ.image (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets.support w)).card := by
  have h := hformat
  unfold formatBlock at h
  exact (of_decide_eq_true h).1

include he hformat in
theorem actual_geometry : geometryCheck (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary) w=true := by
  rw [he]
  have h := hformat
  unfold formatBlock at h
  exact (of_decide_eq_true h).2 e (good_support E e he)

include he hformat in
theorem actual_color_check : collarBoundaryCheck (DiskCovering.N27.Lower.Residual.ActiveDiagram.support E.boundary)
    (color (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary) w)=true := by
  have h := actual_geometry E e he hformat
  have hg : GoodSupport (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary) w :=
    DiskCovering.N27.Lower.Residual.ActiveDiagram.support_mem E.boundary
  rw [geometryCheck,dite_eq_left hg,Bool.and_eq_true] at h
  exact h.1

include he hformat in
theorem owner_shell_iff (ha : C.outsideBlock.card=0) (a : Fin 15) (j : Fin 10) :
    VoronoiAdjacent C.centers (E.boundary.owner a) (E.boundary.shell j) ↔ a∈near w e j := by
  have h := actual_geometry E e he hformat
  have hg : GoodSupport (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary) w :=
    DiskCovering.N27.Lower.Residual.ActiveDiagram.support_mem E.boundary
  rw [geometryCheck,dite_eq_left hg,Bool.and_eq_true] at h
  have hn := (of_decide_eq_true h.2) a j
  rw [DiskCovering.N27.Lower.Residual.ActiveDiagram.owner_shell_adj_iff E.boundary (by decide : 15≤17)
    (used_ge_six hformat) ha (color (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary) w)
    (actual_color_check E e he hformat)]
  change (∃ i,subsetOrder (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary) i=a ∧
    collarRelated (rankSupport (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary) w hg)
      (color (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary) w) i j) ↔ _
  rw [← hn,he]
  rfl

include he hformat in
theorem ownerNeighbors_eq (ha : C.outsideBlock.card=0) (j : Fin 10) :
    E.ownerNeighbors j=near w e j := by
  ext a
  simp only [DiskCovering.N27.Lower.Classification.ActualTwoDeepDiagram.ownerNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [← owner_shell_iff E e he hformat ha a j]
  exact ⟨voronoiDualGraph_symmetric C.centers,voronoiDualGraph_symmetric C.centers⟩

theorem triple_realized (a b c : Fin 27) (f : C.Face)
    (hf : f.val={DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.vertex E a,DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.vertex E b,DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.vertex E c}) :
    FaceRealized C (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.vertex E) {a.val,b.val,c.val} := by
  apply face_of_actual C (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.vertex E) _ f
  intro v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with hv|hv|hv
  all_goals have hev := Fin.ext hv
  all_goals rw [hev,hf]
  all_goals simp

include he hformat in
theorem collar_realized (ha : C.outsideBlock.card=0) :
    FacesRealized C (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.vertex E)
      (collarFaces (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary) w) := by
  intro F hF
  rcases Finset.mem_union.mp hF with hs|ho
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
    apply triple_realized E (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.shellLabel j)
      (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.shellLabel (finRotate 10 j))
      (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.ownerLabel (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets.support w j)) (E.boundary.outerFace j)
    simpa only [DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.vertex_shell,DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.vertex_owner] using E.boundary.outer_labels j
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨f,hf⟩ := DiskCovering.N27.Lower.Residual.ActiveDiagram.outer_face E.boundary (by decide : 15≤17)
      (used_ge_six hformat) ha (color (DiskCovering.N27.Lower.Residual.ActiveDiagram.activeSet E.boundary) w)
      (actual_color_check E e he hformat) i
    apply triple_realized E (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.ownerLabel (subsetOrder _ i))
      (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.ownerLabel (subsetOrder _ (finRotate _ i)))
      (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.shellLabel (color _ w i)) f
    simpa only [DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.vertex_owner,DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.vertex_shell,DiskCovering.N27.Lower.Residual.ActiveDiagram.embed] using hf

include he hformat in
theorem annulus_realized (ha : C.outsideBlock.card=0) (hear : EarRealized E e) :
    FacesRealized C (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.vertex E) (annulus w e) := by
  intro F hF
  rcases Finset.mem_union.mp hF with hm|hearF
  · rw [← he] at hm
    exact collar_realized E e he hformat ha F hm
  · cases e with
    | none => simp only [earFaces,Finset.notMem_empty] at hearF
    | some a =>
      have hF : F={(prevOwner a).val,a.val,(nextOwner a).val} := Finset.mem_singleton.mp hearF
      subst F
      obtain ⟨f,hf⟩ := hear
      apply triple_realized E (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.ownerLabel (prevOwner a))
        (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.ownerLabel a) (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.ownerLabel (nextOwner a)) f
      simpa only [DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork.vertex_owner] using hf



end
end DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenAnnulus
