module

public import DiskCovering.N27.Lower.B15.Bundle01
meta import DiskCovering.N27.Lower.B15.Bundle01
public import DiskCovering.N27.Lower.Classification.BoundarySourceRealization
meta import DiskCovering.N27.Lower.Classification.BoundarySourceRealization
public import DiskCovering.N27.Lower.B15.OwnerEars
meta import DiskCovering.N27.Lower.B15.OwnerEars
public import DiskCovering.N27.Lower.Residual.ActiveDiagram
meta import DiskCovering.N27.Lower.Residual.ActiveDiagram

@[expose] public section


/-! A fifteen-owner annulus on any complete actual shell.  The global
ear is derived from the real owner graph.  The finite color is compared
to the actual collar by its exact F₂ boundary, so zero support increments
and a missing active owner retain their original physical identities. -/
namespace DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus
open DiskCovering.N27.Lower.Classification (ActualBoundaryDiagram ActualCompetitor)
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Exact.BoundaryDihedral DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N27.Lower.Residual DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N27.Lower.Classification.BoundarySourceRealization
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev EarChoice := Option (Fin 15)
abbrev Word (k : ℕ) := Fin k → ℕ
def nextOwner (a : Fin 15) := finRotate 15 a
def prevOwner (a : Fin 15) := (finRotate 15).symm a
def present : EarChoice → Finset (Fin 15)
  | none => Finset.univ
  | some a => Finset.univ.erase a
def support {k : ℕ} (w : Word k) := DiskCovering.N27.Lower.Classification.OrderedSupportWords.support (by decide : 0<15) w
def ownerLabel (a : Fin 15) : Fin 27 := ⟨a.val,by omega⟩
def shellLabel {k : ℕ} (hk : k≤11) (j : Fin k) : Fin 27 := ⟨15+j.val,by omega⟩

def GoodSupport {k : ℕ} (S : Finset (Fin 15)) (w : Word k) : Prop :=
  ∀ j,support w j∈S
instance {k : ℕ} (S : Finset (Fin 15)) (w : Word k) : Decidable (GoodSupport S w) := by
  unfold GoodSupport
  infer_instance

def rawColor {k : ℕ} (hk : 0<k) (w : Word k) (a : Fin 15) : Fin k :=
  finRotate k (((List.finRange k).find? (fun j =>
    decide ((a.val+15-(support w j).val)%15<w j))).getD ⟨0,hk⟩)
def color {k : ℕ} (hk : 0<k) (S : Finset (Fin 15)) (w : Word k)
    (a : Fin S.card) : Fin k := rawColor hk w (subsetOrder S a)
def rankSupport {k : ℕ} (S : Finset (Fin 15)) (w : Word k)
    (h : GoodSupport S w) (j : Fin k) : Fin S.card := subsetRank S (support w j) (h j)

def supportFaces {k : ℕ} (w : Word k) : Finset (Finset ℕ) :=
  Finset.univ.image (fun j : Fin k =>
    {15+j.val,15+(finRotate k j).val,(support w j).val})
def mixedFaces {k : ℕ} (hk : 0<k) (S : Finset (Fin 15)) (w : Word k) :
    Finset (Finset ℕ) :=
  Finset.univ.image (fun a : Fin S.card =>
    {(subsetOrder S a).val,(subsetOrder S (finRotate S.card a)).val,
      15+(color hk S w a).val})
def earFaces : EarChoice → Finset (Finset ℕ)
  | none => ∅
  | some a => {{(prevOwner a).val,a.val,(nextOwner a).val}}
def collarFaces {k : ℕ} (hk : 0<k) (S : Finset (Fin 15)) (w : Word k) :=
  supportFaces w ∪ mixedFaces hk S w
def annulus {k : ℕ} (hk : 0<k) (w : Word k) (e : EarChoice) :=
  collarFaces hk (present e) w ∪ earFaces e
def near {k : ℕ} (F : Finset (Finset ℕ)) (j : Fin k) : Finset (Fin 15) :=
  Finset.univ.filter (fun a => ∃ f∈F,a.val∈f ∧ 15+j.val∈f)

def geometryCheck {k : ℕ} (hk : 0<k) (S : Finset (Fin 15)) (w : Word k) : Bool :=
  if h : GoodSupport S w then
    collarBoundaryCheck (rankSupport S w h) (color hk S w) &&
    decide (∀ a : Fin 15,∀ j : Fin k,a∈near (collarFaces hk S w) j ↔
      ∃ i : Fin S.card,subsetOrder S i=a ∧
        collarRelated (rankSupport S w h) (color hk S w) i j)
  else false
def format {k : ℕ} (hk : 0<k) (w : Word k) : Bool := decide (
  6≤(Finset.univ.image (support w)).card ∧
  ∀ e : EarChoice,GoodSupport (present e) w → geometryCheck hk (present e) w=true)

theorem owner_bound : 15 ≤ 17 := by decide
theorem owner_minimum : 3 ≤ 15 := by decide
theorem shell_bound {k : Nat} (hk : k ≤ 11) : k ≤ 17 :=
  hk.trans (by decide : 11 ≤ 17)

noncomputable section
open scoped Classical
variable {R : ℝ} {k : ℕ} {C : ActualCompetitor R} {w : Word k}
variable (D : ActualBoundaryDiagram C (support w))
variable (hk : k≤11) (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 15 k)
variable (hr : D.relabel=toBoundary owner_bound owner_minimum (shell_bound hk) r)

include hr in
theorem owner_binding (a : Fin 15) : D.owner a=
    DiskCovering.N27.Lower.B15.Classification.FifteenOwnerEars.site C D.count (owner r a) := by
  rw [D.owner_binding,hr]
  rfl

theorem owner_ear_pair (a : Fin 15) :
    (owner r (prevOwner a)=prevOwner (owner r a) ∧
      owner r (nextOwner a)=nextOwner (owner r a)) ∨
    (owner r (prevOwner a)=nextOwner (owner r a) ∧
      owner r (nextOwner a)=prevOwner (owner r a)) := by
  have h : ∀ reverse : Bool,∀ base a : Fin 15,
      let q : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 15 1 := ⟨reverse,base,false,0⟩
      (owner q (prevOwner a)=prevOwner (owner q a) ∧
        owner q (nextOwner a)=nextOwner (owner q a)) ∨
      (owner q (prevOwner a)=nextOwner (owner q a) ∧
        owner q (nextOwner a)=prevOwner (owner q a)) := by native_decide
  exact h r.ownerReverse r.ownerBase a

def EarRealized : EarChoice → Prop
  | none => True
  | some a => ∃ f : C.Face,f.val={D.owner (prevOwner a),D.owner a,D.owner (nextOwner a)}

include hr in
theorem actual_choice : ∃ e : EarChoice,
    Residual.ActiveDiagram.activeSet D=present e ∧ EarRealized D e := by
  have hactive : ∀ a : Fin 15,a∈Residual.ActiveDiagram.activeSet D ↔
      ¬DiskCovering.N27.Lower.B15.Classification.FifteenOwnerEars.Ear C D.count (owner r a) := by
    intro a
    rw [Residual.ActiveDiagram.activeSet_iff_nonowner,owner_binding D hk r hr]
    exact DiskCovering.N27.Lower.B15.Classification.FifteenOwnerEars.has_nonowner_neighbor_iff C D.count _
  by_cases he : ∃ a : Fin 15,DiskCovering.N27.Lower.B15.Classification.FifteenOwnerEars.Ear C D.count (owner r a)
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
        exact (ownerEquiv (by decide) r).injective
          (DiskCovering.N27.Lower.B15.Classification.FifteenOwnerEars.ear_unique C D.count hb ha)
    · obtain ⟨f,hf⟩ := DiskCovering.N27.Lower.B15.Classification.FifteenOwnerEars.ear_face C D.count _ ha
      refine ⟨f,?_⟩
      rw [owner_binding D hk r hr,owner_binding D hk r hr,owner_binding D hk r hr]
      rcases owner_ear_pair r a with ⟨hl,hr⟩|⟨hl,hr⟩
      · rw [hl, hr]
        exact hf
      · rw [hl, hr]
        simpa only [Finset.insert_comm, Finset.pair_comm, prevOwner, nextOwner,
          Elimination.AdditionalPath.Residual.FifteenTwoEars.prev, Elimination.AdditionalPath.Residual.FifteenTwoEars.next] using hf
  · refine ⟨none,?_,True.intro⟩
    ext a
    rw [hactive]
    simp only [present,Finset.mem_univ]
    exact iff_true_intro (fun ha => he ⟨a,ha⟩)

variable (hk0 : 0<k) (e : EarChoice) (he : Residual.ActiveDiagram.activeSet D=present e)
variable (hformat : format hk0 w=true)

include he in
theorem good_support : GoodSupport (present e) w := by
  intro j
  rw [← he]
  exact Residual.ActiveDiagram.support_mem D j

include hformat in
theorem used_ge_six : 6≤(Finset.univ.image (support w)).card := by
  have h := hformat
  unfold format at h
  exact (of_decide_eq_true h).1

include he hformat in
theorem actual_geometry : geometryCheck hk0 (Residual.ActiveDiagram.activeSet D) w=true := by
  rw [he]
  have h := hformat
  unfold format at h
  exact (of_decide_eq_true h).2 e (good_support D e he)

include he hformat in
theorem actual_color_check : collarBoundaryCheck (Residual.ActiveDiagram.support D)
    (color hk0 (Residual.ActiveDiagram.activeSet D) w)=true := by
  have h := actual_geometry D hk0 e he hformat
  have hg : GoodSupport (Residual.ActiveDiagram.activeSet D) w := Residual.ActiveDiagram.support_mem D
  rw [geometryCheck,dite_eq_left hg,Bool.and_eq_true] at h
  exact h.1

include he hformat in
theorem owner_shell_iff (ha : C.outsideBlock.card=0) (a : Fin 15) (j : Fin k) :
    VoronoiAdjacent C.centers (D.owner a) (D.shell j) ↔
      a∈near (collarFaces hk0 (present e) w) j := by
  have h := actual_geometry D hk0 e he hformat
  have hg : GoodSupport (Residual.ActiveDiagram.activeSet D) w := Residual.ActiveDiagram.support_mem D
  rw [geometryCheck,dite_eq_left hg,Bool.and_eq_true] at h
  have hn := (of_decide_eq_true h.2) a j
  rw [Residual.ActiveDiagram.owner_shell_adj_iff D (by decide : 15≤17)
    (used_ge_six hk0 hformat) ha (color hk0 (Residual.ActiveDiagram.activeSet D) w)
    (actual_color_check D hk0 e he hformat)]
  change (∃ i,subsetOrder (Residual.ActiveDiagram.activeSet D) i=a ∧
    collarRelated (rankSupport (Residual.ActiveDiagram.activeSet D) w hg)
      (color hk0 (Residual.ActiveDiagram.activeSet D) w) i j) ↔ _
  rw [← hn,he]

variable (vertex : Fin 27 → Fin C.siteCount)
variable (ho : ∀ a,vertex (ownerLabel a)=D.owner a)
variable (hs : ∀ j,vertex (shellLabel hk j)=D.shell j)

theorem triple_realized (a b c : Fin 27) (f : C.Face)
    (hf : f.val={vertex a,vertex b,vertex c}) :
    FaceRealized C vertex {a.val,b.val,c.val} := by
  apply face_of_actual C vertex _ f
  intro v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with hv|hv|hv
  all_goals have hev := Fin.ext hv
  all_goals rw [hev,hf]
  all_goals simp

include ho hs in
theorem support_realized : FacesRealized C vertex (supportFaces w) := by
  intro F hF
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hF
  apply triple_realized vertex (shellLabel hk j) (shellLabel hk (finRotate k j))
    (ownerLabel (support w j)) (D.outerFace j)
  simpa only [ho,hs] using D.outer_labels j

include he hformat ho hs in
theorem collar_realized (ha : C.outsideBlock.card=0) :
    FacesRealized C vertex (collarFaces hk0 (Residual.ActiveDiagram.activeSet D) w) := by
  intro F hF
  rcases Finset.mem_union.mp hF with hsup|hout
  · exact support_realized D hk vertex ho hs F hsup
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hout
    obtain ⟨f,hf⟩ := Residual.ActiveDiagram.outer_face D (by decide : 15≤17)
      (used_ge_six hk0 hformat) ha (color hk0 (Residual.ActiveDiagram.activeSet D) w)
      (actual_color_check D hk0 e he hformat) i
    apply triple_realized vertex (ownerLabel (subsetOrder _ i))
      (ownerLabel (subsetOrder _ (finRotate _ i)))
      (shellLabel hk (color hk0 _ w i)) f
    simpa only [ho,hs,Residual.ActiveDiagram.embed] using hf

include he hformat ho hs in
theorem annulus_realized (ha : C.outsideBlock.card=0) (hear : EarRealized D e) :
    FacesRealized C vertex (annulus hk0 w e) := by
  intro F hF
  rcases Finset.mem_union.mp hF with hm|hearF
  · rw [← he] at hm
    exact collar_realized D hk hk0 e he hformat vertex ho hs ha F hm
  · cases e with
    | none => simp only [earFaces,Finset.notMem_empty] at hearF
    | some a =>
      have hF : F={(prevOwner a).val,a.val,(nextOwner a).val} := Finset.mem_singleton.mp hearF
      subst F
      obtain ⟨f,hf⟩ := hear
      apply triple_realized vertex (ownerLabel (prevOwner a)) (ownerLabel a)
        (ownerLabel (nextOwner a)) f
      simpa only [ho] using hf


end
end DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus
