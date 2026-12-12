module

public import DiskCovering.N15.Lower.Classification.MixedTransitions
public import DiskCovering.N15.Lower.Classification.Annulus
meta import DiskCovering.N15.Lower.Classification.MixedTransitions
meta import DiskCovering.N15.Lower.Classification.Annulus

@[expose] public section

/-!
Literal original-owner marking and full inner word of a real competitor.
Ear middles repeat the inner label of their bypass edge.  All other labels
are the unique BBI inner labels just constructed from actual incidence.
The only cyclic shift selects a real guard as the first original owner;
all ear, guard, and face identities retain that same shift.
-/

namespace DiskCovering.N15.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section
namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

structure MarkedWord (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) where
  length_eq : c.length = 15-D.boundaryCount
  shift : Fin D.boundaryCount
  marking : DiskCovering.N15.Lower.Classification.Annulus.Marking D.boundaryCount
  valid : DiskCovering.N15.Lower.Classification.Annulus.ValidMarking marking
  word : Fin D.boundaryCount → Fin (15-D.boundaryCount)
  noChange : DiskCovering.N15.Lower.Classification.Annulus.NoChangeOutsideGuards marking word
  transitions : DiskCovering.N15.Lower.Classification.Annulus.GuardTransitions marking word
  ear_iff : ∀ b, marking b = 1 ↔ D.EarMiddle (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex shift b)
  guard_iff : ∀ b, marking b = 2 ↔
    ∃ j : Fin c.length,(D.cycleSupport c j).guard = DiskCovering.N15.Lower.Classification.Annulus.shiftIndex shift b
  word_active : ∀ b, marking b ≠ 1 → ∀ i : Fin D.activeCount,
    D.activeOwnerIndex i = DiskCovering.N15.Lower.Classification.Annulus.shiftIndex shift b →
    c.vertex (Fin.cast length_eq.symm (word b)) = D.activeCircleInner hρ hB i
  guard_pair : ∀ b (j : Fin c.length),
    (D.cycleSupport c j).guard = DiskCovering.N15.Lower.Classification.Annulus.shiftIndex shift b →
    ({c.vertex (Fin.cast length_eq.symm (word (DiskCovering.N15.Lower.Classification.Annulus.previous b))),
       c.vertex (Fin.cast length_eq.symm (word b))} : Finset (Fin D.prepared.m)) =
      {c.vertex j,c.vertex (finRotate c.length j)}

/-- Actual three-way labels before selecting a cyclic starting guard. -/
def originalMarking (c : SimpleCycle D.reducedInnerEdges) : DiskCovering.N15.Lower.Classification.Annulus.Marking D.boundaryCount := by
  classical
  exact fun b => if D.EarMiddle b then 1 else
    if ∃ j : Fin c.length,(D.cycleSupport c j).guard = b then 2 else 0

theorem originalMarking_ear (c : SimpleCycle D.reducedInnerEdges) (b : Fin D.boundaryCount) :
    D.originalMarking c b = 1 ↔ D.EarMiddle b := by
  classical
  by_cases he : D.EarMiddle b
  · simp [originalMarking,he]
  · by_cases hg : ∃ j : Fin c.length, (D.cycleSupport c j).guard = b <;>
      simp [originalMarking,he,hg]

theorem originalMarking_guard (hρ : ρ < radiusMajorant)
    (c : SimpleCycle D.reducedInnerEdges) (b : Fin D.boundaryCount) :
    D.originalMarking c b = 2 ↔ ∃ j : Fin c.length,(D.cycleSupport c j).guard = b := by
  classical
  by_cases hg : ∃ j : Fin c.length,(D.cycleSupport c j).guard = b
  · obtain ⟨j,hj⟩ := hg
    have hb : ¬ D.EarMiddle b := by
      rw [←hj]
      exact D.cycleSupport_guard_active hρ c j
    simp [originalMarking,hb,show ∃ j,(D.cycleSupport c j).guard = b from ⟨j,hj⟩]
  · by_cases hb : D.EarMiddle b <;> simp [originalMarking,hb,hg]

private theorem cuts_length_ten : ∀ M : DiskCovering.N15.Lower.Classification.Annulus.Marking 10,
    (DiskCovering.N15.Lower.Classification.Annulus.cuts M).length = (Finset.univ.filter (fun b : Fin 10 => M b = 2)).card := by
  native_decide

private theorem cuts_length_eleven : ∀ M : DiskCovering.N15.Lower.Classification.Annulus.Marking 11,
    (DiskCovering.N15.Lower.Classification.Annulus.cuts M).length = (Finset.univ.filter (fun b : Fin 11 => M b = 2)).card := by
  native_decide

private theorem cuts_length {B : ℕ} (hB : B = 10 ∨ B = 11) (M : DiskCovering.N15.Lower.Classification.Annulus.Marking B) :
    (DiskCovering.N15.Lower.Classification.Annulus.cuts M).length = (Finset.univ.filter (fun b : Fin B => M b = 2)).card := by
  rcases hB with rfl | rfl
  · exact cuts_length_ten M
  · exact cuts_length_eleven M

private theorem markAt_next {B : ℕ} (M : DiskCovering.N15.Lower.Classification.Annulus.Marking B) (b : Fin B) :
    DiskCovering.N15.Lower.Classification.Annulus.markAt M (b.val+1) = M (finRotate B b) := by
  have hB : 0 < B := Nat.zero_lt_of_lt b.isLt
  rw [DiskCovering.N15.Lower.Classification.Annulus.markAt,dite_eq_left hB]
  congr 1
  apply Fin.ext
  exact (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val b).symm

theorem originalMarking_cyclic (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges)
    (hlen : c.length = 15-D.boundaryCount)
    (hcard : (guardOwners (D.supportedCycle c).guard).card = c.length) :
    DiskCovering.N15.Lower.Classification.Annulus.CyclicMarking (D.originalMarking c) := by
  classical
  refine ⟨hB,?_,?_,?_⟩
  · rw [cuts_length hB]
    have hf : (Finset.univ.filter (fun b : Fin D.boundaryCount => D.originalMarking c b = 2)) =
        guardOwners (D.supportedCycle c).guard := by
      ext b
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,D.originalMarking_guard hρ c,
        guardOwners,Finset.mem_image,Finset.mem_univ,true_and] ; rfl
    rw [hf,hcard,hlen]
  · intro b hb
    rw [markAt_next]
    intro hn
    have he := (D.originalMarking_ear c b).mp hb
    have hnext := (D.originalMarking_ear c (finRotate D.boundaryCount b)).mp hn
    apply D.ear_not_next hρ hB b he
    simpa only [(DiskCovering.N15.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.cycle)] using hnext
  · intro h10 b hb
    obtain ⟨f,hf⟩ := (D.originalMarking_ear c b).mp hb
    have hm := (D.mem_faceTypes 3 f).mpr (EarMiddle.face_is_BBB D hf)
    rw [(D.no_ears_or_chords_ten hρ h10).1] at hm
    exact Finset.notMem_empty _ hm

private theorem cast_rotate {n m : ℕ} (h : n = m) (i : Fin n) :
    Fin.cast h (finRotate n i) = finRotate m (Fin.cast h i) := by subst m; rfl

/-- The cast changes the core index type; the original site label is
retained and is still injective. -/
def coreLabel (c : SimpleCycle D.reducedInnerEdges)
    (hlen : c.length = 15-D.boundaryCount) (i : Fin (15-D.boundaryCount)) :
    Fin D.prepared.m := c.vertex (Fin.cast hlen.symm i)

theorem coreLabel_injective (c : SimpleCycle D.reducedInnerEdges)
    (hlen : c.length = 15-D.boundaryCount) : Function.Injective (D.coreLabel c hlen) := by
  intro i j hij
  apply Fin.ext
  have h := c.vertex_injective hij
  exact congrArg (fun x : Fin c.length => x.val) h

@[simp] theorem coreLabel_cast (c : SimpleCycle D.reducedInnerEdges)
    (hlen : c.length = 15-D.boundaryCount) (j : Fin c.length) :
    D.coreLabel c hlen (Fin.cast hlen j) = c.vertex j := by
  simp [coreLabel]

/-- Project an original owner to the active edge beginning there, or to
its predecessor's bypass edge when the owner is a deleted ear middle. -/
def projectOwner (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (b : Fin D.boundaryCount) :
    Fin D.activeCount := DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.project hB D.earMask (D.earMask_valid hρ hB) b

theorem projectOwner_active (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (b : Fin D.boundaryCount)
    (hb : D.IsActiveOwner b) : D.activeOwnerIndex (D.projectOwner hρ hB b) = b := by
  have hm := (D.earMask_false_iff b).mpr hb
  have hp := DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.enum_project hB D.earMask (D.earMask_valid hρ hB) b
  simpa only [activeOwnerIndex,projectOwner,DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.ownerAnchor,hm,
    Bool.false_eq_true,ite_false] using hp

theorem projectOwner_prev_ear (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (b : Fin D.boundaryCount)
    (hb : D.EarMiddle b) :
    D.projectOwner hρ hB b = D.projectOwner hρ hB (DiskCovering.N15.Lower.Classification.Annulus.previous b) :=
  DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.project_prev_of_ear hB D.earMask (D.earMask_valid hρ hB) b
    ((D.earMask_true_iff b).mpr hb)

theorem projectOwner_prev_active (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11) (b : Fin D.boundaryCount)
    (hb : D.IsActiveOwner b) :
    D.projectOwner hρ hB (DiskCovering.N15.Lower.Classification.Annulus.previous b) =
      (finRotate D.activeCount).symm (D.projectOwner hρ hB b) :=
  DiskCovering.N15.Lower.Geometry.FiniteActiveCycle.project_prev_of_active hB D.earMask (D.earMask_valid hρ hB) b
    ((D.earMask_false_iff b).mpr hb)

def originalWord (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (hkI : c.length = D.innerCount)
    (hlen : c.length = 15-D.boundaryCount) (b : Fin D.boundaryCount) :
    Fin (15-D.boundaryCount) :=
  Fin.cast hlen ((HamiltonianInnerRing.ofCycle D c hkI).unlabel
    (D.activeCircleInner hρ hB (D.projectOwner hρ hB b))
    (D.activeCircleInner_isInner hρ hB (D.projectOwner hρ hB b)))

/-- The full word letter denotes precisely its original real inner site. -/
theorem originalWord_label (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (hkI : c.length = D.innerCount)
    (hlen : c.length = 15-D.boundaryCount) (b : Fin D.boundaryCount) :
    D.coreLabel c hlen (D.originalWord hρ hB c hkI hlen b) =
      D.activeCircleInner hρ hB (D.projectOwner hρ hB b) := by
  let R := HamiltonianInnerRing.ofCycle D c hkI
  let u := D.activeCircleInner hρ hB (D.projectOwner hρ hB b)
  have hu := D.activeCircleInner_isInner hρ hB (D.projectOwner hρ hB b)
  change c.vertex (Fin.cast hlen.symm (Fin.cast hlen (R.unlabel u hu))) = u
  have he : Fin.cast hlen.symm (Fin.cast hlen (R.unlabel u hu)) = R.unlabel u hu := by
    apply Fin.ext
    rfl
  rw [he]
  exact R.vertex_unlabel u hu

theorem originalWord_active (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (hkI : c.length = D.innerCount)
    (hlen : c.length = 15-D.boundaryCount) (b : Fin D.boundaryCount)
    (hb : D.IsActiveOwner b) (i : Fin D.activeCount) (hi : D.activeOwnerIndex i = b) :
    D.coreLabel c hlen (D.originalWord hρ hB c hkI hlen b) = D.activeCircleInner hρ hB i := by
  rw [D.originalWord_label]
  have hp : D.projectOwner hρ hB b = i := D.activeOwnerIndex_injective hρ hB
    ((D.projectOwner_active hρ hB b hb).trans hi.symm)
  rw [hp]

/-- Repeating a bypass-edge label at its ear middle fills the original
owner word without creating a transition.  All other nonguards use the
actual two-incidence theorem from `MixedTransitions`. -/
theorem originalWord_noChange (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (hk45 : c.length = 4 ∨ c.length = 5)
    (hkI : c.length = D.innerCount) (hlen : c.length = 15-D.boundaryCount)
    (hweight : (∑ j : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex j))
      (D.prepared.center (c.vertex (finRotate c.length j)))) ≠ 0) :
    DiskCovering.N15.Lower.Classification.Annulus.NoChangeOutsideGuards (D.originalMarking c) (D.originalWord hρ hB c hkI hlen) := by
  intro b hb
  have hb' : D.originalMarking c b ≠ 2 := by simpa only [DiskCovering.N15.Lower.Classification.Annulus.markAt_fin] using hb
  apply D.coreLabel_injective c hlen
  rw [D.originalWord_label,D.originalWord_label]
  by_cases he : D.EarMiddle b
  · rw [D.projectOwner_prev_ear hρ hB b he]
  · have hprev := D.projectOwner_prev_active hρ hB b he
    rw [hprev]
    apply (D.active_nonguard_same_inner hρ hB c hk45 hkI hweight
      (D.projectOwner hρ hB b) ?_).symm
    intro j hj
    apply hb'
    apply (D.originalMarking_guard hρ c b).mpr
    exact ⟨j,hj.trans (D.projectOwner_active hρ hB b he)⟩

theorem originalWord_guard_labels (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (hk45 : c.length = 4 ∨ c.length = 5)
    (hkI : c.length = D.innerCount) (hlen : c.length = 15-D.boundaryCount)
    (hweight : (∑ j : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex j))
      (D.prepared.center (c.vertex (finRotate c.length j)))) ≠ 0)
    (hcard : (guardOwners (D.supportedCycle c).guard).card = c.length)
    (b : Fin D.boundaryCount) (j : Fin c.length)
    (hj : (D.cycleSupport c j).guard = b) :
    (D.coreLabel c hlen (D.originalWord hρ hB c hkI hlen (DiskCovering.N15.Lower.Classification.Annulus.previous b)) = c.vertex j ∧
      D.coreLabel c hlen (D.originalWord hρ hB c hkI hlen b) = c.vertex (finRotate c.length j)) ∨
    (D.coreLabel c hlen (D.originalWord hρ hB c hkI hlen (DiskCovering.N15.Lower.Classification.Annulus.previous b)) =
        c.vertex (finRotate c.length j) ∧
      D.coreLabel c hlen (D.originalWord hρ hB c hkI hlen b) = c.vertex j) := by
  have hb : D.IsActiveOwner b := by rw [←hj]; exact D.cycleSupport_guard_active hρ c j
  have he := D.projectOwner_active hρ hB b hb
  have hp := D.projectOwner_prev_active hρ hB b hb
  simp only [D.originalWord_label,hp]
  exact D.active_guard_inner_pair hρ hB c hk45 hkI hweight hcard
    (D.projectOwner hρ hB b) j (hj.trans he.symm)

theorem originalWord_guard_pair (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (hk45 : c.length = 4 ∨ c.length = 5)
    (hkI : c.length = D.innerCount) (hlen : c.length = 15-D.boundaryCount)
    (hweight : (∑ j : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex j))
      (D.prepared.center (c.vertex (finRotate c.length j)))) ≠ 0)
    (hcard : (guardOwners (D.supportedCycle c).guard).card = c.length)
    (b : Fin D.boundaryCount) (j : Fin c.length)
    (hj : (D.cycleSupport c j).guard = b) :
    ({D.coreLabel c hlen (D.originalWord hρ hB c hkI hlen (DiskCovering.N15.Lower.Classification.Annulus.previous b)),
      D.coreLabel c hlen (D.originalWord hρ hB c hkI hlen b)} : Finset (Fin D.prepared.m)) =
      {c.vertex j,c.vertex (finRotate c.length j)} := by
  rcases D.originalWord_guard_labels hρ hB c hk45 hkI hlen hweight hcard b j hj with h | h
  · rw [h.1,h.2]
  · rw [h.1,h.2,Finset.pair_comm]

theorem innerCycle_pairs_injective (c : SimpleCycle D.reducedInnerEdges) :
    Function.Injective (fun j =>
      ({c.vertex j,c.vertex (finRotate c.length j)} : Finset (Fin D.prepared.m))) := by
  intro i j he
  have hs : s(c.vertex i,c.vertex (finRotate c.length i)) =
      s(c.vertex j,c.vertex (finRotate c.length j)) := by
    apply DiskCovering.Geometry.UnitDiskVoronoi.sym2SiteSet_injective
    simpa only [Sym2.toFinset_mk_eq] using he
  rcases Sym2.eq_iff.mp hs with ⟨hs,_⟩ | ⟨h₁,h₂⟩
  · exact c.vertex_injective hs
  · have hre : (c.vertex (finRotate c.length i),c.vertex i) ∈ D.reducedInnerEdges := by
      simpa only [h₁,h₂] using c.edge_mem j
    exact False.elim (D.reducedInnerEdges_simple.2 _ (c.edge_mem i) hre)

theorem originalWord_transitions (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (hk45 : c.length = 4 ∨ c.length = 5)
    (hkI : c.length = D.innerCount) (hlen : c.length = 15-D.boundaryCount)
    (hweight : (∑ j : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex j))
      (D.prepared.center (c.vertex (finRotate c.length j)))) ≠ 0)
    (hcard : (guardOwners (D.supportedCycle c).guard).card = c.length) :
    DiskCovering.N15.Lower.Classification.Annulus.GuardTransitions (D.originalMarking c) (D.originalWord hρ hB c hkI hlen) := by
  constructor
  · intro b hb
    have hmark : D.originalMarking c b = 2 := by simpa only [DiskCovering.N15.Lower.Classification.Annulus.markAt_fin] using hb
    obtain ⟨j,hj⟩ := (D.originalMarking_guard hρ c b).mp hmark
    have hne : Fin.cast hlen j ≠ Fin.cast hlen (finRotate c.length j) := by
      intro he
      have hv := congrArg (D.coreLabel c hlen) he
      simp only [D.coreLabel_cast] at hv
      exact D.reducedInnerEdges_simple.1 _ (c.edge_mem j) hv
    have lift (b : Fin D.boundaryCount) (j : Fin c.length)
        (h : D.coreLabel c hlen (D.originalWord hρ hB c hkI hlen b) = c.vertex j) :
        D.originalWord hρ hB c hkI hlen b = Fin.cast hlen j :=
      D.coreLabel_injective c hlen (h.trans (D.coreLabel_cast c hlen j).symm)
    rcases D.originalWord_guard_labels hρ hB c hk45 hkI hlen hweight hcard b j hj with h | h
    · simp only [lift _ _ h.1,lift _ _ h.2]
      exact ⟨hne,Or.inl (cast_rotate hlen j)⟩
    · simp only [lift _ _ h.1,lift _ _ h.2]
      exact ⟨hne.symm,Or.inr (cast_rotate hlen j)⟩
  · intro b d hb hd he
    have hmb : D.originalMarking c b = 2 := by simpa only [DiskCovering.N15.Lower.Classification.Annulus.markAt_fin] using hb
    have hmd : D.originalMarking c d = 2 := by simpa only [DiskCovering.N15.Lower.Classification.Annulus.markAt_fin] using hd
    obtain ⟨j,hj⟩ := (D.originalMarking_guard hρ c b).mp hmb
    obtain ⟨k,hk⟩ := (D.originalMarking_guard hρ c d).mp hmd
    have himage := congrArg (fun S : Finset (Fin (15-D.boundaryCount)) =>
      S.image (D.coreLabel c hlen)) he
    simp only [Finset.image_insert,Finset.image_singleton] at himage
    have hjk : ({c.vertex j,c.vertex (finRotate c.length j)} : Finset (Fin D.prepared.m)) =
        {c.vertex k,c.vertex (finRotate c.length k)} := by
      calc
        _ = _ := (D.originalWord_guard_pair hρ hB c hk45 hkI hlen hweight hcard b j hj).symm
        _ = _ := himage
        _ = _ := D.originalWord_guard_pair hρ hB c hk45 hkI hlen hweight hcard d k hk
    have hidx := D.innerCycle_pairs_injective c hjk
    exact hj.symm.trans (by rw [hidx]; exact hk)

/-- A genuine real guard supplies the starting position.  Original owner
labels, ear middles, guards, and all inner letters are shifted together. -/
theorem markedWord_of_cycle (hρ : ρ < radiusMajorant)
    (hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11)
    (c : SimpleCycle D.reducedInnerEdges) (hk45 : c.length = 4 ∨ c.length = 5)
    (hkI : c.length = D.innerCount)
    (hweight : (∑ j : Fin c.length,DiskCovering.N15.Lower.Classification.SignedAngle.weight (D.prepared.center (c.vertex j))
      (D.prepared.center (c.vertex (finRotate c.length j)))) ≠ 0)
    (hcard : (guardOwners (D.supportedCycle c).guard).card = c.length)
    (hm : D.prepared.m = 15) : Nonempty (D.MarkedWord hρ hB c) := by
  have hlen : c.length = 15-D.boundaryCount := by
    have h := D.boundary_add_inner
    omega
  let M := D.originalMarking c
  let w := D.originalWord hρ hB c hkI hlen
  have hM := D.originalMarking_cyclic hρ hB c hlen hcard
  have hw := D.originalWord_noChange hρ hB c hk45 hkI hlen hweight
  have ht := D.originalWord_transitions hρ hB c hk45 hkI hlen hweight hcard
  let j₀ : Fin c.length := ⟨0,by rcases hk45 with h | h <;> omega⟩
  let shift := (D.cycleSupport c j₀).guard
  have hs : M shift = 2 := (D.originalMarking_guard hρ c shift).mpr ⟨j₀,rfl⟩
  let hvalid := DiskCovering.N15.Lower.Classification.Annulus.cyclicShiftMark_valid M hM shift hs
  refine ⟨{
    length_eq := hlen
    shift := shift
    marking := DiskCovering.N15.Lower.Classification.Annulus.shiftMark M shift
    valid := hvalid
    word := DiskCovering.N15.Lower.Classification.Annulus.shiftWord w shift
    noChange := DiskCovering.N15.Lower.Classification.Annulus.shiftWord_noChange M hB w hw shift
    transitions := DiskCovering.N15.Lower.Classification.Annulus.shiftWord_transitions M hB w ht shift
    ear_iff := ?_
    guard_iff := ?_
    word_active := ?_
    guard_pair := ?_
  }⟩
  · intro b
    exact D.originalMarking_ear c (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex shift b)
  · intro b
    exact D.originalMarking_guard hρ c (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex shift b)
  · intro b hb i hi
    have hactive : D.IsActiveOwner (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex shift b) := by
      intro he
      exact hb ((D.originalMarking_ear c _).mpr he)
    exact D.originalWord_active hρ hB c hkI hlen (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex shift b) hactive i hi
  · intro b j hj
    have hp := D.originalWord_guard_pair hρ hB c hk45 hkI hlen hweight hcard
      (DiskCovering.N15.Lower.Classification.Annulus.shiftIndex shift b) j hj
    simpa only [DiskCovering.N15.Lower.Classification.Annulus.shiftWord,←(DiskCovering.N15.Lower.Classification.Annulus.shiftIndex_spec hB shift).2 b,coreLabel] using hp

/-- The marked word is obtained from an arbitrary strict competitor;
all winding, cardinality, distinct-guard, and indexing data are discharged. -/
theorem exists_markedWord (hρ : ρ < radiusMajorant) :
    ∃ hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11,
      ∃ c : SimpleCycle D.reducedInnerEdges, Nonempty (D.MarkedWord hρ hB c) := by
  obtain ⟨c,hweight,hrays⟩ := D.exists_origin_winding_cycle hρ
  obtain ⟨hm,hkI,hcard,hcases⟩ := D.reducedInnerCycle_counts hρ c hrays
  have hB : D.boundaryCount = 10 ∨ D.boundaryCount = 11 := by
    rcases hcases with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hk45 : c.length = 4 ∨ c.length = 5 := by
    rcases hcases with h | h <;> omega
  exact ⟨hB,c,D.markedWord_of_cycle hρ hB c hk45 hkI hweight hcard hm⟩

end ActualBoundaryData
end
end DiskCovering.N15.Lower.Classification
