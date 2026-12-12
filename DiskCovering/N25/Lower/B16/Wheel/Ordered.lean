module

public import DiskCovering.N25.Lower.B16.UniformWord
public import DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.Lift

@[expose] public section

/-! The outer word is read in one order on the actual sixteen switches. The
seven-support bound rules out a long complementary step without any new
enumeration. The wheel row supplies all eight original hub faces. -/

namespace DiskCovering.N25.Lower.B16.Wheel
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open B15.K9.Exterior.SupportOrder.NineExterior
open scoped BigOperators Classical
noncomputable section

instance : NeZero Classification.B16CoreData.actual.size :=
  ⟨by rw [Classification.B16CoreData.actual_size]; decide⟩

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)

def support (i : Fin 8) : Fin 16 :=
  Fin.cast hB (C.centralSupporter C.centralBoundary (sourceIndex C hB i))

private theorem source_next (i : Fin 8) :
    sourceIndex C hB (finRotate 8 i)=finRotate C.centralBoundary.size (sourceIndex C hB i) := by
  apply Fin.ext
  simp only [sourceIndex,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,
    Classification.B16CoreActual.boundary_size C C.centralBoundary hB]

private theorem prev_next (i : Fin 8) : previousShell (nextShell i)=i := by
  apply Fin.ext
  change ((i.val+1)%8+7)%8=i.val
  have := i.isLt
  omega

private theorem next_prev (i : Fin 8) : finRotate 8 (previousShell i)=i := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change ((i.val+7)%8+1)%8=i.val
  have := i.isLt
  omega

private theorem separation : SupportSeparation (support C hB) := by
  let D := C.centralBoundary
  let e := sourceIndex C hB
  let s := support C hB
  have H := actual_support_separation C D
  have hp (i j : Fin 8) : B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (e i) (e j) = B15.K9.Exterior.SupportOrder.NineExterior.Arc.position i j := by
    simp [e,sourceIndex,B15.K9.Exterior.SupportOrder.NineExterior.Arc.position,Classification.B16CoreActual.boundary_size C D hB,D]
  have ho (i j : Fin 8) : B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (C.centralSupporter D (e i)) (C.centralSupporter D (e j)) =
      B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s i) (s j) := by
    simp [B15.K9.Exterior.SupportOrder.NineExterior.Arc.position,s,support,e,hB,D]
  constructor
  · intro a b i j hi hj
    have h := H.outside_arc (e a) (e b) (e i) (e j)
      (by simpa only [ho] using hi) (by simpa only [ho] using hj)
    simpa only [hp] using h
  · intro a b i j hab hi hj
    have eqn (k l : Fin 8) : C.centralSupporter D (e k)=C.centralSupporter D (e l) ↔ s k=s l :=
      ⟨fun h => congrArg (Fin.cast hB) h,fun h => Fin.ext (congrArg (Fin.val (n:=16)) h)⟩
    have h := H.repeated (e a) (e b) (e i) (e j) ((eqn a b).mpr hab)
      (fun x => hi ((eqn i a).mp x)) (fun x => hj ((eqn j a).mp x))
    simpa only [hp] using h

theorem seven (P : CatalogPlacement C hB) :
    7≤(Finset.univ.image (support C hB)).card := by
  let A := P.usedOwners
  have sub : A.image (Fin.cast hB) ⊆ Finset.univ.image (support C hB) := by
    intro v hv
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show o∈Finset.univ.image P.ownerIndex from ho)
    exact Finset.mem_image.mpr ⟨P.edgeStart i,Finset.mem_univ _,rfl⟩
  have hi : Function.Injective (Fin.cast hB) := fun _ _ he => Fin.ext (congrArg (Fin.val (n:=16)) he)
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ hi] at card
  exact P.owner_count.trans card

private theorem nonconstant (P : CatalogPlacement C hB) :
    ∃ i : Fin 8,support C hB i≠support C hB 0 := by
  by_contra! h
  have hc : Finset.univ.image (support C hB) ⊆ {support C hB 0} := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_singleton.mpr (h v)
  have hcard := Finset.card_le_card hc
  rw [Finset.card_singleton] at hcard
  have := seven C hB P
  omega

private theorem two_edge (i : Fin 8) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan (support C hB i) (support C hB (finRotate 8 i)) ≤ 5 := by
  let D := C.centralBoundary
  let j := sourceIndex C hB i
  let k := finRotate D.size j
  have a : VoronoiAdjacent C.center (C.boundary.owner (C.centralSupporter D j)) (D.vertex k) := by
    rw [C.centralSupporter_owner]
    exact C.central_support_right_adj D j
  have b : VoronoiAdjacent C.center (D.vertex k) (C.boundary.owner (C.centralSupporter D k)) := by
    rw [C.centralSupporter_owner]
    exact (C.central_support_left_adj D k).symm
  let p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.center).Walk
      (C.boundary.owner (C.centralSupporter D j)) (C.boundary.owner (C.centralSupporter D k)) :=
    .cons a (.cons b .nil)
  have span := Classification.BoundaryArcBounds.two_step_owner_span C p (show p.length≤2 from le_rfl)
  change DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan (Fin.cast hB (C.centralSupporter D j))
    (Fin.cast hB (C.centralSupporter D (sourceIndex C hB (finRotate 8 i))))≤5
  rw [source_next]
  simpa only [DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan,Fin.val_cast,hB] using span

private theorem five_steps (P : CatalogPlacement C hB) (L : B15.K9.Exterior.SupportOrder.NineExterior.Lift.CyclicLift (support C hB))
    (i : Fin 8) : L.increment i≤5 := by
  let s := support C hB
  let q := if L.reverse then s i else s (finRotate 8 i)
  have complement (j : Fin 8) : B15.K9.Exterior.SupportOrder.NineExterior.Arc.position q (s j) ≤ 16-L.increment i := by
    have h := L.complement_arc_bound i j
    cases hr : L.reverse <;> simpa only [s,q,hr,Bool.false_eq_true,ite_false,ite_true] using h
  have noLong : L.increment i≤10 := by
    by_contra! larger
    have sub : Finset.univ.image s ⊆ (Finset.range 6).image (B15.K9.Exterior.SupportOrder.NineExterior.Arc.point q) := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      have := complement j
      exact Finset.mem_image.mpr ⟨B15.K9.Exterior.SupportOrder.NineExterior.Arc.position q (s j),Finset.mem_range.mpr (by omega),B15.K9.Exterior.SupportOrder.NineExterior.Arc.point_position q _⟩
    have imageBound : ((Finset.range 6).image (B15.K9.Exterior.SupportOrder.NineExterior.Arc.point q)).card≤(Finset.range 6).card := Finset.card_image_le
    have bound := (Finset.card_le_card sub).trans imageBound
    have := seven C hB P
    simp only [Finset.card_range] at bound
    change (Finset.univ.image (support C hB)).card≤6 at bound
    omega
  rw [L.increment_eq_position (nonconstant C hB P)] at noLong ⊢
  have span := two_edge C hB i
  have := (s i).isLt
  have := (s (finRotate 8 i)).isLt
  change DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan (s i) (s (finRotate 8 i))≤5 at span
  change (if L.reverse then B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s (finRotate 8 i)) (s i) else B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s i) (s (finRotate 8 i)))≤10 at noLong
  change (if L.reverse then B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s (finRotate 8 i)) (s i) else B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (s i) (s (finRotate 8 i)))≤5
  cases h : L.reverse <;> simp only [h,Bool.false_eq_true,ite_false,ite_true,
    B15.K9.Exterior.SupportOrder.NineExterior.Arc.position,DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan] at noLong span ⊢ <;> omega

structure Ordered where
  reverse : Bool
  steps : Fin 8 → Nat
  total : (∑ i,steps i)=16
  short : ∀ i,steps i≤5
  advance : ∀ i,previousSupport C hB (nextShell i)=moveOwner reverse (previousSupport C hB i) (steps i)
  sevenOwners : 7≤(Finset.univ.image (support C hB)).card

theorem ordered (P : CatalogPlacement C hB) : Nonempty (Ordered C hB) := by
  let s := support C hB
  obtain ⟨L⟩ := B15.K9.Exterior.SupportOrder.NineExterior.Lift.exists_cyclic_lift s (separation C hB) (nonconstant C hB P)
  have perm (i : Fin 8) : (finRotate 8).symm i=previousShell i := by
    apply (finRotate 8).injective
    rw [Equiv.apply_symm_apply,next_prev]
  refine ⟨⟨L.reverse,fun i => L.increment (previousShell i),?_,fun i => five_steps C hB P L _,?_,seven C hB P⟩⟩
  · simpa only [←perm] using ((Equiv.sum_comp (finRotate 8).symm L.increment).trans L.increment_sum)
  · intro i
    let j := previousShell i
    have hv := L.increment_eq_position (nonconstant C hB P) j
    rw [show finRotate 8 j=i from next_prev i] at hv
    change s (previousShell (nextShell i))=moveOwner L.reverse (s j) (L.increment j)
    rw [prev_next,hv]
    apply Fin.ext
    have := (s i).isLt
    have := (s j).isLt
    cases hr : L.reverse <;> simp only [Bool.false_eq_true,ite_false,ite_true,moveOwner,
      B15.K9.Exterior.SupportOrder.NineExterior.Arc.position,Fin.val_mk] <;> omega

theorem wheel_neighbors (P : CatalogPlacement C hB) (core : P.row=21) :
    (Classification.B16CoreActual.neighbors C C.centralBoundary hB).card=8 := by
  have spokeFaces : ∀ i : Fin 8,
      {8,i.val,(nextShell i).val}∈Classification.B16CoreModel.catalogFaces Classification.B16CoreData.actual 21 := by
    decide +kernel
  have perm : Function.Injective P.shellIndex := by
    intro i j he
    have h := congrArg Fin.val he
    have hs := P.shift.isLt
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    cases v : P.reversed <;> simp [Classification.B16CandidateSource.CatalogPlacement.shellIndex,Classification.B16CoreModel.turnVertex,v,hi,hj] at h <;> omega
  have allHub (v : Fin 8) : Classification.B16CoreActual.graph C C.centralBoundary hB 8 (Classification.B16CoreModel.shellVertex v) := by
    obtain ⟨i,rfl⟩ := Finite.surjective_of_injective perm v
    let f : Finset Nat := {8,i.val,(nextShell i).val}
    obtain ⟨F,_,hf⟩ := P.originalFace f (by rw [core]; exact spokeFaces i)
    have hi := hf (Classification.B16CoreModel.shellVertex i) (by change i.val∈f; simp [f])
    have hd := hf 8 (by change 8∈f; simp [f])
    have hn : P.site 8≠P.site (Classification.B16CoreModel.shellVertex i) := by
      intro e
      have hv := congrArg Fin.val ((Classification.B16CoreActual.label C C.centralBoundary hB).injective e)
      change 8=(P.shellIndex i).val at hv
      have := (P.shellIndex i).isLt
      omega
    exact ⟨hn,F.witness,F.witness_mem C.general_position.no_three _ hd,F.witness_mem C.general_position.no_three _ hi⟩
  have full : Classification.B16CoreModel.pullHub (Classification.B16CoreActual.graph C C.centralBoundary hB)=Finset.univ := by
    ext i
    simp only [Classification.B16CoreModel.pullHub,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact allHub i
  rw [Classification.B16CoreActual.neighbors,Classification.B16CoreModel.pullNeighbors_card,full,Finset.card_univ]; rfl

private theorem prev_ne (i : Fin 8) : previousShell i≠i := by
  intro eqn
  have hv := congrArg Fin.val eqn
  have := i.isLt
  change (i.val+7)%8=i.val at hv
  omega

private theorem prev2_ne (i : Fin 8) : previousShell (previousShell i)≠i := by
  intro eqn
  have hv := congrArg Fin.val eqn
  have := i.isLt
  change ((i.val+7)%8+7)%8=i.val at hv
  omega

theorem Ordered.zero_iff (A : Ordered C hB) (i : Fin 8) :
    A.steps i=0 ↔ support C hB (previousShell i)=support C hB i := by
  have h := A.advance i
  change support C hB (previousShell (nextShell i))=
    moveOwner A.reverse (support C hB (previousShell i)) (A.steps i) at h
  rw [prev_next] at h
  constructor
  · intro z
    rw [z] at h
    have hv := congrArg Fin.val h
    apply Fin.ext
    have := (support C hB i).isLt
    have := (support C hB (previousShell i)).isLt
    cases hr : A.reverse <;> simp [moveOwner,hr] at hv <;> omega
  · intro e
    rw [e] at h
    have hv := congrArg Fin.val h
    have := A.short i
    have := (support C hB i).isLt
    cases hr : A.reverse <;> simp [moveOwner,hr] at hv <;> omega

/-- Two different zero increments remove two redundant indices from the
image of the actual support map. The remaining six cannot cover its seven
distinct physical owners. -/
theorem Ordered.zero_unique (A : Ordered C hB) (i j : Fin 8)
    (hi : A.steps i=0) (hj : A.steps j=0) : i=j := by
  by_contra distinct
  let s := support C hB
  let rest := (Finset.univ.erase i).erase j
  have ei : s (previousShell i)=s i := (Ordered.zero_iff C hB A i).mp hi
  have ej : s (previousShell j)=s j := (Ordered.zero_iff C hB A j).mp hj
  have pick (k : Fin 8) (ki : k≠i) (kj : k≠j) : k∈rest := by simp [rest,ki,kj]
  have member_i : s i∈rest.image s := by
    by_cases e : previousShell i=j
    · have n : previousShell j≠i := by rw [←e]; exact prev2_ne i
      exact Finset.mem_image.mpr ⟨previousShell j,pick _ n (prev_ne j),ej.trans (e ▸ ei)⟩
    · exact Finset.mem_image.mpr ⟨previousShell i,pick _ (prev_ne i) e,ei⟩
  have member_j : s j∈rest.image s := by
    by_cases e : previousShell j=i
    · rw [←ej,e]
      exact member_i
    · exact Finset.mem_image.mpr ⟨previousShell j,pick _ e (prev_ne j),ej⟩
  have sub : Finset.univ.image s⊆rest.image s := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    by_cases hi : k=i
    · simpa only [hi] using member_i
    by_cases hj : k=j
    · simpa only [hj] using member_j
    exact Finset.mem_image.mpr ⟨k,pick k hi hj,rfl⟩
  have card := (Finset.card_le_card sub).trans (show (rest.image s).card≤rest.card from Finset.card_image_le)
  have hrest : rest.card=6 := by
    have hj : j∈(Finset.univ : Finset (Fin 8)).erase i := by simp [Ne.symm distinct]
    rw [show rest=((Finset.univ : Finset (Fin 8)).erase i).erase j from rfl,
      Finset.card_erase_of_mem hj,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
  have upper : (Finset.univ.image (support C hB)).card≤6 := card.trans_eq hrest
  have := A.sevenOwners
  omega

def Ordered.zeroMask (A : Ordered C hB) : Finset (Fin 8) :=
  Finset.univ.filter fun i => A.steps i=0

theorem Ordered.mask (A : Ordered C hB) :
    Ordered.zeroMask C hB A=∅ ∨ ∃ i : Fin 8,Ordered.zeroMask C hB A={i} := by
  have hc : (Ordered.zeroMask C hB A).card≤1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    exact Ordered.zero_unique C hB A a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  by_cases hz : (Ordered.zeroMask C hB A).card=0
  · exact Or.inl (Finset.card_eq_zero.mp hz)
  · exact Or.inr (Finset.card_eq_one.mp (by omega))

/-- When the measured word is uniform and every original owner edge has
span one, the original annular link supplies the middle owner at every shell. -/
theorem uniform_of_steps (P : CatalogPlacement C hB) (hw : P.row=21) (A : Ordered C hB)
    (simple : Classification.Annulus.SingleSteps C) (flat : ∀ i,A.steps i=2) :
    UniformTwoSteps C hB :=
  DiskCovering.N25.Lower.B16.UniformWord.uniform C hB ⟨wheel_neighbors C hB P hw,simple,A.reverse,fun i => by simpa only [flat] using A.advance i⟩

end
end DiskCovering.N25.Lower.B16.Wheel
