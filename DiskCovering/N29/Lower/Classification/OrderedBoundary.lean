module

public import DiskCovering.N29.Lower.Classification.OriginalFaces
public import DiskCovering.Geometry.Radial.BoundaryTurn

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Set Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open scoped Topology Classical

abbrev TurnBox (b : ℕ) := Fin (b+1) → Icc (0 : ℝ) 2

def cycleNext {b : ℕ} (i : Fin b) : Fin b := ⟨(i.val+1)%b, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def PairLabels {n b : ℕ} (owner : Fin b → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i => (owner i,owner (cycleNext i)))

/-- One lifted turn sequence for every incidence. Its bounded real coordinates
include both ends of the seam and preserve all weak nearest-site inequalities
through each entire closed arc. -/
def ArcFamily {n b : ℕ} (o : Fin b → Fin n) (e : Fin n → Point) (t : TurnBox b) : Prop :=
  ((t (Fin.last b)).val = (t 0).val + 1) ∧
  (∀ i : Fin b, (t i.castSucc).val ≤ (t i.succ).val) ∧
  (∀ i : Fin b, (t i.succ).val-(t i.castSucc).val ≤ 1/6) ∧
  ∀ (i : Fin b) (s : Icc (0 : ℝ) 1) (j : Fin n),
    let p := boundaryPoint ((1-s.val)*(t i.castSucc).val+s.val*(t i.succ).val)
    sqDist p (e (o i)) ≤ sqDist p (e j)

private theorem arcFamily_closed {n b : ℕ} (o : Fin b → Fin n) :
    IsClosed {v : (Fin n → Point) × TurnBox b | ArcFamily o v.1 v.2} := by
  unfold ArcFamily
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
  apply IsClosed.inter (isClosed_iInter (fun i => isClosed_le (by fun_prop) (by fun_prop)))
  apply IsClosed.inter (isClosed_iInter (fun i => isClosed_le (by fun_prop) continuous_const))
  exact isClosed_iInter (fun i => isClosed_iInter (fun s =>
    isClosed_iInter (fun j => isClosed_le (by fun_prop [boundaryPoint,sqDist])
      (by fun_prop [boundaryPoint,sqDist]))))

def Listed {n b : ℕ} (P : Finset (Fin n)) (pairs : Finset (Fin n × Fin n))
    (o : Fin b → Fin n) : Prop :=
  Function.Injective o ∧ Finset.univ.image o = P ∧ PairLabels o = pairs

def OrderedFamily {n : ℕ} (P : Finset (Fin n)) (pairs : Finset (Fin n × Fin n))
    (e : Fin n → Point) : Prop :=
  ∃ (o : Fin P.card → Fin n) (t : TurnBox P.card), Listed P pairs o ∧ ArcFamily o e t

private theorem ordered_closed {n : ℕ} (P : Finset (Fin n)) (pairs : Finset (Fin n × Fin n)) :
    IsClosed {e : Fin n → Point | OrderedFamily P pairs e} := by
  classical
  let O := {o : Fin P.card → Fin n // Listed P pairs o}
  have hset : {e : Fin n → Point | OrderedFamily P pairs e} =
    ⋃ o : O, Prod.fst '' {v : (Fin n → Point) × TurnBox P.card | ArcFamily o.val v.1 v.2} := by
    ext e
    constructor
    · rintro ⟨o,t,ho,ht⟩
      exact mem_iUnion.mpr ⟨⟨o,ho⟩,⟨(e,t),ht,rfl⟩⟩
    · intro he
      obtain ⟨o,⟨e',t⟩,h,rfl⟩ := mem_iUnion.mp he
      exact ⟨o.val,t,o.property,h⟩
  rw [hset]
  exact isClosed_iUnion_of_finite (fun o => isClosedMap_fst_of_compactSpace _ (arcFamily_closed o.val))

private theorem normalized_turns {n : ℕ} {e : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle e) (h : Geometry.Radial.RadialNormalization.NormalizedCover e R) (hr : R < 1/2) :
    ∃ t : TurnBox C.count, ArcFamily C.owner e t := by
  let shift := ⌊C.turns 0⌋
  have hlo : (shift : ℝ) ≤ C.turns 0 := Int.floor_le _
  have hhi : C.turns 0 < (shift : ℝ)+1 := Int.lt_floor_add_one _
  have period : C.turns (Fin.last C.count) = C.turns 0 + 1 := C.period
  let t : TurnBox C.count := fun j => ⟨C.turns j - (shift : ℝ),by
    constructor
    · linarith [C.turns_strict.monotone (Fin.zero_le j)]
    · linarith [C.turns_strict.monotone (Fin.le_last j),period]⟩
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · change C.turns (Fin.last _) - _ = C.turns 0 - _ + 1
    linarith [period]
  · intro i
    exact sub_le_sub_right (C.turns_strict.monotone (Fin.castSucc_le_succ i)) _
  · intro i
    dsimp [t]
    linarith [C.arc_span_lt_one_sixth h hr i]
  · intro i s j
    let a := C.turns i.castSucc
    let b := C.turns i.succ
    let u := (1-s.val)*a + s.val*b
    have hab : a ≤ b := C.turns_strict.monotone (Fin.castSucc_le_succ i)
    have hu : u ∈ Icc a b := by
      dsimp [u]
      constructor <;> nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr hab),
        mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr hab)]
    have he : (1-s.val)*(t i.castSucc).val+s.val*(t i.succ).val = u+((-shift : ℤ) : ℝ) := by
      dsimp [t,u,a,b]
      push_cast
      ring
    dsimp only
    rw [he, Geometry.Radial.UnitDiskVoronoi.boundaryPoint_int_shift]
    exact (C.owns_arc i u hu).2 j

/-- All the boundary handovers of the original family have a *simultaneous*
ordered realization. The same cofinal diagram fixes the directed labels. -/
theorem Recurs.ordered_boundary {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} (freq : Recurs d mark r K) :
    OrderedFamily (positiveOwners d) K.2 d := by
  apply freq.at_original (ordered_closed _ _)
  intro e C ε ha hh _ hpairs
  have hcnt := C.count_eq_boundary_card.trans (congrArg Finset.card ha.boundary_labels)
  have hIm : Finset.univ.image C.owner = positiveOwners d := by
    rw [← ha.boundary_labels]
    ext i
    simp only [Finset.mem_image,Finset.mem_univ,true_and,C.owner_range]
  obtain ⟨t,ht⟩ := normalized_turns C ha.normalized hh
  have hw : ∃ (o : Fin C.count → Fin n) (t : TurnBox C.count),
      Listed (positiveOwners d) K.2 o ∧ ArcFamily o e t :=
    ⟨C.owner,t,⟨C.owner_injective,hIm,hpairs⟩,ht⟩
  change OrderedFamily (positiveOwners d) K.2 e
  unfold OrderedFamily
  rw [← hcnt]
  exact hw

end DiskCovering.N29.Lower.Classification
