module

public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.N16.Lower.Classification.BoundaryOwnerWalk
public import DiskCovering.N16.Lower.Classification.RodTable

@[expose] public section

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter length sqNorm vsub)

open DiskCovering.N16.Root

noncomputable section

/-- Rotation by `2*pi*turn` about the origin. -/
noncomputable abbrev rotatePoint (turn : ℝ) (p : Point) : Point :=
  Geometry.UnitDiskVoronoi.rotatePoint (turn := turn) (p := p)

theorem sqNorm_rotatePoint (turn : ℝ) (p : Point) :
    sqNorm (rotatePoint turn p)=sqNorm p := by
  exact Geometry.UnitDiskVoronoi.sqNorm_rotatePoint
     (turn := turn) (p := p)

theorem rotatePoint_vsub (turn : ℝ) (p q : Point) :
    vsub (rotatePoint turn p) (rotatePoint turn q)=
      rotatePoint turn (vsub p q) := by
  exact Geometry.UnitDiskVoronoi.rotatePoint_vsub
     (turn := turn) (p := p) (q := q)

theorem length_vsub_rotatePoint (turn : ℝ) (p q : Point) :
    length (vsub (rotatePoint turn p) (rotatePoint turn q))=
      length (vsub p q) := by
  exact Geometry.UnitDiskVoronoi.length_vsub_rotatePoint
     (turn := turn) (p := p) (q := q)

theorem rotatePoint_boundaryPoint (turn u : ℝ) :
    rotatePoint turn (boundaryPoint u)=boundaryPoint (u+turn) := by
  exact Geometry.UnitDiskVoronoi.rotatePoint_boundaryPoint
     (turn := turn) (u := u)

/-- Rotate the centers so the first boundary tie in the canonical owner order
has turn zero. -/
noncomputable def normalizedCoverCenters {m : ℕ} {r : ℝ}
    {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) : Fin m → Point :=
  fun i => rotatePoint
    (-(model.entryTurn ⟨0,by
      have h := model.ownerEntrySequence_length_ge_eleven
      omega⟩)) (centers i)

noncomputable def CyclicBoundaryOwnerWalk.nextEntryIndex {m : ℕ} {r : ℝ}
    {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) : Fin model.ownerEntrySequence.length :=
  ⟨(i.val+1)%model.ownerEntrySequence.length,
    Nat.mod_lt _ (by have h := model.ownerEntrySequence_length_ge_eleven; omega)⟩

noncomputable def CyclicBoundaryOwnerWalk.previousEntryIndex {m : ℕ} {r : ℝ}
    {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) : Fin model.ownerEntrySequence.length :=
  if hi : i.val=0 then
    ⟨model.ownerEntrySequence.length-1,
      by have h := model.ownerEntrySequence_length_ge_eleven
         exact Nat.sub_lt (by omega) (by decide)⟩
  else ⟨i.val-1,by have h := i.isLt; omega⟩

theorem CyclicBoundaryOwnerWalk.previousEntryIndex_nextEntryIndex
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    model.previousEntryIndex (model.nextEntryIndex i)=i := by
  have hn : 0<model.ownerEntrySequence.length := by
    have h := model.ownerEntrySequence_length_ge_eleven
    omega
  by_cases hlast : i.val+1=model.ownerEntrySequence.length
  · have hnext : (model.nextEntryIndex i).val=0 := by
      simp [CyclicBoundaryOwnerWalk.nextEntryIndex,hlast]
    apply Fin.ext
    simp [CyclicBoundaryOwnerWalk.previousEntryIndex,hnext]
    omega
  · have hnextVal : (model.nextEntryIndex i).val=i.val+1 := by
      dsimp [CyclicBoundaryOwnerWalk.nextEntryIndex]
      have hlt : i.val+1<model.ownerEntrySequence.length := by
        have hi := i.isLt
        omega
      exact Nat.mod_eq_of_lt hlt
    apply Fin.ext
    simp [CyclicBoundaryOwnerWalk.previousEntryIndex, hnextVal]

theorem CyclicBoundaryOwnerWalk.nextEntryIndex_previousEntryIndex
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    model.nextEntryIndex (model.previousEntryIndex i)=i := by
  have hlen : 0<model.ownerEntrySequence.length := by
    have h := model.ownerEntrySequence_length_ge_eleven
    omega
  apply Fin.ext
  change ((model.previousEntryIndex i).val+1)%
      model.ownerEntrySequence.length=i.val
  by_cases hzero : i.val=0
  · have hprev : (model.previousEntryIndex i).val=
        model.ownerEntrySequence.length-1 := by
      simp [CyclicBoundaryOwnerWalk.previousEntryIndex,hzero]
    rw [hprev]
    have hsum : model.ownerEntrySequence.length-1+1=
        model.ownerEntrySequence.length := Nat.sub_add_cancel (by omega)
    rw [hsum,Nat.mod_self]
    exact hzero.symm
  · have hprev : (model.previousEntryIndex i).val=i.val-1 := by
      simp [CyclicBoundaryOwnerWalk.previousEntryIndex,hzero]
    rw [hprev]
    have hsum : i.val-1+1=i.val := Nat.sub_add_cancel (by omega)
    rw [hsum,Nat.mod_eq_of_lt i.isLt]

theorem CyclicBoundaryOwnerWalk.ownerEntrySequence_previous_owner
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    model.gapOwner (model.previousGap (model.ownerEntrySequence.get i))=
      model.gapOwner (model.ownerEntrySequence.get
        (model.previousEntryIndex i)) := by
  by_cases hzero : i.val=0
  · have hi : i=⟨0,by have h := model.ownerEntrySequence_length_ge_eleven; omega⟩ :=
      Fin.ext hzero
    rw [hi]
    simpa [CyclicBoundaryOwnerWalk.previousEntryIndex] using
      model.ownerEntrySequence_wrap_transition.symm
  · let k : Fin (model.ownerEntrySequence.length-1) :=
      ⟨i.val-1,by have h := i.isLt; omega⟩
    let prevIdx : Fin model.ownerEntrySequence.length :=
      ⟨k.val,by have h := k.isLt; omega⟩
    let nextIdx : Fin model.ownerEntrySequence.length :=
      ⟨k.val+1,by have h := k.isLt; omega⟩
    have hnextIdx : nextIdx=i := by
      apply Fin.ext
      dsimp [nextIdx,k]
      omega
    have hprevIdx : prevIdx=model.previousEntryIndex i := by
      apply Fin.ext
      simp [prevIdx,k,CyclicBoundaryOwnerWalk.previousEntryIndex,hzero]
    have hadj := model.ownerEntrySequence_adjacent_transition k
    have hadj' : model.gapOwner (model.previousGap
        (model.ownerEntrySequence.get nextIdx))=
        model.gapOwner (model.ownerEntrySequence.get prevIdx) := by
      simpa [nextIdx,prevIdx] using hadj
    calc
      model.gapOwner (model.previousGap (model.ownerEntrySequence.get i))=
          model.gapOwner (model.previousGap (model.ownerEntrySequence.get nextIdx)) := by
        rw [←hnextIdx]
      _=model.gapOwner (model.ownerEntrySequence.get prevIdx) := hadj'
      _=model.gapOwner (model.ownerEntrySequence.get
          (model.previousEntryIndex i)) := by rw [hprevIdx]

noncomputable def CyclicBoundaryOwnerWalk.entryOwner {m : ℕ} {r : ℝ}
    {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) : Fin m :=
  model.gapOwner (model.ownerEntrySequence.get i)

noncomputable def CyclicBoundaryOwnerWalk.boundaryCycleSite {m : ℕ} {r : ℝ}
    {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) : Point :=
  normalizedCoverCenters model (model.entryOwner (model.previousEntryIndex i))

theorem CyclicBoundaryOwnerWalk.boundaryCycleSite_next_eq_entryOwner
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    model.boundaryCycleSite (model.nextEntryIndex i)=
      normalizedCoverCenters model (model.entryOwner i) := by
  simp [CyclicBoundaryOwnerWalk.boundaryCycleSite,
    CyclicBoundaryOwnerWalk.previousEntryIndex_nextEntryIndex]

noncomputable def CyclicBoundaryOwnerWalk.boundaryCycleSiteIndex
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) : Fin m :=
  model.entryOwner (model.previousEntryIndex i)

theorem CyclicBoundaryOwnerWalk.boundaryCycleSiteIndex_injective
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) :
    Function.Injective model.boundaryCycleSiteIndex := by
  have hlabel : Function.Injective model.entryOwner := by
    let mapIdx : Fin model.ownerEntrySequence.length →
        Fin (model.ownerEntrySequence.map model.gapOwner).length :=
      fun i => ⟨i.val, by simp⟩
    intro i j hij
    have hget : (model.ownerEntrySequence.map model.gapOwner).get (mapIdx i) =
        (model.ownerEntrySequence.map model.gapOwner).get (mapIdx j) := by
      simpa [mapIdx, CyclicBoundaryOwnerWalk.entryOwner] using hij
    have hidx : mapIdx i = mapIdx j :=
      (List.nodup_iff_injective_get.mp model.ownerEntrySequence_labels_nodup) hget
    exact Fin.ext (by simpa [mapIdx] using congrArg Fin.val hidx)
  intro i j hij
  have hprev : model.previousEntryIndex i = model.previousEntryIndex j :=
    hlabel (by simpa [CyclicBoundaryOwnerWalk.boundaryCycleSiteIndex] using hij)
  have hnext := congrArg model.nextEntryIndex hprev
  calc
    i = model.nextEntryIndex (model.previousEntryIndex i) :=
      (model.nextEntryIndex_previousEntryIndex i).symm
    _ = model.nextEntryIndex (model.previousEntryIndex j) := hnext
    _ = j := model.nextEntryIndex_previousEntryIndex j

theorem CyclicBoundaryOwnerWalk.boundaryCycleSite_eq_normalized_site
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    model.boundaryCycleSite i=
      normalizedCoverCenters model (model.boundaryCycleSiteIndex i) := rfl

/-- Each normalized boundary tie retains its actual two radius-bounded rods
to the adjacent Voronoi centers after rotating the entire configuration. -/
theorem CyclicBoundaryOwnerWalk.normalizedEntryTurn_contact_rods_le_radius
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (j : Fin model.ownerEntrySequence.length) :
    length (vsub (boundaryPoint (model.normalizedEntryTurn j))
      (normalizedCoverCenters model (model.gapOwner
        (model.previousGap (model.ownerEntrySequence.get j)))))≤r ∧
    length (vsub (boundaryPoint (model.normalizedEntryTurn j))
      (normalizedCoverCenters model (model.gapOwner
        (model.ownerEntrySequence.get j))))≤r := by
  let entry := model.ownerEntrySequence.get j
  have hentry : entry∈model.ownerEntrySequence :=
    List.get_mem model.ownerEntrySequence j
  obtain ⟨htie,hleft,hright⟩ :=
    model.ownerEntrySequence_contact_rods hnoBoundary entry
      hentry
  let θ := -(model.entryTurn ⟨0,by
    have h := model.ownerEntrySequence_length_ge_eleven
    omega⟩)
  let p := boundaryPoint (model.entryTurn j)
  have hleft' : length (vsub p
      (centers (model.gapOwner (model.previousGap entry))))≤r := by
    simpa [p,entry,CyclicBoundaryOwnerWalk.entryTurn] using hleft
  have hright' : length (vsub p (centers (model.gapOwner entry)))≤r := by
    simpa [p,entry,CyclicBoundaryOwnerWalk.entryTurn] using hright
  have hpoint : rotatePoint θ p=
      boundaryPoint (model.normalizedEntryTurn j) := by
    rw [rotatePoint_boundaryPoint]
    apply congrArg boundaryPoint
    dsimp [θ,p,CyclicBoundaryOwnerWalk.normalizedEntryTurn]
    ring
  constructor
  · change length (vsub (boundaryPoint (model.normalizedEntryTurn j))
      (rotatePoint θ (centers (model.gapOwner (model.previousGap entry)))))≤r
    rw [←hpoint]
    calc
      length (vsub (rotatePoint θ p)
        (rotatePoint θ (centers (model.gapOwner (model.previousGap entry)))))=
          length (vsub p (centers (model.gapOwner (model.previousGap entry)))) :=
            length_vsub_rotatePoint θ p _
      _≤r := hleft'
  · change length (vsub (boundaryPoint (model.normalizedEntryTurn j))
      (rotatePoint θ (centers (model.gapOwner entry))))≤r
    rw [←hpoint]
    calc
      length (vsub (rotatePoint θ p)
        (rotatePoint θ (centers (model.gapOwner entry))))=
          length (vsub p (centers (model.gapOwner entry))) :=
            length_vsub_rotatePoint θ p _
      _≤r := hright'

/-- At each cyclic boundary tie, the two neighboring cycle sites are exactly
the old and new owners and each tie-to-site rod has length at most `r`. -/
theorem CyclicBoundaryOwnerWalk.normalizedEntryTurn_boundaryCycle_rods_le_radius
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.ownerEntrySequence.length) :
    length (vsub (boundaryPoint (model.normalizedEntryTurn i))
      (model.boundaryCycleSite i))≤r ∧
    length (vsub (boundaryPoint (model.normalizedEntryTurn i))
      (model.boundaryCycleSite (model.nextEntryIndex i)))≤r := by
  have holdOwner := model.ownerEntrySequence_previous_owner i
  have hrods := model.normalizedEntryTurn_contact_rods_le_radius hnoBoundary i
  have hprevSite : model.boundaryCycleSite i=
      normalizedCoverCenters model
        (model.gapOwner (model.previousGap (model.ownerEntrySequence.get i))) := by
    change normalizedCoverCenters model
        (model.gapOwner (model.ownerEntrySequence.get
          (model.previousEntryIndex i))) =
      normalizedCoverCenters model
        (model.gapOwner (model.previousGap (model.ownerEntrySequence.get i)))
    exact congrArg (normalizedCoverCenters model) holdOwner.symm
  have hnextSite := model.boundaryCycleSite_next_eq_entryOwner i
  refine ⟨?_,?_⟩
  · rw [hprevSite]
    exact hrods.1
  · rw [hnextSite]
    exact hrods.2

/-- A point array for the boundary ring and its cyclic owner sites. Remaining
slots are padded by one normalized center; they do not enter the boundary rod
claims below. -/
noncomputable def CyclicBoundaryOwnerWalk.boundaryCycleEmbedding
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers) (n : ℕ) : Point :=
  if hboundary : n<model.ownerEntrySequence.length then
    boundaryPoint (model.normalizedEntryTurn ⟨n,hboundary⟩)
  else if hsite : n<2*model.ownerEntrySequence.length then
    model.boundaryCycleSite ⟨n-model.ownerEntrySequence.length,by omega⟩
  else normalizedCoverCenters model ⟨0,by have h := model.count_positive; omega⟩

theorem CyclicBoundaryOwnerWalk.boundaryCycleEmbedding_anchor
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    model.boundaryCycleEmbedding i.val=
      boundaryPoint (model.normalizedEntryTurn i) := by
  simp [boundaryCycleEmbedding]

theorem CyclicBoundaryOwnerWalk.boundaryCycleEmbedding_site
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (i : Fin model.ownerEntrySequence.length) :
    model.boundaryCycleEmbedding
      (model.ownerEntrySequence.length+i.val)=model.boundaryCycleSite i := by
  have hlow : ¬ model.ownerEntrySequence.length+i.val<
      model.ownerEntrySequence.length := by omega
  have hhigh : model.ownerEntrySequence.length+i.val<
      2*model.ownerEntrySequence.length := by omega
  simp [boundaryCycleEmbedding, hlow, hhigh]

/-- The two outer auxiliary rods at every normalized boundary angle are
actual contact rods of the cyclic Voronoi owner walk. -/
theorem CyclicBoundaryOwnerWalk.boundaryCycleEmbedding_outer_rods_le_radius
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (i : Fin model.ownerEntrySequence.length) :
    length (vsub (model.boundaryCycleEmbedding i.val)
      (model.boundaryCycleEmbedding
        (model.ownerEntrySequence.length+i.val)))≤r ∧
    length (vsub (model.boundaryCycleEmbedding i.val)
      (model.boundaryCycleEmbedding (model.ownerEntrySequence.length+
        ((i.val+1)%model.ownerEntrySequence.length))))≤r := by
  have hrods := model.normalizedEntryTurn_boundaryCycle_rods_le_radius
    hnoBoundary i
  have hnextVal : (model.nextEntryIndex i).val=
      (i.val+1)%model.ownerEntrySequence.length := rfl
  have hanchor := model.boundaryCycleEmbedding_anchor i
  have hsite := model.boundaryCycleEmbedding_site i
  have hnextSite := model.boundaryCycleEmbedding_site (model.nextEntryIndex i)
  refine ⟨?_,?_⟩
  · rw [hanchor,hsite]
    exact hrods.1
  · have hnode : model.ownerEntrySequence.length+
        ((i.val+1)%model.ownerEntrySequence.length)=
          model.ownerEntrySequence.length+(model.nextEntryIndex i).val := by
      rw [hnextVal]
    rw [hanchor,hnode,hnextSite]
    exact hrods.2

/-- These are exactly the two boundary-edge families in `auxiliary`; their
actual rotated geometric lengths satisfy the finite radius checks. -/
theorem CyclicBoundaryOwnerWalk.boundaryCycleEmbedding_auxiliary_outer_rods
    {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : CyclicBoundaryOwnerWalk m r centers)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : List Face) (i : Fin model.ownerEntrySequence.length) :
    (i.val,model.ownerEntrySequence.length+i.val)∈
      auxiliary model.ownerEntrySequence.length faces ∧
    (i.val,model.ownerEntrySequence.length+
      (i.val+1)%model.ownerEntrySequence.length)∈
      auxiliary model.ownerEntrySequence.length faces ∧
    length (vsub (model.boundaryCycleEmbedding i.val)
      (model.boundaryCycleEmbedding
        (model.ownerEntrySequence.length+i.val)))≤r ∧
    length (vsub (model.boundaryCycleEmbedding i.val)
      (model.boundaryCycleEmbedding (model.ownerEntrySequence.length+
        ((i.val+1)%model.ownerEntrySequence.length))))≤r := by
  have hrods := model.boundaryCycleEmbedding_outer_rods_le_radius hnoBoundary i
  exact ⟨auxiliary_owner_mem _ faces i, auxiliary_next_owner_mem _ faces i,
    hrods.1, hrods.2⟩



end
end DiskCovering.N16.Lower.Classification
