module

public import DiskCovering.N27.Lower.B14.RingArea.CycleArea
meta import DiskCovering.N27.Lower.B14.RingArea.CycleArea
public import DiskCovering.N27.Lower.B14.RingArea.OuterFaces
meta import DiskCovering.N27.Lower.B14.RingArea.OuterFaces
public import DiskCovering.N27.Lower.B14.RingArea.Bundle02
meta import DiskCovering.N27.Lower.B14.RingArea.Bundle02

@[expose] public section

namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Circle (mirror)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary K9.Classification.NineShellLabels DiskCovering.N27.Lower.Classification.SupportRunOrder
open DiskCovering.N27.Lower.Classification.ActualShellOuterLink DiskCovering.N27.Lower.Classification.ActualOuterArc Area.B14Part DiskCovering.N27.Lower.B14.Area

private theorem sector_offsets : ∀ a base p : Fin 14, ∀ r : Bool, ∀ w d : Fin 3,
    d.val ≤ w.val →
    (if r then DiskCovering.N27.Lower.Classification.ShellArcData.point a w.val else a) = DiskCovering.N27.Lower.Classification.SupportWordEncoding.ownerMap base r p →
    DiskCovering.N27.Lower.Classification.ShellArcData.point a (if r then w.val-d.val else d.val) =
      DiskCovering.N27.Lower.Classification.SupportWordEncoding.ownerMap base r (oi (p.val+d.val)) := by native_decide

private theorem cast_point {m : Nat} (h : m = 14) (a : Fin m) (d : Nat) :
    Fin.cast h (DiskCovering.N27.Lower.Classification.ShellArcData.point a d) = DiskCovering.N27.Lower.Classification.ShellArcData.point (Fin.cast h a) d := by
  subst m
  rfl

private theorem cast_map {m : Nat} (h : m = 14) (base p : Fin m) (r : Bool) :
    Fin.cast h (DiskCovering.N27.Lower.Classification.SupportWordEncoding.ownerMap base r p) =
      DiskCovering.N27.Lower.Classification.SupportWordEncoding.ownerMap (Fin.cast h base) r (Fin.cast h p) := by
  subst m
  rfl

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩

def baseOwner (hB : C.owners.card = 14) : Fin 14 :=
  Fin.cast (ownerCount C hB) (C.supportCycleIndex D 0)

private theorem source_support (hB : C.owners.card = 14) (L : ActualSupportLift C D)
    (i : Fin D.size) :
    DiskCovering.N27.Lower.Classification.SupportWordEncoding.ownerMap (baseOwner C D hB) L.reverse
      (oi (((List.ofFn L.increment).take i.val).sum)) =
        Fin.cast (ownerCount C hB) (C.supportCycleIndex D i) := by
  let h := ownerCount C hB
  have hi := DiskCovering.N27.Lower.Classification.SupportWordEncoding.prefix_recovers_support (by rw [h]; decide) L i
  change DiskCovering.N27.Lower.Classification.SupportWordEncoding.ownerMap (C.supportCycleIndex D 0) L.reverse
    (DiskCovering.N27.Lower.Classification.SupportWordEncoding.wordSupport L i) = C.supportCycleIndex D i at hi
  have hp : Fin.cast h (DiskCovering.N27.Lower.Classification.SupportWordEncoding.wordSupport L i) =
      oi (((List.ofFn L.increment).take i.val).sum) := by
    apply Fin.ext
    simp only [Fin.val_cast,DiskCovering.N27.Lower.Classification.SupportWordEncoding.wordSupport,oi,Fin.val_mk,
      DiskCovering.N27.Lower.Classification.SupportWordEncoding.list_prefix_ofFn]
    exact congrArg (fun n : Nat => DiskCovering.N27.Lower.Classification.SupportWordEncoding.«prefix» L.increment i.val % n) h
  have e := congrArg (Fin.cast h) hi
  rw [cast_map,hp] at e
  exact e

private theorem index_slot (base : Fin 14) (r : Bool) (t : Nat) :
    oi (ownerSlot base r t) = DiskCovering.N27.Lower.Classification.SupportWordEncoding.ownerMap base r (oi t) := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (DiskCovering.N27.Lower.Classification.SupportWordEncoding.ownerMap base r (oi t)).isLt

private theorem repeated_mod (n : Nat) : oi (n%14) = oi n := Fin.ext (Nat.mod_mod _ _)

private theorem repeated_add (n d : Nat) : oi ((oi n).val+d) = oi (n+d) := by
  apply Fin.ext
  simp only [oi,Fin.val_mk,Nat.mod_add_mod]

private theorem step_get (L : ActualSupportLift C D) (i : Fin D.size) :
    (List.ofFn L.increment).getD i.val 0 = L.increment i := by
  simp [List.getD]

private theorem offset_sector (hB : C.owners.card = 14) (L : ActualSupportLift C D)
    (i : Fin D.size) (d : Nat) (hd : d ≤ L.increment i) :
    let p := ((List.ofFn L.increment).take i.val).sum
    let a := sectorStart C D L (finRotate D.size i)
    let base := baseOwner C D hB
    ownerIndex C hB (oi (ownerSlot base L.reverse ((p+d)%14))) =
      DiskCovering.N27.Lower.Classification.ShellArcData.point a (if L.reverse then L.increment i-d else d) := by
  dsimp only
  let h := ownerCount C hB
  let p := ((List.ofFn L.increment).take i.val).sum
  let j := finRotate D.size i
  let a := sectorStart C D L j
  let b := sectorEnd C D L j
  have prev : previous D j = i := (finRotate D.size).symm_apply_apply i
  have wide := increment_le_two C D h L i
  have hl : DiskCovering.N27.Lower.Classification.ShellArcData.point a (L.increment i) = b := by
    have eqv := sector_length C D L j
    rw [prev] at eqv
    change DiskCovering.N27.Lower.Classification.ShellArcData.position a b = _ at eqv
    rw [←eqv]
    exact DiskCovering.N27.Lower.Classification.AnnularCutFilling.owner_point_position C a b
  have hstart : (if L.reverse then DiskCovering.N27.Lower.Classification.ShellArcData.point a (L.increment i) else a) =
      C.supportCycleIndex D i := by
    cases hr : L.reverse
    · simp [a,sectorStart,hr,prev]
    · simp only [ite_true]
      rw [hl]
      simp [b,sectorEnd,hr,prev]
  have anchor : (if L.reverse then DiskCovering.N27.Lower.Classification.ShellArcData.point (Fin.cast h a) (L.increment i)
      else Fin.cast h a) =
      DiskCovering.N27.Lower.Classification.SupportWordEncoding.ownerMap (baseOwner C D hB) L.reverse (oi p) := by
    rw [source_support C D hB L i,←hstart]
    cases L.reverse <;> simp only [ite_true,Bool.false_eq_true,ite_false,cast_point]
  have eqv := sector_offsets (Fin.cast h a) (baseOwner C D hB) (oi p) L.reverse
    ⟨L.increment i,by omega⟩ ⟨d,by omega⟩ hd anchor
  rw [repeated_add,←cast_point] at eqv
  apply Fin.ext
  have he := congrArg (fun t : Fin 14 => t.val) eqv.symm
  rw [index_slot,repeated_mod]
  exact he

private theorem face_realizes (r : Bool) (z : Nat → Point) {a b c : Nat}
    {x y u : Fin C.siteCount} (f : C.Face) (hf : f.val = {x,y,u})
    (hx : z a = mirror r (C.centers x)) (hy : z b = mirror r (C.centers y))
    (hu : z c = mirror r (C.centers u)) :
    ∃ q : Point, ∀ v ∈ [a,b,c], sqDist q (z v) ≤ C.coveringRadius^2 := by
  refine ⟨mirror r (C.faceWitness f),?_⟩
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · rw [hx,mirror_distance]
    exact C.faceWitness_rods f (by rw [hf]; simp)
  · rw [hy,mirror_distance]
    exact C.faceWitness_rods f (by rw [hf]; simp)
  · rw [hu,mirror_distance]
    exact C.faceWitness_rods f (by rw [hf]; simp)

private theorem local_face (hB : C.owners.card = 14) (ha : C.outsideBlock.card = 0)
    (L : ActualSupportLift C D) (i : Fin D.size) (f : List Nat)
    (hf : f ∈ fan (List.ofFn L.increment) i.val) :
    ∃ q : Point, ∀ v ∈ f, sqDist q (coordinate C D hB
      (baseOwner C D hB) L.reverse v) ≤ C.coveringRadius^2 := by
  let z := coordinate C D hB (baseOwner C D hB) L.reverse
  let j := finRotate D.size i
  let p := ((List.ofFn L.increment).take i.val).sum
  let width := L.increment i
  let a := sectorStart C D L j
  have prev : previous D j = i := (finRotate D.size).symm_apply_apply i
  have hz₀ : z (28+i.val%D.size) = mirror L.reverse (C.centers (D.vertex i)) := by
    rw [Nat.mod_eq_of_lt i.isLt]
    exact (coordinate_shell C D hB _ _ i.val).trans (by rw [shell_id_val])
  have hz₁ : z (28+(i.val+1)%D.size) = mirror L.reverse (C.centers (D.vertex j)) := by
    exact (coordinate_shell C D hB _ _ _).trans (by rw [shell_id_next])
  simp only [fan,List.length_ofFn,step_get C D L i,List.mem_cons] at hf
  rcases hf with rfl|hex
  · apply face_realizes C L.reverse z (D.outsideFace i) (D.outside_vertices i) hz₀ hz₁
    dsimp only [z]
    rw [coordinate_owner C D hB _ _ _ (Nat.mod_lt _ (by decide : 0<14)),
      index_slot,repeated_mod,source_support]
    exact congrArg (fun t => mirror L.reverse (C.centers t)) (C.supportCycleIndex_label D i)
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hex
    have hl : d < width := List.mem_range.mp hd
    let off := if L.reverse then width-(d+1) else d
    have hlt : off < L.increment (previous D j) := by
      rw [prev]
      dsimp [off]
      cases L.reverse
      · simp_all [width]
      · simp_all [width]
        omega
    obtain ⟨g,hg⟩ := sector_face C D hB ha L j off hlt
    have coord (t : Nat) (ht : t ≤ width) :
        z (14+(p+t)%14) = mirror L.reverse (C.centers
          (C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point a (if L.reverse then width-t else t)))) := by
      dsimp only [z]
      rw [coordinate_owner C D hB _ _ _ (Nat.mod_lt _ (by decide : 0<14)),
        offset_sector C D hB L i t ht]
    have hx := coord d hl.le
    have hy := coord (d+1) hl
    by_cases hr : L.reverse = true
    · have hprev : width-d = off+1 := by simp [off,hr]; omega
      have hcur : width-(d+1) = off := by simp [off,hr]
      have flip : g.val = {D.vertex j,C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point a (off+1)),
            C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point a off)} := by
        rw [hg]; ext t; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
      refine face_realizes C L.reverse z g flip hz₁ ?_ ?_
      · rwa [ite_eq_left hr, hprev] at hx
      · rw [ite_eq_left hr, hcur] at hy
        simpa only [Nat.add_assoc] using hy
    · have hoff : off = d := ite_eq_right hr
      rw [hoff] at hg
      refine face_realizes C L.reverse z g hg hz₁ ?_ ?_
      · rwa [ite_eq_right hr] at hx
      · rw [ite_eq_right hr] at hy
        simpa only [Nat.add_assoc] using hy

/-- Every full annular source rod comes from one original face, with the
single owner reflection used for the complete disk-and-anchor placement. -/
theorem actual_ring (hB : C.owners.card = 14) (ha : C.outsideBlock.card = 0)
    (L : ActualSupportLift C D) : Ring (List.ofFn L.increment) C.coveringRadius
      (coordinate C D hB (baseOwner C D hB) L.reverse) := by
  refine ⟨fun i hi => (arm_bounds C D hB _ _ ⟨i,hi⟩).1,
    fun i hi => (arm_bounds C D hB _ _ ⟨i,hi⟩).2,?_,?_,actual_lower C D hB _ _⟩
  · intro f hf
    rw [faces_full] at hf
    obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp hf
    have bound : i < D.size := by simpa using List.mem_range.mp hi
    exact local_face C D hB ha L ⟨i,bound⟩ f hf
  · simpa only [List.length_ofFn] using actual_shell C D hB (baseOwner C D hB) L.reverse

theorem excluded (hB : C.owners.card = 14) (ha : C.outsideBlock.card = 0)
    (hk : D.size = 10 ∨ D.size = 11 ∨ D.size = 12) : False := by
  obtain ⟨L,hs,ht⟩ := actual_word_exists C D hB
  apply all_ring_excluded (List.ofFn L.increment) (by simpa using hk)
    (by simpa only [List.sum_ofFn] using ht) _ C.radius_nonneg C.below_upper.le
    (actual_ring C D hB ha L)
  intro d hd
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact hs i

end
end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
