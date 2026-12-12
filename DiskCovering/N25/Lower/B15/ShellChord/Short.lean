module

public import DiskCovering.N25.Lower.B15.ShellChord.Long
public import DiskCovering.N25.Lower.B15.ShellChord.Angular.Block000
public import DiskCovering.N25.Lower.B15.ShellChord.Angular.Block001
public import DiskCovering.N25.Lower.B15.ShellChord.Angular.Block002
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

/-! Reflection across the original ear interchanges its two ends. All three
marked angular prices are applied only once in their canonical orientation. -/
namespace DiskCovering.N25.Lower.B15.ShellChord

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Classification.B16CandidateSource
open scoped Classical
noncomputable section

namespace Frame
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)

def flip : Frame C :=
  ⟨P.size,P.boundary_count,if P.reversed then P.shift-2 else P.shift+2,!P.reversed⟩

private theorem index_flip (i : Fin 8) : P.flip.shellIndex i=P.shellIndex (2-i) := by
  have h : ∀ (s i : Fin 8) (r : Bool),
      Classification.B16CoreModel.turnVertex (if r then (s - 2 : Fin 8) else (s + 2 : Fin 8)).val (!r) i.val =
      Classification.B16CoreModel.turnVertex s.val r (2 - i).val := by decide
  exact Fin.ext (h P.shift i P.reversed)

theorem shell_flip (i : Fin 8) : P.flip.shell i=P.shell (2-i) := by
  change C.centralBoundary.vertex (P.index (P.flip.shellIndex i))=_
  rw [P.index_flip]; rfl

private theorem owner_flip (i : Fin 8) : P.flip.ownerIndex i=P.ownerIndex (1-i) := by
  change C.centralSupporter C.centralBoundary (P.index (P.flip.edgeStart i))=_
  have h : P.flip.edgeStart i=P.edgeStart (1-i) := by
    have a : 2-nextShell i=1-i := by have := i.isLt; apply Fin.ext; simp [nextShell,Fin.val_sub]; omega
    have b : 2-i=nextShell (1-i) := by
      have : ∀ x : Fin 8, 2 - x = nextShell (1 - x) := by decide
      exact this i
    have flag : P.flip.reversed=(!P.reversed) := rfl
    cases hr : P.reversed <;> simp only [edgeStart,flag,hr,Bool.not_false,Bool.not_true,
      ite_true,ite_false,Bool.false_eq_true,P.index_flip,a,b]
  rw [h]; rfl

theorem flip_ear (he : P.Ear 0) : P.flip.Ear 0 := by
  change {P.flip.shell 0,P.flip.shell 1,P.flip.shell 2}∈voronoiFaces C.center
  rw [P.shell_flip,P.shell_flip,P.shell_flip]
  change {P.shell 2,P.shell 1,P.shell 0}∈_
  have h01 : nextShell (0 : Fin 8) = 1 := rfl
  have h12 : nextShell (1 : Fin 8) = 2 := rfl
  dsimp only [Ear] at he
  rw [h01, h12] at he
  have hset : ({P.shell 2, P.shell 1, P.shell 0} : Finset _) = {P.shell 0, P.shell 1, P.shell 2} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hset]
  exact he

theorem flip_marked (d : Fin 8) (h : P.repeats={d}) : P.flip.repeats={2-d} := by
  ext i
  have a : 1-previousShell i=2-i := by have := i.isLt; apply Fin.ext; simp [previousShell,Fin.val_sub]; omega
  have b : previousShell (2-i)=1-i := by have := i.isLt; apply Fin.ext; simp [previousShell,Fin.val_sub]; omega
  rw [P.flip.repeat_index,P.owner_flip,P.owner_flip,a]
  have eq : P.ownerIndex (2-i)=P.ownerIndex (1-i) ↔ 2-i∈P.repeats := by
    rw [P.repeat_index,b,eq_comm]
  rw [eq,h,Finset.mem_singleton,Finset.mem_singleton]
  constructor <;> intro he <;> apply Fin.ext <;> have h₁ := i.isLt <;> have h₂ := d.isLt <;>
    have hv := congrArg Fin.val he <;> simp only [Fin.val_sub] at hv ⊢ <;> omega

theorem unsupported_ear_tip (ear : P.Ear 0) (h : (1:Fin 8)∈P.repeats) : False := by
  have equal : P.ownerIndex 0=P.ownerIndex 1 := (P.repeat_index 1).mp h
  let o := C.boundary.owner (P.ownerIndex 1)
  have a : VoronoiAdjacent C.center o (P.shell 0) := by
    change VoronoiAdjacent C.center (C.boundary.owner (P.ownerIndex 1)) _
    rw [←equal]
    exact P.owner_adj 0 (Or.inl rfl)
  have b : VoronoiAdjacent C.center o (P.shell 1) := P.owner_adj 1 (Or.inl rfl)
  have c : VoronoiAdjacent C.center o (P.shell 2) := P.owner_adj 1 (Or.inr rfl)
  obtain ⟨f,hf⟩ := P.ear_face 0 ear
  have adj (i j : Fin 8) (ne : i≠j) (hi : P.shell i∈f.val) (hj : P.shell j∈f.val) :
      VoronoiAdjacent C.center (P.shell i) (P.shell j) :=
    ⟨P.shell_injective.ne ne,f.witness,f.witness_mem C.general_position.no_three _ hi,
      f.witness_mem C.general_position.no_three _ hj⟩
  change f.val={P.shell 0,P.shell 1,P.shell 2} at hf
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent C.normalizedCover C.private_points a b c
    (adj 0 1 (by decide) (by rw [hf]; simp) (by rw [hf]; simp))
    (adj 0 2 (by decide) (by rw [hf]; simp) (by rw [hf]; simp))
    (adj 1 2 (by decide) (by rw [hf]; simp) (by rw [hf]; simp))

theorem remaining (ear : P.Ear 0) : ∃Q : Frame C,Q.Ear 0 ∧ (Q.repeats=∅ ∨ Q.repeats={0}) := by
  have profile {Q : Frame C} (he : Q.Ear 0) (d : Fin 8) (hd : Q.repeats={d}) : Q.Profile [0] (some d) :=
    ⟨fun i hi=>by obtain rfl := List.mem_singleton.mp hi; exact he,hd⟩
  rcases P.mask_alternatives with hm | ⟨d,hm⟩
  · exact ⟨P,ear,Or.inl hm⟩
  · have flipped := P.flip_marked d hm
    fin_cases d
    · exact ⟨P,ear,Or.inr hm⟩
    · exact False.elim (P.unsupported_ear_tip ear (by rw [hm]; decide))
    · exact ⟨P.flip,P.flip_ear ear,Or.inr flipped⟩
    · exact False.elim (Angular.Block000.impossible P (profile ear 3 hm))
    · exact False.elim (Angular.Block001.impossible P (profile ear 4 hm))
    · exact False.elim (Angular.Block002.impossible P (profile ear 5 hm))
    · exact False.elim (Angular.Block001.impossible P.flip (profile (P.flip_ear ear) 4 flipped))
    · exact False.elim (Angular.Block000.impossible P.flip (profile (P.flip_ear ear) 3 flipped))

end Frame

theorem actual_short_remaining {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (hd : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.center).card=2) (chord : DoubleFan.Central.Chord C hB hd) :
    ∃P : Frame C,P.Ear 0 ∧ (P.repeats=∅ ∨ P.repeats={0}) := by
  obtain ⟨s,h⟩ := chord_ear C hB hd chord
  exact (source C hB hd s false).remaining h

end
end DiskCovering.N25.Lower.B15.ShellChord
