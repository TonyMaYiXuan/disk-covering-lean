module

public import DiskCovering.N21.Lower.Classification.AnnulusSupportedLabels
public import DiskCovering.N21.Lower.Classification.B14WheelWords
public import DiskCovering.N21.Lower.Classification.CompleteWheel

@[expose] public section

/-!
Complete literal twelve-source assembly for a physical six-wheel.
Only the three ordinary faces of a genuine three-step fan are retained
by those source networks.  Their common reflection reverses both fan
endpoints and every boundary anchor, with the source-zero offset checked
by B14WheelWords.binding on the complete original word domain.
-/

namespace DiskCovering.N21.Lower.Classification.B14WheelAssembly
open Geometry.Basic (length)

open DiskCovering.N21.Lower.Classification.GuardWordReindex
open scoped BigOperators
noncomputable section

variable {R : ℝ} {D : StrictVoronoiCover R} {C : D.ActualAngularCycle}
    {hR : R≤(upperRadius : ℝ)} {hB : D.B=14}
    (N : C.MixedAnnulusNormalForm hR (Or.inr (Or.inr hB)))
    (hk : C.cycle.length=6)

theorem cast_prev (i : Fin 6) :
    (finCongr hk).symm (i-1)=C.fanPrev ((finCongr hk).symm i) := by
  apply (finRotate C.cycle.length).injective
  rw [←StrictVoronoiCover.ActualAngularCycle.MixedAnnulusNormalForm.cast_cycle_next hk,
    C.next_fanPrev]
  congr 1
  abel

def baseOwner (i : Fin 14) : Fin D.m :=
  DiskCovering.N21.Lower.Classification.SupportedLabels.owner D hB (Fin.cast hB N.frame) N.reversed i

theorem base_guard (i : Fin 6) :
    baseOwner (hB := hB) N (DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark 14 (by decide) (N.wordAt hk) i)=
      D.boundary.owner (C.support ((finCongr hk).symm i)).owner := by
  unfold baseOwner DiskCovering.N21.Lower.Classification.SupportedLabels.owner
  rw [←N.cast_support_owner hk hB i]
  simp

theorem base_fan (i : Fin 6) (t : ℕ) :
    baseOwner (hB := hB) N (DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark 14 (by decide) (N.wordAt hk) (i-1)+
      ⟨t%14,by omega⟩)=D.boundary.owner (N.fanOwner ((finCongr hk).symm i) t) := by
  unfold baseOwner DiskCovering.N21.Lower.Classification.SupportedLabels.owner
  congr 1
  apply Fin.cast_injective hB
  simp only [Fin.cast_cast,Fin.cast_refl]
  rw [StrictVoronoiCover.ActualAngularCycle.MixedAnnulusNormalForm.fanOwner,
    StrictVoronoiCover.ActualAngularCycle.MixedAnnulusNormalForm.owner,
    N.cast_annulusOwner hB,←cast_prev hk i,N.prefix_cast hk (i-1)]
  let p := ∑ j : Fin 6, if 0 < j.val ∧ j.val ≤ (i - 1).val then N.wordAt hk j else 0
  have hindex :
      DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark 14 (by decide) (N.wordAt hk) (i - 1) +
        ⟨t % 14, by omega⟩ = (⟨(p + t) % 14, by omega⟩ : Fin 14) := by
    apply Fin.ext
    exact (Nat.add_mod p t 14).symm
  rw [hindex]
  rfl

theorem cast_edge_ring (o : Fin 6) (r : Bool) (i : Fin 6) :
    ({C.cycle.vertex ((finCongr hk).symm (edgeIndex o r i)),
      C.cycle.vertex (finRotate C.cycle.length
        ((finCongr hk).symm (edgeIndex o r i)))} : Finset (Fin D.m))=
      {C.cycle.vertex ((finCongr hk).symm (ringIndex o r i)),
       C.cycle.vertex ((finCongr hk).symm (ringIndex o r (i+1)))} := by
  rw [←StrictVoronoiCover.ActualAngularCycle.MixedAnnulusNormalForm.cast_cycle_next hk]
  rw [DiskCovering.N21.Lower.Classification.SupportedLabels.ring_edge_first o r i,
    DiskCovering.N21.Lower.Classification.SupportedLabels.ring_edge_second o r i]
  cases r <;> simp [Finset.pair_comm]

include hk in
/-- All geometric inputs are actual faces of the same normalized cover.
The caller proves the bounds and the three-step face statement from the
actual fan/cap geometry, then this theorem consumes all twelve original
continuous energy certificates. -/
theorem impossible (W : C.CompleteWheel)
    (hstep : ∀ i,N.step i≤3)
    (hthree : ∀ i,N.step i=3→∀ t : Fin 3,∃ f : D.Face,
      f.val={C.cycle.vertex i,D.boundary.owner (N.fanOwner i t.val),
        D.boundary.owner (N.fanOwner i (t.val+1))}) : False := by
  classical
  have hK : C.K=6 := by
    have hh := C.b14_resource_pairs hR hB
    unfold DiskCovering.N21.Lower.Classification.ResourcePairs.Allowed14 at hh
    omega
  let s := N.wordAt hk
  have hrange (i : Fin 6) : 1≤s i ∧ s i≤3 := by
    have hp := N.word_positive_of_full hk hK i
    exact ⟨Nat.succ_le_of_lt hp, hstep ((finCongr hk).symm i)⟩
  have hsum : (∑ i,s i)=14 := N.word_sum hk hB
  obtain ⟨j,o,r,hmatch⟩ := DiskCovering.N21.Lower.Classification.B14WheelWords.complete s hrange hsum
  have H := DiskCovering.N21.Lower.Classification.B14WheelWords.binding s hrange hsum j o r hmatch
  let frame : Fin 14 := ownerIndex (Fin.cast hB N.frame) N.reversed
    (DiskCovering.N21.Lower.Classification.B14WheelWords.shift s j o r)
  let rev : Bool := Bool.xor N.reversed r
  let ring : Fin 6→Fin D.m := fun i=>
    C.cycle.vertex ((finCongr hk).symm (ringIndex o r i))
  have howner (p : Fin 14) :
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame rev p=
        baseOwner (hB := hB) N (DiskCovering.N21.Lower.Classification.B14WheelWords.sourceOwner s j o r p) := by
    unfold DiskCovering.N21.Lower.Classification.CyclicBoundary.owner DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex
      baseOwner DiskCovering.N21.Lower.Classification.SupportedLabels.owner DiskCovering.N21.Lower.Classification.B14WheelWords.sourceOwner
    change D.boundary.owner (Fin.cast hB.symm (ownerIndex frame rev p))=_
    rw [owner_comp]
  have hguard (i : Fin 6) :
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame rev (DiskCovering.N21.Lower.Classification.B14WheelFaces.guard j i)=
        D.boundary.owner (C.support ((finCongr hk).symm (edgeIndex o r i))).owner := by
    rw [howner,H.1 i]
    exact base_guard N hk (edgeIndex o r i)
  have hstar (i : Fin 6) : ∃ f : D.Face,
      f.val={W.deep,ring i,ring (i+1)} := by
    refine ⟨(C.support ((finCongr hk).symm (edgeIndex o r i))).inside,?_⟩
    rw [W.inside_eq]
    have he := cast_edge_ring hk o r i
    change ({C.cycle.vertex _,C.cycle.vertex _,W.deep} : Finset (Fin D.m))=_
    ext v
    have hv := Finset.ext_iff.mp he v
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv ⊢
    dsimp [ring]
    tauto
  have hsupport (i : Fin 6) : ∃ f : D.Face,
      f.val={DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame rev (DiskCovering.N21.Lower.Classification.B14WheelFaces.guard j i),
        ring i,ring (i+1)} := by
    refine ⟨(C.support ((finCongr hk).symm (edgeIndex o r i))).outside,?_⟩
    rw [(C.support ((finCongr hk).symm (edgeIndex o r i))).outside_eq,hguard]
    have he := cast_edge_ring hk o r i
    ext v
    have hv := Finset.ext_iff.mp he v
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv ⊢
    dsimp [ring]
    tauto
  have hfan (i : Fin 6) (hi : DiskCovering.N21.Lower.Classification.B14WheelFaces.gap j i=2) (t : Fin 3) :
      ∃ f : D.Face,f.val={ring i,
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame rev
          (DiskCovering.N21.Lower.Classification.B14WheelFaces.start j i+⟨t.val,by omega⟩),
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame rev
          (DiskCovering.N21.Lower.Classification.B14WheelFaces.start j i+⟨t.val+1,by omega⟩)} := by
    let v : Fin C.cycle.length := (finCongr hk).symm (ringIndex o r i)
    have hv : N.step v=3 := by
      have hh := hmatch i
      rw [hi] at hh
      exact hh.symm
    let q : Fin 3 := ⟨if r then 2-t.val else t.val,by split_ifs <;> omega⟩
    obtain ⟨f,hf⟩ := hthree v hv q
    refine ⟨f,?_⟩
    have hpoint (a : Fin 4) :
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame rev
          (DiskCovering.N21.Lower.Classification.B14WheelFaces.start j i+⟨a.val,by omega⟩)=
        D.boundary.owner (N.fanOwner v (if r then 3-a.val else a.val)) := by
      rw [howner,H.2 i hi a]
      have hb : (if r then 3-a.val else a.val)<14 := by split_ifs <;> omega
      simpa only [s,v,Nat.mod_eq_of_lt hb] using
        base_fan N hk (ringIndex o r i) (if r then 3-a.val else a.val)
    rw [hpoint ⟨t.val,by omega⟩,hpoint ⟨t.val+1,by omega⟩]
    cases hr : r
    · simpa [q,hr,v,ring] using hf
    · have ha : 3-t.val=(2-t.val)+1 := by omega
      have hb : 3-(t.val+1)=2-t.val := by omega
      simpa [q,hr,v,ring,ha,hb,Finset.pair_comm,
        Finset.insert_comm] using hf
  have hfan' (i : Fin 6) (hi : DiskCovering.N21.Lower.Classification.B14WheelFaces.gap j i=2) (t : Fin 3) :
      ∃ f : D.Face,f.val={ring i,
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame rev
          (DiskCovering.N21.Lower.Classification.B14WheelFaces.start j i+⟨t.val,by omega⟩),
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame rev
          (DiskCovering.N21.Lower.Classification.B14WheelFaces.start j i+⟨t.val,by omega⟩+1)} := by
    have he : (⟨t.val+1,by omega⟩ : Fin 14)=⟨t.val,by omega⟩+1 := by
      fin_cases t <;> rfl
    simpa only [he,add_assoc] using hfan i hi t
  obtain ⟨F⟩ := DiskCovering.N21.Lower.Classification.B14WheelFaces.of_physical_faces D hB j frame rev
    ring W.deep hstar hsupport hfan'
  exact F.impossible hR

end
end DiskCovering.N21.Lower.Classification.B14WheelAssembly
