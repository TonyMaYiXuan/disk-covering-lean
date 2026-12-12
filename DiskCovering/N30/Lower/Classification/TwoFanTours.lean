module

public import DiskCovering.N30.Lower.Classification.TwoFanEars

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanTours
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.TwoFanJunctions DiskCovering.N30.Lower.Classification.TwoFanEars
open scoped BigOperators Classical
noncomputable section

def index {k : ℕ} (hk : k=9) (b : Fin k) (i : Fin 9) : Fin k :=
  ((b.cast hk)+i).cast hk.symm

theorem index_injective {k : ℕ} (hk : k=9) (b : Fin k) : Function.Injective (index hk b) := by
  subst k
  intro a d h
  exact add_left_cancel (show b+a=b+d from h)

theorem index_next {k : ℕ} (hk : k=9) (b : Fin k) (i : Fin 9) :
    index hk b (finRotate 9 i)=finRotate k (index hk b i) := by
  subst k
  change b + finRotate 9 i = finRotate 9 (b + i)
  simp only [finRotate_apply]
  exact add_assoc b i 1 |>.symm

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}

def vertex (P : Data D.center Q) (hk : P.size=9) (b : Fin P.size) (i : Fin 9) : Fin D.m :=
  P.vertex (index hk b i)

/-- Original cyclic labels with an optional ear at slot eight. In the eight-edge
tour the closing edge seven-to-zero is the ear chord. -/
structure Tour (S : Spine D Q) (P : Data D.center Q) (k : ℕ) where
  size_eq : P.size=9
  base : Fin P.size
  length_le : k≤9
  face : Fin k → D.Face
  owner : Fin k → Fin D.m
  deep : ∀ i, owner i=S.x ∨ owner i=S.y
  labels : ∀ i, (face i).val={
    vertex P size_eq base (i.castLE length_le),
    vertex P size_eq base ((finRotate k i).castLE length_le),owner i}
  central : ∀ i, (face i).val⊆Q
  ears : Finset D.Face
  ears_card : ears.card+k=9
  ear_labels : ∀ e∈ears, e.val={vertex P size_eq base 7,
    vertex P size_eq base 8,vertex P size_eq base 0}

variable {S : Spine D Q} {P : Data D.center Q}

theorem install (C : Cut S P) (hk : P.size=9) :
    Nonempty (Tour S P 9) ∨ Nonempty (Tour S P 8) := by
  classical
  cases C with
  | zero noEar edge =>
    left
    let b : Fin P.size := ⟨0,by omega⟩
    let v := index hk b
    have deepFace (i : Fin 9) : DeepFace S (P.insideFace (v i))
        (P.vertex (v i)) (P.vertex (v (finRotate 9 i))) := by
      rw [show v (finRotate 9 i)=finRotate P.size (v i) from index_next hk b i]
      exact edge _
    choose d hd labels using deepFace
    exact ⟨⟨hk,b,by decide,fun i => P.insideFace (v i),d,hd,labels,
      fun i => P.inside_subset _,∅,by simp,by simp⟩⟩
  | one s e f he earLeft earRight uniqueEar other hcentral chord edge =>
    right
    let b := finRotate P.size (finRotate P.size s)
    let v := index hk b
    have ids {l : ℕ} (hl : l=9) (t : Fin l) :
        let a := finRotate l (finRotate l t)
        index hl a 7=t ∧ index hl a 8=finRotate l t ∧ index hl a 0=a := by
      subst l
      revert t
      decide +kernel
    obtain ⟨h7,h8,h0⟩ := ids hk s
    change v 7=s at h7
    change v 8=finRotate P.size s at h8
    change v 0=b at h0
    let slot (i : Fin 8) : Fin 9 := i.castLE (by decide)
    have steps : ∀ i : Fin 8, i≠7 →
        slot (finRotate 8 i)=finRotate 9 (slot i) ∧ slot i≠7 ∧ slot i≠8 := by
      decide +kernel
    let faces (i : Fin 8) := if i=7 then f else P.insideFace (v (slot i))
    have mixed (i : Fin 8) : DeepFace S (faces i) (P.vertex (v (slot i)))
        (P.vertex (v (slot (finRotate 8 i)))) := by
      by_cases hi : i=7
      · subst i
        rw [show slot (7:Fin 8)=7 from rfl,show slot (finRotate 8 (7:Fin 8))=0 from by decide,
          h7,h0]
        simpa only [faces,ite_eq_left rfl,b] using chord
      · obtain ⟨hstep,hn7,hn8⟩ := steps i hi
        have hn1 : v (slot i)≠s := fun hh => hn7 (index_injective hk b (hh.trans h7.symm))
        have hn2 : v (slot i)≠finRotate P.size s :=
          fun hh => hn8 (index_injective hk b (hh.trans h8.symm))
        rw [hstep,show v (finRotate 9 (slot i))=finRotate P.size (v (slot i))
          from index_next hk b _]
        simpa only [faces,ite_eq_right hi] using edge _ hn1 hn2
    choose d hd labels using mixed
    have central (i : Fin 8) : (faces i).val⊆Q := by
      by_cases h : i=7
      · simpa only [faces,ite_eq_left h] using hcentral
      · simpa only [faces,ite_eq_right h] using P.inside_subset (v (slot i))
    refine ⟨⟨hk,b,by decide,faces,d,hd,labels,central,{e},by simp,?_⟩⟩
    intro g hg
    have same : g = e := Finset.mem_singleton.mp hg
    rw [same]
    change e.val={P.vertex (v 7),P.vertex (v 8),P.vertex (v 0)}
    simpa only [h7,h8,h0,b] using he

theorem physical {ρ : ℝ} (M : StrictModel ρ) (hN : M.diagram.m=M.diagram.B+11) :
    ∃ (S : Spine M.diagram (originalBlock M.root)) (P : Data M.diagram.center (originalBlock M.root)),
      (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P j)
        (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P (finRotate P.size j)))=1 ∧
      (Nonempty (Tour S P 9) ∨ Nonempty (Tour S P 8)) := by
  obtain ⟨S,P,hk,hw,C⟩ := DiskCovering.N30.Lower.Classification.TwoFanEars.physical M hN
  exact ⟨S,P,hw,install C hk⟩

end
end DiskCovering.N30.Lower.Classification.TwoFanTours
