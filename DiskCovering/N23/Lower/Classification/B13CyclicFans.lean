module

public import DiskCovering.N23.Lower.Classification.B13CyclicPorts
public import DiskCovering.N23.Lower.Geometry.B13UniqueRelabelActual

@[expose] public section

/-! Transport a forced eight-rim fan word to the original thirteen-owner
cycle.  Reflection reverses both each fan and the cyclic successor; all
five marks and the actual special OOI face use that one label map. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (UniqueCyclicMatch b13_unique_cyclic_excludes)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Geometry.B13RingPrice DiskCovering.N23.Lower.Classification.B13CyclicWords
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

structure CyclicFans (hB : D.B=13) where
  position : UniquePosition
  rim : Fin 8 ≃ Fin D.centralBoundary.size
  reversed : Bool
  next : ∀ i,rim (finRotate 8 i)=
    if reversed then (finRotate D.centralBoundary.size).symm (rim i)
    else finRotate D.centralBoundary.size (rim i)
  fan_eq : ∀ i,D.fanLength (rim i)=DiskCovering.N23.Lower.Classification.B13CyclicWords.fan position i

def reversePort {n : ℕ} (k : Fin (n+1)) : Fin (n+1) :=
  ⟨n-k.val,by omega⟩

private theorem reversePort_zero (n : ℕ) : reversePort (0 : Fin (n+1))=Fin.last n := by
  apply Fin.ext
  simp [reversePort]

private theorem reversePort_last (n : ℕ) : reversePort (Fin.last n)=0 := by
  apply Fin.ext
  simp [reversePort]

namespace CyclicFans
variable {D} {hB : D.B=13} (P : D.CyclicFans hB)

def rawOwner (i : Fin 8) (k : Fin (fan P.position i+1)) : Fin 13 :=
  Fin.cast hB (D.fanOwner (D.b13_no_outside hB) (P.rim i)
    (Fin.cast (congrArg (fun n => n+1) (P.fan_eq i)).symm k))

theorem rawOwner_next (i : Fin 8) (k : Fin (fan P.position i)) :
    P.rawOwner i k.succ=finRotate 13 (P.rawOwner i k.castSucc) := by
  let j : Fin (D.fanLength (P.rim i)) := Fin.cast (P.fan_eq i).symm k
  have h := congrArg (Fin.cast hB)
    (D.fanOwner_next (D.b13_no_outside hB) (D.b13_capCount_zero hB) (P.rim i) j)
  have hleft : P.rawOwner i k.succ=
      Fin.cast hB (D.fanOwner (D.b13_no_outside hB) (P.rim i) j.succ) := by
    apply congrArg (fun l => Fin.cast hB
      (D.fanOwner (D.b13_no_outside hB) (P.rim i) l))
    exact Fin.ext rfl
  have hright : Fin.cast hB
      (D.boundary.next (D.fanOwner (D.b13_no_outside hB) (P.rim i) j.castSucc))=
      finRotate 13 (P.rawOwner i k.castSucc) := by
    apply Fin.ext
    simp only [rawOwner,Fin.val_cast,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hB]
    rfl
  exact hleft.trans (h.trans hright)

theorem rawOwner_first (i : Fin 8) :
    P.rawOwner i 0=Fin.cast hB (D.supportOwner
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary (P.rim i))) := by
  change Fin.cast hB (D.fanOwner (D.b13_no_outside hB) (P.rim i) 0)=_
  rw [D.fanOwner_first]

theorem rawOwner_last (i : Fin 8) :
    P.rawOwner i (Fin.last (fan P.position i))=Fin.cast hB (D.supportOwner (P.rim i)) := by
  have he : Fin.cast (congrArg (fun n => n+1) (P.fan_eq i)).symm
      (Fin.last (fan P.position i))=Fin.last (D.fanLength (P.rim i)) := by
    apply Fin.ext
    exact (P.fan_eq i).symm
  unfold rawOwner
  rw [he,D.fanOwner_last]

def port (i : Fin 8) (k : Fin (fan P.position i+1)) : Fin 13 :=
  if P.reversed then P.rawOwner i (reversePort k) else P.rawOwner i k

theorem port_step (i : Fin 8) (k : Fin (fan P.position i)) :
    P.port i k.succ=next13 P.reversed (P.port i k.castSucc) := by
  cases hr : P.reversed with
  | false =>
      simpa only [port,hr,Bool.false_eq_true,ite_false,next13] using P.rawOwner_next i k
  | true =>
      let j : Fin (fan P.position i) := ⟨fan P.position i-k.val-1,by have hk:=k.isLt;omega⟩
      have h₀ : reversePort k.succ=j.castSucc := by
        apply Fin.ext
        simp only [reversePort,Fin.val_mk,Fin.val_succ,Fin.val_castSucc,j]
        omega
      have h₁ : reversePort k.castSucc=j.succ := by
        apply Fin.ext
        simp only [reversePort,Fin.val_mk,Fin.val_succ,Fin.val_castSucc,j]
        have hk:=k.isLt
        omega
      simp only [port,hr,ite_true,next13,h₀,h₁]
      rw [P.rawOwner_next,Equiv.symm_apply_apply]

theorem port_join (i : Fin 8) :
    P.port (finRotate 8 i) 0=P.port i (Fin.last (fan P.position i)) := by
  cases hr : P.reversed with
  | false =>
      simp only [port,hr,Bool.false_eq_true,ite_false]
      rw [P.rawOwner_first,P.rawOwner_last,P.next]
      simp only [hr,Bool.false_eq_true,ite_false,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,
        Equiv.symm_apply_apply]
  | true =>
      simp only [port,hr,ite_true,reversePort_zero,reversePort_last]
      rw [P.rawOwner_last,P.rawOwner_first,P.next]
      simp only [hr,ite_true,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous]

def ports : Ports P.position P.reversed :=
  ⟨P.port,P.port_step,P.port_join⟩

def twoFan (i : Fin 8) (hi : fan P.position i=2) : D.TwoFan :=
  ⟨P.rim i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(P.fan_eq i).trans hi⟩⟩

theorem port_middle (i : Fin 8) (hi : fan P.position i=2) :
    P.port i ⟨1,by rw [hi];decide⟩=D.markedOwner hB (P.twoFan i hi) := by
  have hm : reversePort (⟨1,by rw [hi];decide⟩ : Fin (fan P.position i+1))=
      ⟨1,by rw [hi];decide⟩ := by
    apply Fin.ext
    simp only [reversePort,Fin.val_mk,hi]
  unfold port
  rw [hm]
  split_ifs <;>
    apply congrArg (fun j => Fin.cast hB
      (D.fanOwner (D.b13_no_outside hB) (P.rim i) j)) <;> exact Fin.ext rfl

theorem twoFan_surjective (j : D.TwoFan) :
    ∃ i : Fin 8, ∃ hi : fan P.position i=2,P.twoFan i hi=j := by
  obtain ⟨i,he⟩ := P.rim.surjective j.val
  have hi : fan P.position i=2 := by rw [← P.fan_eq,he];exact D.twoFan_length j
  exact ⟨i,hi,Subtype.ext he⟩

theorem marked_labels :
    P.position.marked.image P.ports.labels=D.markedOwners hB := by
  ext j
  constructor
  · intro hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨i,hi,rfl⟩ := (middle_members P.position k).mp hk
    apply Finset.mem_image.mpr
    refine ⟨P.twoFan i hi,Finset.mem_univ _,?_⟩
    exact (P.port_middle i hi).symm.trans (P.ports.middle_labels i hi)
  · intro hj
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨i,hi,rfl⟩ := P.twoFan_surjective a
    apply Finset.mem_image.mpr
    refine ⟨middleIndex P.position i,(middle_members _ _).mpr ⟨i,hi,rfl⟩,?_⟩
    exact (P.ports.middle_labels i hi).symm.trans (P.port_middle i hi)

def uniqueSite : Fin D.m := D.centralBoundary.vertex (P.rim (uniqueIndex P.position))

theorem uniqueSite_inner : P.uniqueSite∈D.interiorSites :=
  DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (D.centralVertex_inner _)

theorem uniqueSite_not_twoFan (j : D.TwoFan) :
    P.uniqueSite≠D.centralBoundary.vertex j.val := by
  intro he
  have hr := D.centralBoundary.vertex.injective he
  have h := P.fan_eq (uniqueIndex P.position)
  rw [hr,D.twoFan_length j,fan_unique] at h
  omega

def specialFace : D.Face :=
  D.fanFace (P.rim (uniqueIndex P.position))
    ⟨0,by rw [P.fan_eq,fan_unique];decide⟩

theorem specialFace_vertices : P.specialFace.val=
    {P.uniqueSite,
      D.owner13 hB (P.rawOwner (uniqueIndex P.position) 0),
      D.owner13 hB (P.rawOwner (uniqueIndex P.position)
        (Fin.last (fan P.position (uniqueIndex P.position))))} := by
  rw [specialFace,D.fanFace_vertices (D.b13_no_outside hB)]
  have hn : D.fanLength (P.rim (uniqueIndex P.position))=1 :=
    (P.fan_eq _).trans (fan_unique _)
  apply congrArg₂ (fun b c => ({P.uniqueSite,b,c} : Finset (Fin D.m)))
  · apply congrArg (fun k => D.boundary.owner
      (D.fanOwner (D.b13_no_outside hB) (P.rim (uniqueIndex P.position)) k))
    exact Fin.ext rfl
  · apply congrArg (fun k => D.boundary.owner
      (D.fanOwner (D.b13_no_outside hB) (P.rim (uniqueIndex P.position)) k))
    apply Fin.ext
    simp only [Fin.val_succ,Fin.val_cast,Fin.val_last,fan_unique]

theorem specialFace_port_members :
    D.owner13 hB (P.port (uniqueIndex P.position) 0)∈P.specialFace.val ∧
    D.owner13 hB (P.port (uniqueIndex P.position)
      (Fin.last (fan P.position (uniqueIndex P.position))))∈P.specialFace.val := by
  rw [P.specialFace_vertices]
  cases hr : P.reversed <;>
    simp [port,hr,reversePort_zero,reversePort_last]

def cyclicMatch : (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.UniqueCyclicMatch D) hB P.uniqueSite where
  position := P.position
  labels := P.ports.labels
  reflected := P.reversed
  successor := P.ports.labels_next
  marked := P.marked_labels
  face := P.specialFace
  site_mem := by rw [P.specialFace_vertices];simp
  left_mem := by
    rw [← P.ports.special_first]
    exact P.specialFace_port_members.1
  right_mem := by
    rw [← P.ports.special_last]
    exact P.specialFace_port_members.2

theorem excludes (hd : D.degree P.uniqueSite=5) : False :=
  (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.b13_unique_cyclic_excludes D) hB P.uniqueSite_inner hd P.uniqueSite_not_twoFan P.cyclicMatch

end CyclicFans
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
