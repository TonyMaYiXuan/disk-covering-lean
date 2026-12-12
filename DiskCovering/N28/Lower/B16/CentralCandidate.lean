module

public import DiskCovering.N28.Lower.B16.CandidateEdges
public import DiskCovering.N28.Lower.B16.CentralRuns
public import DiskCovering.N28.Lower.Classification.OwnerReading

@[expose] public section

/-! An extra advance at a seam between two deep runs gives the candidate
contacts on the original covers. The outer reading uses the positive
direction of the actual owner cycle. -/
namespace DiskCovering.N28.Lower.B16.CentralCandidate
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.B16.CandidateEdges DiskCovering.N28.Lower.B16.CentralRuns Geometry.Rod.BoundaryPhase Geometry.Radial.BoundaryPhase
open scoped Classical BigOperators
noncomputable section

private def advances : Fin 9 → ℕ := ![2,1,2,2,2,2,2,1,2]
private def incoming : Fin 9 → Fin 16 := ![15,1,2,4,6,8,10,12,13]

private theorem next_incoming : ∀ i : Fin 9, incoming (i+1) = incoming i+Fin.ofNat 16 (advances i) := by
  decide +kernel

private theorem outer_step : ∀ i : Fin 16, succ16 i = i+1 := by decide +kernel
private theorem shell_step : ∀ i : Fin 9, succ9 i = i+1 := by decide +kernel

private theorem outer_slot : ∀ i : Fin 16, ∃ j : Fin 2, j.val < advances (outerWord i) ∧
    incoming (outerWord i) + Fin.ofNat 16 j.val = i := by
  decide +kernel

private theorem cuts : ∀ e : Fin 9, e.val%3=0 → ∃ s : Fin 9, ∃ t : Fin 3,
    (∀ i : Fin 9, band (i+s)=innerWord i+t) ∧
    ∀ i : Fin 9, CentralRuns.Run.minimal (i+s)+(if i+s=e then 1 else 0)=advances i := by
  decide +kernel

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

def site (rim : Fin 9 ≃ Fin A.rim.size) (core : Fin 3 ↪ Fin 28)
    (own : Fin 16 ≃ Fin C.count) (i : Fin 28) : Fin 28 :=
  if h : i.val < 16 then C.owner (own ⟨i.val,h⟩)
  else if h' : i.val < 25 then A.rim.vertex (rim ⟨i.val-16,by omega⟩)
  else core ⟨i.val-25,by omega⟩

theorem site_injective (rim : Fin 9 ≃ Fin A.rim.size) (core : Fin 3 ↪ Fin 28)
    (hd : ∀ i, core i∈deepSites d) (own : Fin 16 ≃ Fin C.count) :
    Function.Injective (site rim core own) := by
  have rs (i : Fin 9) := Finset.mem_inter.mp (A.rim.vertex_mem (rim i))
  have roi (i : Fin 9) := mem_interiorSites.mp (originalBlock_subset A.root (rs i).1)
  have doi (i : Fin 3) := mem_interiorSites.mp (Finset.mem_sdiff.mp (hd i)).1
  have ho (i : Fin 16) := C.owner_boundary (own i)
  have shellOwner (i : Fin 9) (j : Fin 16) :
      A.rim.vertex (rim i) ≠ C.owner (own j) := fun h => roi i (h.symm ▸ ho j)
  have deepOwner (i : Fin 3) (j : Fin 16) :
      core i ≠ C.owner (own j) := fun h => doi i (h.symm ▸ ho j)
  have deepShell (i : Fin 3) (j : Fin 9) :
      core i ≠ A.rim.vertex (rim j) := fun h => (Finset.mem_sdiff.mp (hd i)).2 (h.symm ▸ (rs j).2)
  intro a b he
  unfold site at he
  split_ifs at he
  all_goals first
    | exact (shellOwner _ _ he).elim
    | exact (shellOwner _ _ he.symm).elim
    | exact (deepOwner _ _ he).elim
    | exact (deepOwner _ _ he.symm).elim
    | exact (deepShell _ _ he).elim
    | exact (deepShell _ _ he.symm).elim
    | apply Fin.ext
      exact congrArg (fun i : Fin 16 => i.val) (own.injective (C.owner_injective he))
    | have h := congrArg Fin.val (rim.injective (A.rim.vertex.injective he))
      apply Fin.ext
      dsimp at h
      omega
    | have h := congrArg Fin.val (core.injective he)
      apply Fin.ext
      dsimp at h
      omega

/-- A genuine run and its one excess at a seam determine all the active
candidate contacts, including the deep triangle. -/
theorem of_seam (R : Run A) (h16 : C.count=16)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hU : NormalizedCover d upperRadius)
    (hd : ∀ z∉unitBoundaryCells d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)
    (e : Fin 9) (he : e.val%3=0)
    (hadv : ∀ i, A.advance (R.read i)=CentralRuns.Run.minimal i+(if i=e then 1 else 0)) :
    Nonempty (Classification.CandidateGraph.ContactEdges C) := by
  obtain ⟨s,t,hs,ha⟩ := cuts e he
  let rim := (finCycle s).trans R.read
  let core := (finCycle t).toEmbedding.trans R.deep
  have rim_eq (i : Fin 9) : rim i = R.read (i+s) := rfl
  have core_eq (i : Fin 3) : core i = R.deep (i+t) := rfl
  have rim_next (i : Fin 9) : rim (i+1) = finRotate A.rim.size (rim i) := by
    rw [rim_eq,rim_eq,R.next,finRotate_apply]
    congr 1
    abel
  have step (i : Fin 9) : A.advance (rim i) = advances i := (hadv (i+s)).trans (ha i)
  have steps (i : Fin 9) :
      incoming (i+1) = incoming i+Fin.ofNat 16 (A.advance (rim i)) := by
    rw [step]
    exact next_incoming i
  obtain ⟨owner,m,owner_pos,owner_next,lab⟩ :=
    A.read_advances h16 hQ ho rim rim_next incoming steps
  have core_mem (k : Fin 3) : core k ∈ deepSites d := R.deep_mem _
  let L := Equiv.ofBijective (site rim core owner)
    (Finite.injective_iff_bijective.mp (site_injective rim core core_mem owner))
  have label_o (i : Fin 16) : L (outer i)=C.owner (owner i) := by simp [L,site,outer,i.isLt]
  have label_s (i : Fin 9) : L (shell i)=A.rim.vertex (rim i) := by
    simp [L,site,shell,show ¬16+i.val<16 by omega,show 16+i.val<25 by omega]
  have label_d (i : Fin 3) : L (deep i)=core i := by
    simp [L,site,deep,show ¬25+i.val<16 by omega,show ¬25+i.val<25 by omega]
  let F : RingFrame C := ⟨h16,L,m,fun i => by
    rw [label_o,label_o,outer_step,owner_next,owner_pos]⟩
  refine ⟨contacts_of_rings F hU ?_ (fun i => ?_)⟩
  · intro f hf
    change ∃ g : VoronoiFace d, g.val = f.map L.toEmbedding
    rcases Finset.mem_union.mp hf with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨j,hj,hpos⟩ := outer_slot i
      let a := outerWord i
      let k : Fin (A.advance (rim a)) := ⟨j.val,by rw [step]; exact hj⟩
      let g := A.middleFace (rim a) k
      have hg : g.val = {A.rim.vertex (rim a),C.owner (A.ownerAt hQ (rim a) k.castSucc),
          C.owner (A.ownerAt hQ (rim a) k.succ)} := by
        rw [A.ownerAt_eq,A.ownerAt_eq]
        exact (A.star (rim a)).face_vertices _
      change incoming a+Fin.ofNat 16 j.val=i at hpos
      have hk : incoming a+Fin.ofNat 16 (j.val+1)=i+1 := by
        rw [← hpos]
        apply Fin.ext
        simp [Fin.val_add,Fin.ofNat,Nat.add_mod_mod,Nat.add_assoc]
      refine ⟨g,?_⟩
      rw [hg,lab,lab]
      change {A.rim.vertex (rim a),C.owner (owner (incoming a+Fin.ofNat 16 j.val)),
        C.owner (owner (incoming a+Fin.ofNat 16 (j.val+1)))} = _
      rw [hpos,hk]
      simp only [outFace,Finset.map_insert,Finset.map_singleton,Equiv.toEmbedding_apply,
        label_o,label_s,outer_step]
      ext v
      simp only [a,Finset.mem_insert,Finset.mem_singleton]
      tauto
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      refine ⟨A.rim.insideFace (rim i),?_⟩
      simp only [inFace,Finset.map_insert,Finset.map_singleton,Equiv.toEmbedding_apply,
        label_s,label_d,shell_step,rim_eq]
      rw [R.inside]
      have hm : (finRotate 9) (i+s) = i+1+s := by rw [finRotate_apply]; abel
      rw [hm,hs,←core_eq]
  · change 6 ≤ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (L (deep i))).card
    rw [label_d]
    exact hd _ (mem_interiorSites.mp (Finset.mem_sdiff.mp (core_mem i)).1)

end
end DiskCovering.N28.Lower.B16.CentralCandidate
