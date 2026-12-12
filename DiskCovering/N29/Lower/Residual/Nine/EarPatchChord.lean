module

public import DiskCovering.N29.Lower.Residual.Nine.EarCanonicalFaces
public import DiskCovering.N29.Lower.Residual.Twelve.Chord

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (exterior vertices)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {A : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q A.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed A Q hb P hs}

theorem align_original (B : Placed A Q hb P hs) (full : Q=Finset.univ \ positiveOwners d)
    (v o : S→Fin n) (L : B18.K9.Classification.Eighteen.Chord.NineLabels (Classification.Eighteen.shell Q (positiveOwners d) A.labels.1) (positiveOwners d) A.labels.1 v o) :
    ∃ h : S≃S,(∀ i,v i=patchSite P hs (h i)) ∧ ∀ i,closeStep (h i) (h (i+1)) := by
  let w := patchSite P hs
  have wi : Function.Injective w := P.vertices.injective.comp (finCongr hs.symm).injective
  have vw : ∀ i,∃ j,v i=w j := by
    intro i
    have mem : v i∈Finset.univ.image P.vertices := by
      rw [P.vertex_set]
      change v i∈Classification.Eighteen.shell Q (positiveOwners d) A.labels.1
      rw [←L.2.1]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨s,_,eq⟩:=Finset.mem_image.mp mem
    refine ⟨finCongr hs s,?_⟩
    change v i=P.vertices (finCongr hs.symm (finCongr hs s))
    rw [show finCongr hs.symm (finCongr hs s)=s from (finCongr hs).symm_apply_apply s]
    exact eq.symm
  choose p lab using vw
  have pi : Function.Injective p := fun i j e=>L.1 ((lab i).trans ((congrArg w e).trans (lab j).symm))
  let h:=Equiv.ofBijective p ⟨pi,Finite.surjective_of_injective pi⟩
  have wQ (j) : w j∈Q := (Finset.mem_filter.mp (P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (finCongr hs.symm j)))).1
  have out (j) : w j∉positiveOwners d := (Finset.mem_sdiff.mp (full ▸ wQ j)).2
  have oQ (k : Fin n) (hk : k∈positiveOwners d) : k∉Q := by rw [full];simp [hk]
  have splitQ (a b x : Fin n) (ha : a∈Q) (hb : b∈Q) (hx : x∉Q) :
      ({a,b,x}:Finset (Fin n))∩Q={a,b} := by
    ext t;simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton];aesop
  refine ⟨h,lab,fun i=>?_⟩
  let F : Finset (Fin n):={v i,v (i+1),o i}
  have mem : F∈A.labels.1 := by simpa only [(by decide : ∀ i:S,finRotate 9 i=i+1)] using L.2.2.2 i
  have ownSet : F∩positiveOwners d={o i} := by
    change ({v i,v (i+1),o i}:Finset (Fin n))∩positiveOwners d={o i}
    rw [lab i,lab (i+1)]
    ext t;simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    have a:=out (p i);have b:=out (p (i+1));have c:=L.2.2.1 i;aesop
  have m : F∈B15.Classification.FifteenOuter.row A 1 := Finset.mem_filter.mpr ⟨mem,by rw [ownSet];simp⟩
  obtain ⟨idx,_,id⟩:=Finset.mem_image.mp (B.exterior.sso.symm ▸ m)
  let j:=finCongr hs idx
  have v0 : P.vertices idx=w j := by simp [j,w,patchSite]
  have v1 : P.vertices (finRotate P.size idx)=w (j+1) := by
    have e:=Bridge.Receiver.BridgeLeaf.Trace.rotate_cast hs j
    have idxEq : finCongr hs.symm j=idx := (finCongr hs).symm_apply_apply idx
    change P.vertices (finRotate P.size idx)=P.vertices (finCongr hs.symm (j+1))
    rw [←e,idxEq]
  have ix:=congrArg (fun z : Finset (Fin n)=>z∩Q) id
  change ({P.vertices idx,P.vertices (finRotate P.size idx),P.supporter idx}:Finset (Fin n))∩Q=
    ({v i,v (i+1),o i}:Finset (Fin n))∩Q at ix
  rw [v0,v1,lab i,lab (i+1),splitQ _ _ _ (wQ j) (wQ (j+1)) (oQ _ (P.genuine_owner idx)),
    splitQ _ _ _ (wQ _) (wQ _) (oQ _ (L.2.2.1 i))] at ix
  have ids:({p i,p (i+1)}:Finset S)={j,j+1} := by
    apply Finset.image_injective wi;simpa only [Finset.image_insert,Finset.image_singleton] using ix.symm
  exact (by decide : ∀ i j u:S,({i,j}:Finset S)={u,u+1} → closeStep i j) _ _ _ ids

theorem original_ear (B : Placed A Q hb P hs) (full : Q=Finset.univ \ positiveOwners d)
    (aut : Autonomous d m r A.labels Q) (M : CappedMinimum 29 n r d) (win : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (attach : n<(positiveOwners d).card+Q.card+4) (chord : ShellChord P hs) :
    EarFace P hs := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.ear_of_chord_aligned (hb:=hb) (align_original B full) aut M win hu attach chord

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
