module

public import DiskCovering.N29.Lower.B16.RingDegree
public import DiskCovering.N29.Lower.B16.WideWindow
public import DiskCovering.N29.Lower.B16.Leaf.Rows

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch cycleNext onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n k : ℕ} [NeZero k] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin k→Fin n}
variable {hb : (positiveOwners d).card=16}

theorem apex_at_address (R:Full D Q v o) (A:Autonomous d mark r D.labels Q)
    (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    {j:Fin k} {t:ℕ} (active:t<W.g j) :
    let i:=W.start+((OwnerAnnulus.Sixteen.Wide.Paths.startAt W.g j.val+t:ℕ):O)
    R.third (slot hb i)=v (W.perm j) := by
  let i:=W.start+((OwnerAnnulus.Sixteen.Wide.Paths.startAt W.g j.val+t:ℕ):O)
  let u:=ownerAt D hb;let z:=v (W.perm j);let y:=R.third (slot hb i)
  obtain ⟨w,_,_,uniq⟩:=Leaf.Classification.SixteenLeaf.rim_thirds_of_no_owner_face D hb none
  have a : ({y,u i,u (i+1)}:Finset (Fin n))∈D.labels.1:=by
    have actual := R.rimFaces (slot hb i)
    have next : cycleNext (slot hb i)=slot hb (i+1) := OwnerAnnulus.Sixteen.slot_next hb i
    rw [side,next] at actual
    exact actual
  have b : ({z,u i,u (i+1)}:Finset (Fin n))∈D.labels.1:=W.faces j t active
  have same := (uniq i _ a (by simp [u]) (by simp [u,OwnerAnnulus.Sixteen.Cut.nextOwner])).trans
    (uniq i _ b (by simp [u]) (by simp [u,OwnerAnnulus.Sixteen.Cut.nextOwner])).symm
  have hit : y∈({z,u i,u (i+1)}:Finset (Fin n)):=same ▸ Finset.mem_insert_self _ _
  obtain ⟨s,_,yeq⟩:=Finset.mem_image.mp (R.onShell (slot hb i))
  change v s=y at yeq
  have yq : y∈Q:=yeq ▸ (Finset.mem_filter.mp (R.labels.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ s))).1
  have own (l:O) : u l∈positiveOwners d:=(OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ l)
  rcases (show y=z ∨ y=u i ∨ y=u (i+1) by simpa using hit) with eq|eq|eq
  · exact eq
  · exact (Finset.disjoint_left.mp A.nonowners yq (eq.symm ▸ own _)).elim
  · exact (Finset.disjoint_left.mp A.nonowners yq (eq.symm ▸ own _)).elim

private theorem nat_groups (g:Fin k→ℕ) (sum:(∑ j,g j)=16) (s:O) (f:O→ℕ) :
    (∑ j:Fin k,∑ t∈Finset.range (g j),f (s+((OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val+t:ℕ):O)))=∑ i,f i := by
  have site (j:Fin k) : (j.val:Fin k)=j:=Fin.ext (by simp)
  have complete : OwnerAnnulus.Sixteen.Wide.Paths.startAt g k=16:=by
    rw [OwnerAnnulus.Sixteen.Wide.Paths.startAt,←Fin.sum_univ_eq_sum_range (fun j:ℕ=>g (j:Fin k)) k];simpa only [site] using sum
  let H:=fun j:ℕ=>f (s+(j:O))
  let G:=fun j:ℕ=>∑ t∈Finset.range (g (j:Fin k)),H (OwnerAnnulus.Sixteen.Wide.Paths.startAt g j+t)
  have pre (l:ℕ) : (∑ j∈Finset.range l,G j)=∑ t∈Finset.range (OwnerAnnulus.Sixteen.Wide.Paths.startAt g l),H t:=by
    induction l with
    | zero=>simp [OwnerAnnulus.Sixteen.Wide.Paths.startAt]
    | succ l ih=>
      have next : OwnerAnnulus.Sixteen.Wide.Paths.startAt g (l+1)=OwnerAnnulus.Sixteen.Wide.Paths.startAt g l+g (l:Fin k):=Finset.sum_range_succ _ _
      rw [Finset.sum_range_succ,ih,next,Finset.sum_range_add]
  have eq:=pre k
  rw [complete,←Fin.sum_univ_eq_sum_range G k,←Fin.sum_univ_eq_sum_range H 16] at eq
  have i16 (i:O) : (i.val:O)=i:=Fin.ext (by simp)
  have shifted : (∑ i:O,H i.val)=∑ i,f i := by
    simp only [H,i16]
    exact Equiv.sum_comp (Equiv.addLeft s) f
  simpa only [G,H,site,i16] using eq.trans shifted

theorem apex_count (R:Full D Q v o) (A:Autonomous d mark r D.labels Q)
    (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (j:Fin k) :
    (Finset.univ.filter (fun t:Index d=>R.third t=v (W.perm j))).card=W.g j := by
  let h:=fun i:O=>if R.third (slot hb i)=v (W.perm j) then (1:ℕ) else 0
  have point (t:Fin k) :
      (∑ s∈Finset.range (W.g t),h (W.start+((OwnerAnnulus.Sixteen.Wide.Paths.startAt W.g t.val+s:ℕ):O)))=if t=j then W.g j else 0 := by
    have hit (s : ℕ) (s0:s∈Finset.range (W.g t)) :
        h (W.start+((OwnerAnnulus.Sixteen.Wide.Paths.startAt W.g t.val+s:ℕ):O))=if t=j then 1 else 0 := by
      simp only [h,apex_at_address R A W none (Finset.mem_range.mp s0),R.labels.1.eq_iff,W.perm.injective.eq_iff]
    rw [Finset.sum_congr rfl hit]
    by_cases eq:t=j <;> simp [eq]
  have tally:=nat_groups W.g W.sum W.start h
  simp only [point,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at tally
  let f:=fun t:Index d=>if R.third t=v (W.perm j) then (1:ℕ) else 0
  have transport : ∑ i:O,h i=∑ t:Index d,f t:=Equiv.sum_comp (slot hb) f
  rw [transport] at tally
  simp only [f,Finset.sum_boole] at tally
  exact tally.symm

def centralStar (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) :=
  ((onBlock D.labels.1 Q).filter (fun f=>x∈f)).card

/-- Each real shell vertex sees its two SSO triangles, its observed SOO-sector run, and every incident central face. -/
theorem local_degree (P:ShellPatch (positiveOwners d) Q D.labels.1) (size:P.size=k)
    (R:Full D Q v o) (A:Autonomous d mark r D.labels Q) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (none:∀ f∈D.labels.1,¬f⊆positiveOwners d) (j:Fin k) :
    (neighbors D.labels.1 (v (W.perm j))).card=centralStar D Q (v (W.perm j))+2+W.g j := by
  let x:=v (W.perm j);let w:=fun f:Finset (Fin n)=>if x∈f then 1 else 0
  let F:=onBlock D.labels.1 Q;let S:=Finset.univ.image (shellSide v o);let Orows:=Finset.univ.image (side D R.third)
  have vq (i):v i∈Q:=(Finset.mem_filter.mp (R.labels.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))).1
  have no (i):v i∉positiveOwners d:=Finset.disjoint_left.mp A.nonowners (vq i)
  have neq (i):x≠o i:=fun eq=>no _ (eq.symm ▸ R.labels.2.2.1 i)
  have ow (i):D.owner i∈positiveOwners d:=D.listed.2.1 ▸ Finset.mem_image_of_mem D.owner (Finset.mem_univ i)
  have orim (i):x≠D.owner i:=fun eq=>no _ (eq.symm ▸ ow i)
  have fs : Disjoint F S:=by
    apply Finset.disjoint_left.mpr;rintro f mf ms;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ms
    exact Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp mf).2 (by simp [shellSide])) (R.labels.2.2.1 i)
  have fo : Disjoint F Orows:=by
    apply Finset.disjoint_left.mpr;rintro f mf mo;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mo
    exact Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp mf).2 (by simp [side])) (ow i)
  have all : D.labels.1=(F∪S)∪Orows:=R.fill
  have star : (∑ f∈D.labels.1,w f)=(neighbors D.labels.1 x).card:=by
    simp only [w,Finset.sum_boole]
    exact (original_degree D (no (W.perm j))).2
  have central : (∑ f∈F,w f)=centralStar D Q x:=by simp [w,centralStar,F]
  have start (i:Fin k) : w (shellSide v o i)=(if W.perm j=i then 1 else 0)+(if W.perm j=finRotate k i then 1 else 0) := by
    have ne:=Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have:=P.size_ge;omega) i
    by_cases first:W.perm j=i <;> by_cases second:W.perm j=finRotate k i <;>
      simp_all [w,x,shellSide,R.labels.1.eq_iff,neq i]
  have ss : (∑ f∈S,w f)=2 := by
    rw [show S=Finset.univ.image (shellSide v o) from rfl,Finset.sum_image (fun _ _ _ _ eq=>R.distinctShell eq)]
    simp only [start,Finset.sum_add_distrib]
    have rotate : (∑ i:Fin k,if W.perm j=finRotate k i then 1 else 0)=∑ i:Fin k,if W.perm j=i then 1 else 0:=
      Equiv.sum_comp (finRotate k) (fun i=>if W.perm j=i then (1:ℕ) else 0)
    rw [rotate];simp
  have ownerRows : (∑ f∈Orows,w f)=W.g j := by
    rw [show Orows=Finset.univ.image (side D R.third) from rfl,Finset.sum_image (fun _ _ _ _ eq=>R.distinctRim eq)]
    have fee (t):w (side D R.third t)=if R.third t=v (W.perm j) then 1 else 0 := by
      simp [w,side,orim,x,eq_comm]
    simp only [fee,Finset.sum_boole];exact apex_count R A W none j
  conv at star =>
    lhs
    rw [all,Finset.sum_union (Finset.disjoint_union_left.mpr ⟨fo,R.apart.symm⟩),Finset.sum_union fs,central,ss,ownerRows]
  exact star.symm

theorem forced (P:ShellPatch (positiveOwners d) Q D.labels.1) (size:P.size=k)
    (R:Full D Q v o) (A:Autonomous d mark r D.labels Q) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (none:∀ f∈D.labels.1,¬f⊆positiveOwners d) (six:∀ z∈Q,(neighbors D.labels.1 z).card=6) (j:Fin k) :
    W.g j+centralStar D Q (v (W.perm j))=4 := by
  have val:=local_degree P size R A W none j
  have inQ: v (W.perm j)∈Q:=(Finset.mem_filter.mp (R.labels.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))).1
  have deg:=six _ inQ
  omega
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore
