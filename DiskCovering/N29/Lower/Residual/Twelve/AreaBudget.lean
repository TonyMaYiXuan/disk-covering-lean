module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaStokes

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
open Bridge.Receiver.BridgeLeaf (Slot rim17)
open DiskCovering.N29.Lower.Residual.Receiver (budget)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped Fin.NatCast BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

def leftSet (K : CanonicalAnnulus Y) := Finset.univ.image (ownerFace K)
def runSet (K : CanonicalAnnulus Y) (i : Slot) := (Finset.range (K.w i-1)).image (shellFace K i)
def rightSet (K : CanonicalAnnulus Y) := Finset.univ.biUnion (runSet K)

private theorem in_left (K : CanonicalAnnulus Y) (i j : Slot) :
    K.o j∈ownerFace K i ↔ j=i ∨ j=i+1 := by simp [ownerFace,(labels K).1.eq_iff,(labels K).2.2]
private theorem in_run (K : CanonicalAnnulus Y) (i j : Slot) (t : ℕ) :
    K.o j∈shellFace K i t ↔ j=i := by simp [shellFace,(labels K).1.eq_iff,(labels K).2.2]

theorem left_inj (K : CanonicalAnnulus Y) : Function.Injective (ownerFace K) := by
  intro i j eq
  have a := (in_left K j i).mp (eq ▸ (in_left K i i).mpr (Or.inl rfl))
  have b := (in_left K j (i+1)).mp (eq ▸ (in_left K i (i+1)).mpr (Or.inr rfl))
  exact (by decide : ∀ i j : Slot,i=j ∨ i=j+1 → i+1=j ∨ i+1=j+1 → i=j) i j a b

private theorem run_inj (K : CanonicalAnnulus Y) (i : Slot) :
    Set.InjOn (shellFace K i) (Finset.range (K.w i-1) : Finset ℕ) := by
  intro j hj k hk eq
  have M : K.w i≤3 := (K.digit i).2
  have jj : j<2 := by have := Finset.mem_range.mp hj;omega
  have kk : k<2 := by have := Finset.mem_range.mp hk;omega
  let x := baseShell K i 0
  have nx := (labels K).2.1.ne ((by decide : ∀ x : S,x≠x+1) x)
  have ny := (labels K).2.1.ne ((by decide : ∀ x : S,x≠x+1+1) x)
  have separate : shellFace K i 0≠shellFace K i 1 := by
    intro same
    have m : K.s x∈shellFace K i 1 := same ▸ (show K.s x∈shellFace K i 0 by simp [shellFace,x])
    have add : baseShell K i 1=x+1 := by
      change ((cursor K.w i.val+1:ℕ):S)=((cursor K.w i.val+0:ℕ):S)+1
      rw [Nat.cast_succ,Nat.add_zero]
    simp only [shellFace,add,Finset.mem_insert,Finset.mem_singleton] at m
    exact m.elim nx (fun h => h.elim ((labels K).2.2 i x).symm ny)
  interval_cases j <;> interval_cases k <;> grind

theorem split_runs (K : CanonicalAnnulus Y) : (↑(Finset.univ:Finset Slot):Set Slot).PairwiseDisjoint (runSet K) := by
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro f a b
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp a
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp b
  exact ne ((in_run K j i y).mp ((hx.trans hy.symm) ▸ (in_run K i i x).mpr rfl))

private theorem disjoint_groups (K : CanonicalAnnulus Y) : Disjoint (leftSet K) (rightSet K) := by
  apply Finset.disjoint_left.mpr
  intro f a b
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨j,_,b⟩ := Finset.mem_biUnion.mp b
  obtain ⟨t,_,e⟩ := Finset.mem_image.mp b
  have i0 := (in_run K j i t).mp (e.symm ▸ (in_left K i i).mpr (Or.inl rfl))
  have i1 := (in_run K j (i+1) t).mp (e.symm ▸ (in_left K i (i+1)).mpr (Or.inr rfl))
  exact ((by decide : ∀ j : Slot,j≠j+1) i) (i0.trans i1.symm)

private theorem total_token (K : CanonicalAnnulus Y) : ∑ i : Slot,(K.w i-1)=9 := by
  have h := K.read.count
  change cursor K.w 17=9 at h
  rw [cursor,←Fin.sum_univ_eq_sum_range] at h
  simpa using h

private theorem sums {R : Type*} [AddCommMonoid R] (K : CanonicalAnnulus Y) (v : Finset (Fin n)→R) :
    (∑ f∈leftSet K,v f)=∑ i : Slot,v (ownerFace K i) ∧
      (∑ f∈rightSet K,v f)=∑ i : Slot,∑ j∈Finset.range (K.w i-1),v (shellFace K i j) := by
  constructor
  · exact Finset.sum_image (fun _ _ _ _ h => left_inj K h)
  · unfold rightSet;rw [Finset.sum_biUnion (split_runs K)]
    apply Finset.sum_congr rfl
    intro i _;exact Finset.sum_image (fun _ hi _ hj eq => run_inj K i hi hj eq)

structure ThreeCaps (K : CanonicalAnnulus Y) (T : Orientation A.labels) : Prop where
  account : ∃ F : FaceSet n,F.card=13 ∧ onBlock A.labels.1 Q⊆F ∧ F⊆A.labels.1 ∧ shellPoly K=∑ f∈F,raw T d f
  nonnegative : 0≤shellPoly K ∧ 0≤shellsArea K T
  full : ownerPoly K≤(39*(faceCap:ℝ)-27/100)*r^2
  core : shellPoly K≤(13*(faceCap:ℝ)-27/100)*r^2
  strip : shellPoly K+shellsArea K T≤(22*(faceCap:ℝ)-27/100)*r^2

theorem three_caps (K : CanonicalAnnulus Y) (hn : n=29) (dis : Disjoint Q (positiveOwners d))
    (tax : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.StarTax.Budget Y) : ∃ T : Orientation A.labels,ThreeCaps K T := by
  obtain ⟨T,pos,budget⟩ := tax
  let L := leftSet K
  let R := rightSet K
  have facesL : L⊆A.labels.1 := by
    intro f m;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m;exact actual_owner K i
  have facesR : R⊆A.labels.1 := by
    intro f m;obtain ⟨i,_,ht⟩ := Finset.mem_biUnion.mp m;obtain ⟨j,sm,rfl⟩ := Finset.mem_image.mp ht
    exact actual_shell K i j (Finset.mem_range.mp sm)
  have faces := Finset.union_subset facesL facesR
  have isOwner (i : Slot) : K.o i∈positiveOwners d :=
    (rim17 A hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (own K.action i))
  have ok : onBlock A.labels.1 Q⊆A.labels.1 \ (L∪R) := by
    intro f hf;obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_sdiff.mpr ⟨mem,?_⟩
    intro inG
    rcases Finset.mem_union.mp inG with l|rr
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
      exact Finset.disjoint_left.mp dis (sub ((in_left K i i).mpr (Or.inl rfl))) (isOwner i)
    · obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp rr
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.disjoint_left.mp dis (sub ((in_run K i i j).mpr rfl)) (isOwner i)
  have okL : onBlock A.labels.1 Q⊆A.labels.1 \ L := by
    intro f hf;obtain ⟨mem,neg⟩ := Finset.mem_sdiff.mp (ok hf)
    exact Finset.mem_sdiff.mpr ⟨mem,fun h => neg (Finset.mem_union_left _ h)⟩
  have N : A.labels.1.card=39 := by have H := A.incidences.face_count;omega
  have counts := sums K (fun _ => (1:ℕ))
  have leftN : L.card=17 := by simpa [L] using counts.1
  have rightN : R.card=9 := by simpa [R,total_token K] using counts.2
  have NL : (A.labels.1 \ L).card=22 := by rw [Finset.card_sdiff_of_subset facesL,N,leftN]
  have NB : (A.labels.1 \ (L∪R)).card=13 := by
    rw [Finset.card_sdiff_of_subset faces,N,Finset.card_union_of_disjoint (disjoint_groups K),leftN,rightN]
  have capL := budget _ okL (Finset.sdiff_subset)
  have capB := budget _ ok (Finset.sdiff_subset)
  rw [NL] at capL
  rw [NB] at capB
  have St := whole_strip K T
  have polys := original_owner K T
  have rows := sums K (raw T d)
  have sumL := Finset.sum_sdiff (f:=raw T d) facesL
  have sumB := Finset.sum_sdiff (f:=raw T d) faces
  change (∑ f∈A.labels.1 \ L,raw T d f)+(∑ f∈L,raw T d f)=_ at sumL
  rw [Finset.sum_union (disjoint_groups K)] at sumB
  have ol : (∑ f∈L,raw T d f)=ownersArea K T := rows.1
  have sr : (∑ f∈R,raw T d f)=shellsArea K T := rows.2
  have nn (f : Finset (Fin n)) (hf : f∈A.labels.1) : 0≤raw T d f := by
    rw [raw,dite_eq_left hf];exact div_nonneg (pos ⟨f,hf⟩).le (by norm_num)
  have tail := Finset.sum_nonneg (s:=A.labels.1 \ (L∪R)) (fun f hf => nn f (Finset.mem_sdiff.mp hf).1)
  have facesNN : 0≤∑ f∈R,raw T d f := Finset.sum_nonneg (fun f h => nn f (facesR h))
  refine ⟨T,⟨_,NB,ok,Finset.sdiff_subset,by linarith only [St,polys,ol,sr,sumB]⟩,
    ⟨by linarith only [tail,St,polys,ol,sr,sumB],sr ▸ facesNN⟩,original_owner_cap K hn ⟨T,pos,budget⟩,?_,?_⟩
  · norm_num at capB;linarith only [capB,St,polys,ol,sr,sumB]
  · norm_num at capL;linarith only [capL,St,polys,ol,sumL]

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
