module

public import DiskCovering.N29.Lower.B15.Four.WalkRead

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : Fin 10→Fin n} {N : Network D Q v} {T : Routed N}

def sourceDSS (C : Cut T) : FaceSet n:=Finset.univ.biUnion (fun h : Corner N.k=>
  (Finset.range (fanSize C h.val)).image (fun t=>
    let rank:=keptBelow C h.val+t
    let s:=atRank (starts D Q v) C.start
    {v (s rank),v (s (rank+1)),N.w (phase N.k C.perm C.offset h)}))

theorem all_DSS (C : Cut T) : sourceDSS C=(live (starts D Q v)).image (keptFace (starts D Q v) v N.w N.back) := by
  let B:=starts D Q v
  let s:=C.start
  let K:=active B s
  have keep:=reattach B s N.disjointTips C.start_live
  have rankLive (u : reduced B s) : atRank B s u.val∈live B:=by
    rw [(keep.2.2.2.2.1 u).1]
    exact (Finset.mem_filter.mp (K.orderEmbOfFin_mem rfl u)).2
  have bound (h : ℕ) : keptBelow C h≤K.card:=Finset.card_filter_le _ _
  have eq (h : Corner N.k) (rank : reduced B s) (lo : keptBelow C h.val≤rank.val) (hi : rank.val<keptBelow C (h.val+1)) :
      ({v (atRank B s rank.val),v (atRank B s (rank.val+1)),N.w (phase N.k C.perm C.offset h)}:Finset (Fin n))=
      keptFace B v N.w N.back (atRank B s rank.val) := by
    rw [(keep.2.2.2.2.1 rank).2,←source_sector C h rank lo hi]
    rfl
  ext f
  constructor
  · intro fm
    obtain ⟨h,_,fh⟩:=Finset.mem_biUnion.mp fm
    obtain ⟨t,tm,rfl⟩:=Finset.mem_image.mp fh
    have lt:=Finset.mem_range.mp tm
    have total:=cut_sum C h.val
    let q:=keptBelow C h.val+t
    have hi : q<keptBelow C (h.val+1):=by dsimp [q];omega
    let u : reduced B s:=⟨q,hi.trans_le (bound _)⟩
    exact Finset.mem_image.mpr ⟨_,rankLive u,(eq h u (by change _≤keptBelow C h.val+t;omega) hi).symm⟩
  · intro fm
    obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp fm
    let j:=i-s
    have shift : s+j=i:=by dsimp [j];abel
    have jm : j∈K:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,shift.symm ▸ im⟩
    have names : Finset.univ.image (K.orderEmbOfFin rfl) = K :=
      Finset.image_orderEmbOfFin_univ K rfl
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp (names.symm ▸ jm)
    have ue : old B s u=j := hu
    have site : atRank B s u.val=i:=by rw [(keep.2.2.2.2.1 u).1,ue,shift]
    let h : Corner N.k:=⟨cursor T s j.val,C.proper j⟩
    have low : keptBelow C h.val≤u.val:=by
      by_contra! high
      have bad:=(which C u h.val).mp high
      rw [ue] at bad
      exact (lt_irrefl (cursor T s j.val)) bad
    have high : u.val<keptBelow C (h.val+1):=(which C u _).mpr (by rw [ue];exact Nat.lt_succ_self _)
    let t:=u.val-keptBelow C h.val
    have plus : keptBelow C h.val+t=u.val:=by dsimp [t];omega
    have lt : t<fanSize C h.val:=by rw [cut_sum] at high;omega
    exact Finset.mem_biUnion.mpr ⟨h,Finset.mem_univ _,Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr lt,by
      dsimp only;rw [plus,eq h u low high,site]⟩⟩

def sourceSSS (C : Cut T) : FaceSet n:=(marks (starts D Q v) C.start).image (fun p=>
  let i:=atRank (starts D Q v) C.start p
  {v i,v (i+1),v (i+2)})

theorem all_SSS (C : Cut T) :
    sourceSSS C=(starts D Q v).image (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.twoStepFace v):=by
  have base:=(reattach _ C.start N.disjointTips C.start_live).2.2.2.1
  rw [←base,Finset.image_image]
  change (marks _ _).image _=(marks _ _).image _
  congr 1

def sourceSDD (C : Cut T) : FaceSet n:=Finset.univ.image (fun j : Corner N.k=>
  insert (v (atRank (starts D Q v) C.start (keptBelow C (j.val+1)))) ((sideEdge N.k C.perm C.offset j).image N.w))
def sourceDDD (C : Cut T) : FaceSet n:=(sourceTriangles.get N.k).image (fun f=>f.image (N.w ∘ rename C.perm))

theorem all_DDD (C : Cut T) : sourceDDD C=(sourceTriangles.get N.k).image (fun f=>f.image N.w) := by
  calc sourceDDD C=((sourceTriangles.get N.k).image (fun f=>f.image (rename C.perm))).image (fun f=>f.image N.w) := by
         unfold sourceDDD
         simp only [Finset.image_image,Function.comp_def]
       _=_:=by rw [C.symmetry.2]

/-- The original central disk is exactly the four-source labelled filling after
nonnegative contiguous sector sizes and the ordinary ear positions have been recovered. -/
theorem all_faces (C : Cut T) : sourceSSS C ∪ sourceDSS C ∪ sourceSDD C ∪ sourceDDD C=central D Q := by
  rw [all_SSS,all_DSS,show sourceSDD C=_ from all_DDS C,all_DDD]
  exact N.faces

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
