module

public import DiskCovering.N23.Lower.Classification.B15PeeledFans
public import DiskCovering.N23.Lower.Classification.R1RepeatedNormal

@[expose] public section

/-! In the genuine single-cap B15 collar, an interior fan owner is not
any rim supporter. The proof uses the complete original noncap fan-edge
indexing and the impossibility of adjacent zero fans. Consequently a cap
base in a fan of length at least two has at most one supporting owner
among its three original disks. All fifteen original arcs are retained.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem support_as_positive_fan_first (hq : D.outsideCentral.card=0)
    (j : Fin D.centralBoundary.size) :
    ∃ i : Fin D.centralBoundary.size,0<D.fanLength i ∧
      D.fanOwner hq i 0=D.supportOwner j := by
  let k:=finRotate D.centralBoundary.size j
  have hp : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary k=j :=
    (finRotate D.centralBoundary.size).symm_apply_apply j
  by_cases hk : D.fanLength k=0
  · have hn:=D.no_adjacent_zero_fans hq k hk
    have hs:=(D.fan_zero_iff_support_repeat hq k).1 hk
    rw [hp] at hs
    refine ⟨finRotate D.centralBoundary.size k,Nat.pos_of_ne_zero hn,?_⟩
    rw [D.fanOwner_first,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply]
    exact hs.symm
  · exact ⟨k,Nat.pos_of_ne_zero hk,by rw [D.fanOwner_first,hp]⟩

namespace B15Ear
section
variable {D} (P : D.B15Ear)
include P

theorem support_equal_after_positive_fans (hq : D.outsideCentral.card=0)
    (i j : Fin D.centralBoundary.size)
    (hi : 0<D.fanLength (finRotate D.centralBoundary.size i))
    (hj : 0<D.fanLength (finRotate D.centralBoundary.size j))
    (he : D.supportOwner i=D.supportOwner j) : i=j := by
  let ni:=finRotate D.centralBoundary.size i
  let nj:=finRotate D.centralBoundary.size j
  let ki : Fin (D.fanLength ni):=⟨0,hi⟩
  let kj : Fin (D.fanLength nj):=⟨0,hj⟩
  have hk0 : ki.castSucc=0:=Fin.ext rfl
  have hl0 : kj.castSucc=0:=Fin.ext rfl
  have horiginal : D.fanOwner hq ni ki.castSucc=D.fanOwner hq nj kj.castSucc := by
    rw [hk0,hl0,D.fanOwner_first,D.fanOwner_first]
    simpa only [ni,nj,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply] using he
  have hpeeled : P.fanPosition hq ⟨ni,ki⟩=P.fanPosition hq ⟨nj,kj⟩ := by
    apply P.owner_injective
    change P.owner (P.fanOwner hq ni ki.castSucc)=P.owner (P.fanOwner hq nj kj.castSucc)
    rw [P.fanOwner_label,P.fanOwner_label,horiginal]
  have h:=congrArg Sigma.fst (P.fanPosition_injective hq hpeeled)
  exact (finRotate D.centralBoundary.size).injective h

theorem support_collision_zero (hq : D.outsideCentral.card=0)
    {i j : Fin D.centralBoundary.size} (hne : i≠j)
    (he : D.supportOwner i=D.supportOwner j) :
    (D.fanLength (finRotate D.centralBoundary.size i)=0 ∧
      j=finRotate D.centralBoundary.size i) ∨
    (D.fanLength (finRotate D.centralBoundary.size j)=0 ∧
      i=finRotate D.centralBoundary.size j) := by
  by_cases hi : D.fanLength (finRotate D.centralBoundary.size i)=0
  · exact Or.inl ⟨hi,DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.repeated_support_next_of_zero D hq hne he hi⟩
  · have hj : D.fanLength (finRotate D.centralBoundary.size j)=0 := by
      by_contra hj
      exact hne (P.support_equal_after_positive_fans hq i j
        (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj) he)
    exact Or.inr ⟨hj,DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.repeated_support_next_of_zero D hq hne.symm he.symm hj⟩

/-- No other fan may start at an original strict interior fan position. -/
theorem interior_fan_owner_not_support (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1))
    (hk0 : 0<k.val) (hk1 : k.val<D.fanLength i)
    (j : Fin D.centralBoundary.size) : D.fanOwner hq i k≠D.supportOwner j := by
  intro he
  obtain ⟨n,hn,hfirst⟩:=D.support_as_positive_fan_first hq j
  let ki : Fin (D.fanLength i):=⟨k.val,hk1⟩
  let kn : Fin (D.fanLength n):=⟨0,hn⟩
  have hik : ki.castSucc=k:=Fin.ext rfl
  have hnk : kn.castSucc=0:=Fin.ext rfl
  have hp : P.fanPosition hq ⟨i,ki⟩=P.fanPosition hq ⟨n,kn⟩ := by
    apply P.owner_injective
    change P.owner (P.fanOwner hq i ki.castSucc)=P.owner (P.fanOwner hq n kn.castSucc)
    rw [P.fanOwner_label,P.fanOwner_label,hik,hnk,hfirst,he]
  have hv:=congrArg (fun p : Σ i : Fin D.centralBoundary.size,Fin (D.fanLength i)=>p.2.val)
    (P.fanPosition_injective hq hp)
  change k.val=0 at hv
  omega

theorem tip_not_support (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : D.supportOwner i≠P.index 1 := by
  intro he
  have hn:=P.fan_owner_not_tip hq i (Fin.last (D.fanLength i))
  rw [D.fanOwner_last,he] at hn
  exact hn rfl

theorem base_original_endpoints (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (hbase : P.fanOwner hq i k.castSucc=0) :
    D.fanOwner hq i k.castSucc=P.index 0 ∧ D.fanOwner hq i k.succ=P.index 2 := by
  have hn:=P.fanOwner_next hq i k
  rw [hbase] at hn
  have hn' : P.fanOwner hq i k.succ=1:=hn
  constructor
  · rw [P.original_fanOwner,hbase]
    rfl
  · rw [P.original_fanOwner,hn']
    rfl

/-- At least one cap-base endpoint lies strictly inside its true fan. -/
theorem base_one_endpoint_not_support (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (hbase : P.fanOwner hq i k.castSucc=0) (hlarge : 2≤D.fanLength i) :
    (∀ j : Fin D.centralBoundary.size,D.supportOwner j≠P.index 0) ∨
    (∀ j : Fin D.centralBoundary.size,D.supportOwner j≠P.index 2) := by
  have hb:=P.base_original_endpoints hq i k hbase
  by_cases hk : k.val=0
  · right
    intro j he
    have h0 : 0<k.succ.val:=by simp only [Fin.val_succ];omega
    have h1 : k.succ.val<D.fanLength i:=by simp only [Fin.val_succ];omega
    apply P.interior_fan_owner_not_support hq i k.succ h0 h1 j
    exact hb.2.trans he.symm
  · left
    intro j he
    apply P.interior_fan_owner_not_support hq i k.castSucc (Nat.pos_of_ne_zero hk) k.isLt j
    exact hb.1.trans he.symm

def capOwners : Finset (Fin D.B):={P.index 0,P.index 1,P.index 2}

theorem capOwners_card : P.capOwners.card=3 := by
  simp [capOwners,P.index_injective.ne (by decide : (0 : Fin 15)≠1),
    P.index_injective.ne (by decide : (0 : Fin 15)≠2),
    P.index_injective.ne (by decide : (1 : Fin 15)≠2)]

theorem capOwners_indices : P.capOwners=D.outerIndices P.cap := by
  ext o
  rw [D.mem_outerIndices,P.cap_vertices]
  simp only [capOwners,original,Finset.mem_insert,Finset.mem_singleton,
    D.owner_injective.eq_iff]

theorem capOwners_window : P.capOwners=DiskCovering.N23.Lower.Classification.B15ShortEars.window (P.index 0) := by
  have h0:=P.index_next 0
  have h1:=P.index_next 1
  change P.index 1=finRotate D.B (P.index 0) at h0
  change P.index 2=finRotate D.B (P.index 1) at h1
  simp only [capOwners,DiskCovering.N23.Lower.Classification.B15ShortEars.window,h0,h1]

theorem capOwners_arc : (∑ o∈P.capOwners,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<1/6 := by
  have hi : P.index 0∈D.shortEarStarts := by
    apply (D.mem_shortEarStarts _).2
    exact ⟨P.cap,P.cap_outer,P.capOwners_indices.symm.trans P.capOwners_window⟩
  rw [P.capOwners_window]
  exact D.short_ear_block_short P.boundary hi

/-- This statement applies to the actual selected-charge owner set as
well as the complete rim support set. Membership means original labels. -/
theorem cap_selected_card_le_one (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (hbase : P.fanOwner hq i k.castSucc=0) (hlarge : 2≤D.fanLength i)
    (T : Finset (Fin D.B)) (hT : ∀ o∈T,∃ j,D.supportOwner j=o) :
    (T∩P.capOwners).card≤1 := by
  rcases P.base_one_endpoint_not_support hq i k hbase hlarge with hleft | hright
  · have hsub : T∩P.capOwners⊆{P.index 2} := by
      intro o ho
      obtain ⟨j,hj⟩:=hT o (Finset.mem_inter.mp ho).1
      have hk:=(Finset.mem_inter.mp ho).2
      rcases (show o=P.index 0 ∨ o=P.index 1 ∨ o=P.index 2 by
        simpa only [capOwners,Finset.mem_insert,Finset.mem_singleton] using hk) with h0 | h1 | h2
      · exact (hleft j (hj.trans h0)).elim
      · exact (P.tip_not_support hq j (hj.trans h1)).elim
      · exact Finset.mem_singleton.mpr h2
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  · have hsub : T∩P.capOwners⊆{P.index 0} := by
      intro o ho
      obtain ⟨j,hj⟩:=hT o (Finset.mem_inter.mp ho).1
      have hk:=(Finset.mem_inter.mp ho).2
      rcases (show o=P.index 0 ∨ o=P.index 1 ∨ o=P.index 2 by
        simpa only [capOwners,Finset.mem_insert,Finset.mem_singleton] using hk) with h0 | h1 | h2
      · exact Finset.mem_singleton.mpr h0
      · exact (P.tip_not_support hq j (hj.trans h1)).elim
      · exact (hright j (hj.trans h2)).elim
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

end
end B15Ear

namespace OriginEarStar
variable (S : OriginStar D)

theorem normalPair_of_collision_b15_ear (P : D.B15Ear) (hz : ShellNeighbors D S)
    (hq : D.outsideCentral.card=0) (f g : NormalFace D S) (hne : f≠g)
    (he : chargeOwner D S hz (.inl f)=chargeOwner D S hz (.inl g)) :
    ∃ R : NormalPair D S,(R.left=f ∧ R.right=g) ∨ (R.left=g ∧ R.right=f) := by
  have hidx : normalIndex D S f.val f.property≠normalIndex D S g.val g.property := by
    intro hi
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    exact (normalIndex_face D S f.val f.property).symm.trans
      ((congrArg D.centralBoundary.insideFace hi).trans (normalIndex_face D S g.val g.property))
  rcases P.support_collision_zero hq hidx he with h | h
  · exact ⟨⟨f,g,h.2,he⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨g,f,h.2,he.symm⟩,Or.inr ⟨rfl,rfl⟩⟩

end OriginEarStar

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
