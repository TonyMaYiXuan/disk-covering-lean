module

public import DiskCovering.N29.Lower.B16.DeepFiveTax

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea B17.K10.Classification.SeventeenTen
open scoped Classical BigOperators
noncomputable section
variable {n:ℕ} {r:ℝ} {d:Fin n→Point} {m:Fin n→Rim} {D:PhysicalDiagram d m r} {Q:Finset (Fin n)} {x y:Fin n}

theorem central (P:ShellPatch (positiveOwners d) Q D.labels.1) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels Q) (deep:x∈B15.Classification.FifteenOuter.deep D Q)
    (deg:(neighbors D.labels.1 x).card=4) (other:y∈B15.Classification.FifteenOuter.deep D Q) (adj:y∈neighbors D.labels.1 x) :
    Loss D (onBlock D.labels.1 Q) (149/100):=by
  have no:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  obtain ⟨J⟩:=DiskCovering.N29.Lower.Classification.FourLink.ordered D no deg
  obtain ⟨S⟩:=paired_star M A deep
  have image:Finset.univ.image J.label=neighbors D.labels.1 x:=by
    apply Finset.eq_of_subset_of_card_le
    · rintro z m;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp m;exact J.adjacent j
    · simp [Finset.card_image_of_injective _ J.label.injective,deg]
  obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (image.symm ▸ adj)
  let i:=j-1
  have prev:i+1=j:=by simp [i]
  have diff:i≠j:=by exact ((by decide:∀ a:Fin 4,a-1≠a) j)
  have yx:y≠x:=fun h=>not_self _ x (h ▸ adj)
  let F:=onBlock D.labels.1 Q
  have inside:StarSet D x⊆F:=by
    intro f mem;obtain ⟨valid,member⟩:=Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨valid,B.incident_in A deep valid member⟩
  have across (t:Fin 4) (hit:y∈DiskCovering.N29.Lower.Classification.FourLink.faceAt J t): adjacentRow J S t∈F:=by
    let z:=starAt (D:=D) J t
    have ym:y∈S.opposite z:=S.shared z (Finset.mem_erase.mpr ⟨yx,hit⟩)
    exact Finset.mem_filter.mpr ⟨S.actual z,B.incident_in A other (S.actual z) ym⟩
  have at1:=across i (by simp [DiskCovering.N29.Lower.Classification.FourLink.faceAt,prev,eq])
  have at2:=across j (by simp [DiskCovering.N29.Lower.Classification.FourLink.faceAt,eq])
  let p:Finset (Fin 4):={i,j}
  have seen:StarSet D x∪p.image (adjacentRow J S)⊆F:=by apply Finset.union_subset inside;simpa only [p,Finset.image_insert,Finset.image_singleton,Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro at1 at2
  intro T pos
  have h:=original_subset S M T pos no deg J p F (Finset.filter_subset _ _) seen
  have card:p.card=2:=Finset.card_pair diff
  rw [card] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
  norm_num [faceCap]; linarith
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four
