module

public import DiskCovering.N29.Lower.B16.DeepFourEdge
public import DiskCovering.N29.Lower.B16.Block
meta import DiskCovering.N29.Lower.B16.DeepFourEdge

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B17.K10.Classification.SeventeenTen DiskCovering.N29.Lower.Classification.OwnerAnnulus
open scoped Classical BigOperators
noncomputable section
variable {n k:ℕ} [NeZero k] {r:ℝ} {d:Fin n→Point} {mark:Fin n→Rim} {D:PhysicalDiagram d mark r}
variable {Q:Finset (Fin n)} {x:Fin n} {v o:Fin k→Fin n}

private def embeds (k:ℕ) [NeZero k] : Prop:=∃ t:Fin 4→Fin k,Function.Injective t ∧
  ∀ i:Fin 4,t (i+1)=t i+1 ∨ t i=t (i+1)+1
private instance (k:ℕ) [NeZero k]:Decidable (embeds k):=by unfold embeds;infer_instance
private theorem cycle_sizes : ¬embeds 10 ∧ ¬embeds 11 ∧ ¬embeds 12:=by native_decide

/-- A true four-star has a link side strictly inside a ten-, eleven- or twelve-site simple shell. -/
theorem nonrim (P:ShellPatch (positiveOwners d) Q D.labels.1) (size:P.size=10∨P.size=11∨P.size=12)
    (J:DiskCovering.N29.Lower.Classification.FourLink.Ordered D.labels.1 x) : ∃ i:Fin 4,({J.label i,J.label (i+1)}:Finset (Fin n))∉cyclicEdges P.vertices := by
  by_contra! all
  have sites (i:Fin 4):∃ j:Fin P.size,P.vertices j=J.label i:=by
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (all i)
    have mem:J.label i∈({P.vertices j,P.vertices (finRotate P.size j)}:Finset (Fin n)):=eq.symm ▸ Finset.mem_insert_self _ _
    rcases (show J.label i=P.vertices j ∨ J.label i=P.vertices (finRotate P.size j) by simpa using mem) with h|h
    · exact ⟨_,h.symm⟩
    · exact ⟨_,h.symm⟩
  choose t identify using sites
  let : NeZero P.size:=⟨by have:=P.size_ge;omega⟩
  have bad:embeds P.size:=by
    refine ⟨t,fun a b h=>J.label.injective (by rw [←identify,←identify,h]),?_⟩
    intro i;obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (all i)
    have image:({t i,t (i+1)}:Finset (Fin P.size))={j,finRotate P.size j}:=by
      apply Finset.image_injective P.vertices.injective
      simpa [identify] using eq.symm
    have fm : t i∈({j,finRotate P.size j}:Finset (Fin P.size)) := by rw [←image]; simp
    have sm : t (i+1)∈({j,finRotate P.size j}:Finset (Fin P.size)) := by rw [←image]; simp
    have first : t i=j∨t i=finRotate P.size j := by simpa only [Finset.mem_insert,Finset.mem_singleton] using fm
    have second : t (i+1)=j∨t (i+1)=finRotate P.size j := by simpa only [Finset.mem_insert,Finset.mem_singleton] using sm
    have distinct:t i≠t (i+1):=by
      intro h;exact ((by native_decide:∀ i:Fin 4,i≠i+1) i) (J.label.injective (by rw [←identify,←identify,h]))
    rw [finRotate_apply] at first second
    rcases first with e|e <;> rcases second with h|h
    · exact (distinct (e.trans h.symm)).elim
    · exact Or.inl (h.trans (congrArg (·+1) e.symm))
    · exact Or.inr (e.trans (congrArg (·+1) h.symm))
    · exact (distinct (e.trans h.symm)).elim
  rcases size with a|a|a
  · exact cycle_sizes.1 (by simpa only [a] using bad)
  · exact cycle_sizes.2.1 (by simpa only [a] using bad)
  · exact cycle_sizes.2.2 (by simpa only [a] using bad)

theorem internal_opposite (P:ShellPatch (positiveOwners d) Q D.labels.1) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (A:Autonomous d mark r D.labels Q) (deep:x∈B15.Classification.FifteenOuter.deep D Q) (J:DiskCovering.N29.Lower.Classification.FourLink.Ordered D.labels.1 x)
    (S:PairedStar D x) {i:Fin 4} (interior:({J.label i,J.label (i+1)}:Finset (Fin n))∉cyclicEdges P.vertices) :
    adjacentRow J S i∈onBlock D.labels.1 Q := by
  let f:=DiskCovering.N29.Lower.Classification.FourLink.faceAt J i;let g:=adjacentRow J S i
  let e:Finset (Fin n):={J.label i,J.label (i+1)}
  have fActual:f∈D.labels.1:=J.face i
  have inside:f⊆Q:=B.incident_in A deep fActual (by simp [f,DiskCovering.N29.Lower.Classification.FourLink.faceAt])
  have pair:e⊆f:=by simp [e,f,DiskCovering.N29.Lower.Classification.FourLink.faceAt]
  have diff:J.label i≠J.label (i+1):=J.label.injective.ne ((by native_decide:∀ i:Fin 4,i≠i+1) i)
  have xy (t:Fin 4):J.label t≠x:=fun h=>not_self _ x (h ▸ J.adjacent t)
  have fromStar : e⊆(starAt (D:=D) J i).val.erase x := by
    intro t ht
    refine Finset.mem_erase.mpr ⟨?_,pair ht⟩
    rcases Finset.mem_insert.mp ht with rfl|h
    · exact xy i
    · obtain rfl := Finset.mem_singleton.mp h
      exact xy (i+1)
  have sg : e⊆g := fromStar.trans (S.shared _)
  have fg : f≠g := by
    intro h
    apply S.outside (starAt (D:=D) J i)
    change x∈g
    rw [←h]
    simp [f,DiskCovering.N29.Lower.Classification.FourLink.faceAt]
  have edge:e∈onBlock (diskEdges D.labels.1) Q:=Finset.mem_filter.mpr
    ⟨mem_neighbors.mp (adjacent_of_face fActual diff (pair (by simp [e])) (pair (by simp [e]))),pair.trans inside⟩
  have two:=P.incidence e edge
  rw [ite_eq_right interior] at two
  let all:=D.labels.1.filter (fun h=>e⊆h)
  have fm:f∈all:=Finset.mem_filter.mpr ⟨fActual,pair⟩
  have gm:g∈all:=Finset.mem_filter.mpr ⟨S.actual _,sg⟩
  have counts:all.card≤2:=by
    have eq : all=D.labels.1.filter (fun t=>J.label i∈t ∧ J.label (i+1)∈t) := by
      ext t
      simp only [all,e,Finset.mem_filter,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    rw [eq];exact pair_at_most_two D diff
  have eq : (onBlock D.labels.1 Q).filter (fun t=>e⊆t)=all:=by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    exact counts.trans_eq two.symm
  exact (Finset.mem_filter.mp (eq.symm ▸ gm)).1

def band (D:PhysicalDiagram d mark r) (Q:Finset (Fin n)) (v o:Fin k→Fin n) :=
  onBlock D.labels.1 Q∪Finset.univ.image (shellSide v o)

omit [NeZero k] in
theorem lies_in_band (A:Autonomous d mark r D.labels Q) (R:Full D Q v o) {t:Finset (Fin n)}
    (seen:t∈D.labels.1) {a b:Fin n} (aq:a∈Q) (bq:b∈Q) (diff:a≠b) (am:a∈t) (bm:b∈t) : t∈band D Q v o:=by
  rw [R.fill] at seen;rcases Finset.mem_union.mp seen with valid|rim
  · exact valid
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp rim
  have owner (j:Index d) : D.owner j∈positiveOwners d:=D.listed.2.1 ▸ Finset.mem_image_of_mem D.owner (Finset.mem_univ j)
  have av (j:Index d):a≠D.owner j:=fun eq=>Finset.disjoint_left.mp A.nonowners aq (eq.symm ▸ owner j)
  have bv (j:Index d):b≠D.owner j:=fun eq=>Finset.disjoint_left.mp A.nonowners bq (eq.symm ▸ owner j)
  simp [side,av,bv] at am bm;exact (diff (am.trans bm.symm)).elim
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four
