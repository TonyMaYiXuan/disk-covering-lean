module

public import DiskCovering.N23.Lower.Classification.R1RepeatedNormal
public import DiskCovering.N23.Lower.Classification.B14PeeledFans

@[expose] public section

/-! Repeated supports are adjacent also when B14 has an outer cap.
Only the noncap fan-edge indexing is peeled.  The physical labels and all
fourteen original circle-owner arcs remain unchanged. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

theorem peeled_support_equal_after_positive_fans (E : D.B14Ear)
    (hq : D.outsideCentral.card=0) (i j : Fin D.centralBoundary.size)
    (hi : 0<D.fanLength (finRotate D.centralBoundary.size i))
    (hj : 0<D.fanLength (finRotate D.centralBoundary.size j))
    (he : D.supportOwner i=D.supportOwner j) : i=j := by
  let ni:=finRotate D.centralBoundary.size i
  let nj:=finRotate D.centralBoundary.size j
  let ki : Fin (D.fanLength ni):=⟨0,hi⟩
  let kj : Fin (D.fanLength nj):=⟨0,hj⟩
  have hk0 : ki.castSucc=0 := Fin.ext rfl
  have hl0 : kj.castSucc=0 := Fin.ext rfl
  have horiginal : D.fanOwner hq ni ki.castSucc=D.fanOwner hq nj kj.castSucc := by
    rw [hk0,hl0,D.fanOwner_first,D.fanOwner_first]
    simpa only [ni,nj,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply] using he
  have hpeeled : E.fanPosition hq ⟨ni,ki⟩=E.fanPosition hq ⟨nj,kj⟩ := by
    apply E.owner_injective
    change E.owner (E.fanOwner hq ni ki.castSucc)=E.owner (E.fanOwner hq nj kj.castSucc)
    rw [E.fanOwner_label,E.fanOwner_label,horiginal]
  have h:=congrArg Sigma.fst (E.fanPosition_injective hq hpeeled)
  exact (finRotate D.centralBoundary.size).injective h

theorem b14_support_equal_after_positive_fans (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (i j : Fin D.centralBoundary.size)
    (hi : 0<D.fanLength (finRotate D.centralBoundary.size i))
    (hj : 0<D.fanLength (finRotate D.centralBoundary.size j))
    (he : D.supportOwner i=D.supportOwner j) : i=j := by
  by_cases hc : D.capCount=0
  · exact support_equal_after_positive_fans D hq hc i j hi hj he
  · obtain ⟨E⟩:=D.b14_ear_exists hB (Nat.pos_of_ne_zero hc)
    exact peeled_support_equal_after_positive_fans D E hq i j hi hj he

/-- An actual repeated owner supports precisely the two sides of one
zero fan. No capCount assumption is retained. -/
theorem support_collision_zero_b14 (hB : D.B=14) (hq : D.outsideCentral.card=0)
    {i j : Fin D.centralBoundary.size} (hne : i≠j)
    (he : D.supportOwner i=D.supportOwner j) :
    (D.fanLength (finRotate D.centralBoundary.size i)=0 ∧ j=finRotate D.centralBoundary.size i) ∨
    (D.fanLength (finRotate D.centralBoundary.size j)=0 ∧ i=finRotate D.centralBoundary.size j) := by
  by_cases hi : D.fanLength (finRotate D.centralBoundary.size i)=0
  · exact Or.inl ⟨hi,repeated_support_next_of_zero D hq hne he hi⟩
  · have hj : D.fanLength (finRotate D.centralBoundary.size j)=0 := by
      by_contra hj
      exact hne (b14_support_equal_after_positive_fans D hB hq i j
        (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj) he)
    exact Or.inr ⟨hj,repeated_support_next_of_zero D hq hne.symm he.symm hj⟩

theorem selected_collision_zero_b14 (hz : ShellNeighbors D S)
    (hB : D.B=14) (hq : D.outsideCentral.card=0) {c d : Charge D S}
    (hne : c≠d) (he : chargeOwner D S hz c=chargeOwner D S hz d) :
    (D.fanLength (finRotate D.centralBoundary.size (chargeEdge D S hz c))=0 ∧
      chargeEdge D S hz d=finRotate D.centralBoundary.size (chargeEdge D S hz c)) ∨
    (D.fanLength (finRotate D.centralBoundary.size (chargeEdge D S hz d))=0 ∧
      chargeEdge D S hz c=finRotate D.centralBoundary.size (chargeEdge D S hz d)) :=
  support_collision_zero_b14 D hB hq
    (fun h=>hne (chargeEdge_injective D S hz h)) he

/-- The original two normal faces, with their true order and true owner,
form a merged NN path whether the outside cap count is zero or one. -/
theorem normalPair_of_collision_b14 (hz : ShellNeighbors D S)
    (hB : D.B=14) (hq : D.outsideCentral.card=0)
    (f g : NormalFace D S) (hne : f≠g)
    (he : chargeOwner D S hz (.inl f)=chargeOwner D S hz (.inl g)) :
    ∃ P : NormalPair D S,
      (P.left=f ∧ P.right=g) ∨ (P.left=g ∧ P.right=f) := by
  have hn : (Sum.inl f : Charge D S)≠Sum.inl g := by
    intro hh
    exact hne (Sum.inl.inj hh)
  rcases selected_collision_zero_b14 D S hz hB hq hn he with h | h
  · have ha : normalIndex D S g.val g.property=
        finRotate D.centralBoundary.size (normalIndex D S f.val f.property) := h.2
    let P : NormalPair D S:=⟨f,g,ha,he⟩
    exact ⟨P,Or.inl ⟨rfl,rfl⟩⟩
  · have ha : normalIndex D S f.val f.property=
        finRotate D.centralBoundary.size (normalIndex D S g.val g.property) := h.2
    let P : NormalPair D S:=⟨g,f,ha,he.symm⟩
    exact ⟨P,Or.inr ⟨rfl,rfl⟩⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
