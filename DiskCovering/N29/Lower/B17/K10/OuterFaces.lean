module

public import DiskCovering.N29.Lower.B17.K10.PairPrice
public import DiskCovering.N29.Lower.B17.Bridge.AnnularAngle

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def innerRows (D : PhysicalDiagram d mark r) := row D 0∪row D 1

theorem PairedStar.inside {x : Fin n} (P : PairedStar D x) :
    StarSet D x ∪ Finset.univ.image P.opposite⊆innerRows D := by
  intro g mem
  have has (f : ↥(StarSet D x)) (fsub : f.val.erase x⊆g) : 2≤(g\positiveOwners d).card := by
    have edge : (f.val.erase x).card=2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp f.property).2,(D.incidences.faces _ (Finset.mem_filter.mp f.property).1).1]
    rw [←edge]
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨fsub hv,fun own => Finset.disjoint_left.mp (P.nonowners f) hv own⟩
  have needed : g∈D.labels.1 ∧ 2≤(g\positiveOwners d).card := by
    rcases Finset.mem_union.mp mem with star|opp
    · exact ⟨(Finset.mem_filter.mp star).1,has ⟨g,star⟩ (Finset.erase_subset _ _)⟩
    · obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp opp
      exact ⟨P.actual f,has f (P.shared f)⟩
  have three := (D.incidences.faces _ needed.1).1
  have rank := Finset.card_sdiff_add_card_inter g (positiveOwners d)
  have kind : (g∩positiveOwners d).card=0 ∨ (g∩positiveOwners d).card=1 := by omega
  rcases kind with h|h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨needed.1,h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨needed.1,h⟩)

theorem inside_count (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=17) (n29 : n=29) (short : BridgeEars.short D hb) : (innerRows D).card=22 := by
  have all := D.incidences.face_count
  change D.labels.1.card+(positiveOwners d).card+2=2*n at all
  have outer := Bridge.Classification.SeventeenBridgeCorner.outer_count D hb P A short
  have count := D.labels.1.card_filter_add_card_filter_not (fun f => 1<(f∩positiveOwners d).card)
  have eq : D.labels.1.filter (fun f => ¬1<(f∩positiveOwners d).card)=innerRows D := by
    ext f
    simp only [innerRows,row,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨inD,low⟩
      have small : (f∩positiveOwners d).card=0 ∨ (f∩positiveOwners d).card=1 := by omega
      exact small.imp (fun h => ⟨inD,h⟩) (fun h => ⟨inD,h⟩)
    · rintro (⟨inD,h⟩|⟨inD,h⟩) <;> exact ⟨inD,by omega⟩
  rw [eq] at count
  change (Bridge.Classification.SeventeenBridgeCorner.outerRows D).card+(innerRows D).card=D.labels.1.card at count
  omega

theorem PairedStar.four_inside {x : Fin n} (P : PairedStar D x)
    (A : Autonomous d mark r D.labels Q) (patch : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=17) (short : BridgeEars.short D hb)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (n29 : n=29) (no : x∉positiveOwners d)
    (degree : (neighbors D.labels.1 x).card=4) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    (∑ f∈innerRows D,area T d f)<13401/500 := by
  let F := innerRows D
  let U := StarSet D x ∪ Finset.univ.image P.opposite
  have sub : U⊆F := P.inside
  have total : F.card=22 := inside_count A patch hb n29 short
  have eight : U.card=8 := by
    dsimp only [U]
    rw [P.card_union,degree]
  have bound : (F\U).card=14 := by have rem := Finset.card_sdiff_add_card_eq_card sub;omega
  have actual {f} (h : f∈F) : f∈D.labels.1 := by
    rcases Finset.mem_union.mp h with a|b
    · exact (Finset.mem_filter.mp a).1
    · exact (Finset.mem_filter.mp b).1
  have upper := Finset.sum_le_sum (s:=F\U) (fun f h => absolute_cap T pos M cap (actual (Finset.mem_sdiff.mp h).1))
  simp only [Finset.sum_const,bound,nsmul_eq_mul] at upper
  have eightPrice := P.four_area M cap no degree T pos
  change (∑ f∈U,area T d f)<_ at eightPrice
  have addition := Finset.sum_sdiff (f:=area T d) sub
  linarith only [eightPrice,addition,upper]

def FourStarFeasibility (D : PhysicalDiagram d mark r) (x y : Fin n) : Prop :=
  ∀ z∈({x,y}:Finset (Fin n)),
    ((neighbors D.labels.1 z).card=4 → ∀ T : Orientation D.labels,(∀ f,0<tripleArea d (T.val f)) →
      (∑ f∈innerRows D,area T d f)<13401/500) ∧
    ((∃ T : Orientation D.labels,(∀ f,0<tripleArea d (T.val f)) ∧
      13401/500≤∑ f∈innerRows D,area T d f) → 5≤(neighbors D.labels.1 z).card)

theorem four_feasibility (A : Autonomous d mark r D.labels Q) (patch : ShellPatch (positiveOwners d) Q D.labels.1)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (n29 : n=29) (hb : (positiveOwners d).card=17)
    (short : BridgeEars.short D hb) {x y : Fin n} (pair : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) :
    FourStarFeasibility D x y := by
  intro z mem
  have deep := pair.symm ▸ mem
  have no := Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  obtain ⟨P⟩ := paired_star M A deep
  have bound := P.four_inside A patch hb short M cap n29 no
  refine ⟨bound,?_⟩
  rintro ⟨T,pos,high⟩
  have degree := (original_degree D no).1
  by_contra! low
  exact (not_lt_of_ge high) (bound (by omega) T pos)

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
