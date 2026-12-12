module

public import DiskCovering.N29.Lower.Classification.ShellPatchIncidence
public import DiskCovering.N29.Lower.B15.Degree
public import DiskCovering.N29.Lower.B18.TwoFans

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def rest (O Q : Finset (Fin n)) := Finset.univ \ (Q∪O)
def sideFaces (F : FaceSet n) (O : Finset (Fin n)) (x : Fin n) :=
  F.filter (fun f => x∈f ∧ f.erase x⊆O)

theorem unique_attachment (A : Autonomous d mark r D.labels Q) {x : Fin n}
    (hx : x∈rest (positiveOwners d) Q) : (Q.filter (fun i => i∈neighbors D.labels.1 x)).card≤1 := by
  obtain ⟨ε,_,_,hρ,e,C,v,ha,hF,_,_,_,hQ⟩ := A.samples 1 zero_lt_one
  have xQ : x∉Q := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)
  have xO : x∉positiveOwners d := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ h)
  have src : x∈interiorSites e \ originalBlock v :=
    Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr (by simpa [ha.boundary_labels] using xO),hQ.symm ▸ xQ⟩
  have h := B15.Classification.FifteenDegree.unique_neighbor v src
  rw [hQ,←normalized_edges C ha.normalized (by linarith : r+2*ε < 1/2),hF] at h
  simpa only [mem_neighbors] using h

theorem sole_site (A : Autonomous d mark r D.labels Q) (hn : n=29) (hb : (positiveOwners d).card=17)
    (hq : Q.card=11) : ∃ x,rest (positiveOwners d) Q={x} := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Q∪positiveOwners d))
  rw [Finset.card_union_of_disjoint A.nonowners,hq,hb,Finset.card_univ,Fintype.card_fin] at h
  exact Finset.card_eq_one.mp (show (rest (positiveOwners d) Q).card=1 by dsimp [rest]; omega)

theorem site_cases (x : Fin n) (alone : rest (positiveOwners d) Q={x}) (j : Fin n) :
    j∈Q ∨ j∈positiveOwners d ∨ j=x := by
  by_cases q : j∈Q
  · exact Or.inl q
  by_cases o : j∈positiveOwners d
  · exact Or.inr (Or.inl o)
  have h : j∈rest (positiveOwners d) Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [q,o]⟩
  exact Or.inr (Or.inr (Finset.mem_singleton.mp (alone ▸ h)))

/-- The unique outside nonowner has at least three original owner
neighbors and is the third label of at least two actual SOO faces.
This uses no assumption about owner chords or exterior ears. -/
theorem three_owners_two_sides (A : Autonomous d mark r D.labels Q) {x : Fin n}
    (alone : rest (positiveOwners d) Q={x}) :
    3≤((positiveOwners d).filter (fun j => j∈neighbors D.labels.1 x)).card ∧
    2≤(sideFaces D.labels.1 (positiveOwners d) x).card := by
  let O := positiveOwners d
  let N := neighbors D.labels.1 x
  let B := Q.filter (fun i => i∈N)
  let J := O.filter (fun i => i∈N)
  let X := D.labels.1.filter (fun f => x∈f)
  let S := sideFaces D.labels.1 O x
  have xr : x∈rest O Q := alone.symm ▸ Finset.mem_singleton_self x
  have xO : x∉O := fun h => (Finset.mem_sdiff.mp xr).2 (Finset.mem_union_right _ h)
  have one : B.card≤1 := unique_attachment A xr
  obtain ⟨four,fc⟩ := original_degree D xO
  have cover : N ⊆ B∪J := by
    intro j hj
    rcases site_cases x alone j with h|h|rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hj⟩)
    · exact (not_self _ _ hj).elim
  have nc := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  change 4≤N.card at four
  have total : 4≤X.card := fc.symm ▸ four
  have bad : X\S ⊆ B.biUnion (fun j => D.labels.1.filter (fun f => x∈f ∧ j∈f)) := by
    intro f hf
    obtain ⟨xf,hS⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨realF,xf⟩ := Finset.mem_filter.mp xf
    have fail : ¬ f.erase x⊆O := fun sub => hS (Finset.mem_filter.mpr ⟨realF,xf,sub⟩)
    obtain ⟨j,hj,no⟩ := Finset.not_subset.mp fail
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    have jq := (site_cases x alone j).resolve_right (fun H => H.elim no ne)
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨jq,adjacent_of_face realF ne.symm xf mem⟩,
      Finset.mem_filter.mpr ⟨realF,xf,mem⟩⟩
  have cnt : (X\S).card≤B.card*2 := (Finset.card_le_card bad).trans
    (Finset.card_biUnion_le_card_mul B _ 2 (fun j hj => pair_at_most_two D
      (fun eq => not_self _ _ (eq.symm ▸ (Finset.mem_filter.mp hj).2))))
  have sub : S⊆X := fun f h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩
  have rest' := Finset.card_sdiff_add_card_eq_card sub
  change 3≤J.card ∧ 2≤S.card
  constructor <;> omega

theorem rim_limited (D : PhysicalDiagram d mark r) :
    (rimEdges D.labels.2).card≤(positiveOwners d).card := by
  have h₁ : (rimEdges D.labels.2).card≤D.labels.2.card := Finset.card_image_le
  have h₂ : D.labels.2.card≤(positiveOwners d).card := by
    rw [←D.listed.2.2]
    exact Finset.card_image_le.trans (by simp)
  exact h₁.trans h₂

private theorem incident_rim (D : PhysicalDiagram d mark r) (high : 2≤(positiveOwners d).card) {e : Finset (Fin n)}
    (he : e∈rimEdges D.labels.2) : (D.labels.1.filter (fun f => e⊆f)).card≤1 := by
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp he
  by_cases nonempty : (D.labels.1.filter (fun f => e⊆f)).Nonempty
  · obtain ⟨f,hf⟩ := nonempty
    obtain ⟨hf,sub⟩ := Finset.mem_filter.mp hf
    have ec : e.card=2 := by
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (D.listed.2.2.symm ▸ hi)
      have ne : j≠cycleNext j := by
          intro h
          have v := congrArg Fin.val h
          change j.val=(j.val+1)%(positiveOwners d).card at v
          by_cases hl : j.val+1 < (positiveOwners d).card
          · rw [Nat.mod_eq_of_lt hl] at v; omega
          · have hl' : j.val+1=(positiveOwners d).card := by have := j.isLt; omega
            rw [hl',Nat.mod_self] at v; omega
      rw [←eq,←hj]; simp [D.listed.1.ne ne]
    have inc := D.incidences.recurs.edge_incidence hf sub ec
    change _=(if e∈rimEdges D.labels.2 then 1 else 2) at inc
    rw [inc,ite_eq_left he]
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

theorem only_shell_support (D : PhysicalDiagram d mark r)
    (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    {a b : Fin n} (ne : a≠b) (aq : a∈Q) (bq : b∈Q) {f : Finset (Fin n)}
    (hf : f∈D.labels.1) (af : a∈f) (bf : b∈f) (outside : ¬ f⊆Q) :
    ∃ j : Fin P.size,f={P.vertices j,P.vertices (finRotate P.size j),P.supporter j} :=
  Classification.ShellPatch.only_exterior D P A.nonowners ne aq bq hf af bf outside

/-- If one nonowner remains outside Q, isolating it would require two more
true faces than the central disk, its outer supports and the rim can supply. -/
theorem general_parent_budget (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) 
    (budget : (D.labels.1.filter (fun f => 1<(f∩positiveOwners d).card)).card≤(positiveOwners d).card)
    {x : Fin n} (alone : rest (positiveOwners d) Q={x}) :
    ∃ y∈Q,(Q.filter (fun j => j∈neighbors D.labels.1 x))={y} := by
  let O := positiveOwners d
  let N := neighbors D.labels.1 x
  let B := Q.filter (fun j => j∈N)
  let C := onBlock D.labels.1 Q
  let support := fun j : Fin P.size =>
    ({P.vertices j,P.vertices (finRotate P.size j),P.supporter j}:Finset (Fin n))
  let V := Finset.univ.image support
  let Z := D.labels.1.filter (fun f => 1<(f∩O).card)
  have restX : x∈rest O Q := alone.symm ▸ Finset.mem_singleton_self _
  have xO : x∉O := fun h => (Finset.mem_sdiff.mp restX).2 (Finset.mem_union_right _ h)
  have top : B.card≤1 := unique_attachment A restX
  have pos : 0<B.card := by
    by_contra! zero
    have empty : B=∅ := Finset.card_eq_zero.mp (by omega)
    have cover : D.labels.1⊆C∪V∪Z := by
      intro f hf
      by_cases inQ : f⊆Q
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf,inQ⟩))
      by_cases two : 1<(f∩O).card
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf,two⟩)
      · have size := (D.incidences.faces _ hf).1
        have diff : (f\O).card+(f∩O).card=f.card := Finset.card_sdiff_add_card_inter f O
        obtain ⟨a,ha,b,hb',ab⟩ := Finset.one_lt_card.mp (by omega : 1<(f\O).card)
        obtain ⟨af,an⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨bf,bn⟩ := Finset.mem_sdiff.mp hb'
        have aq : a∈Q ∨ a=x := (site_cases x alone a).imp_right (fun h => h.resolve_left an)
        have bq : b∈Q ∨ b=x := (site_cases x alone b).imp_right (fun h => h.resolve_left bn)
        have isolated (j) (jq : j∈Q) (jn : j∈N) : False := by
          have mem : j∈B := Finset.mem_filter.mpr ⟨jq,jn⟩
          rw [empty] at mem
          exact Finset.notMem_empty _ mem
        rcases aq with aq | rfl <;> rcases bq with bq | rfl
        · obtain ⟨j,hit⟩ := only_shell_support D A P ab aq bq hf af bf inQ
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hit.symm⟩))
        · exact (isolated a aq (adjacent_of_face hf ab.symm bf af)).elim
        · exact (isolated b bq (adjacent_of_face hf ab af bf)).elim
        · exact (ab rfl).elim
    have c₁ := Finset.card_le_card cover
    have c₂ := Finset.card_union_le C V
    have c₃ := Finset.card_union_le (C∪V) Z
    have c₄ := P.face_count
    change C.card+P.size+2=2*Q.card at c₄
    have c₅ : V.card≤P.size := Finset.card_image_le.trans (by simp)
    have c₆ : Z.card≤(positiveOwners d).card := budget
    have F := D.incidences.face_count
    have counts := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Q∪positiveOwners d))
    change (rest (positiveOwners d) Q).card+(Q∪positiveOwners d).card=_ at counts
    rw [alone,Finset.card_union_of_disjoint A.nonowners,Finset.card_singleton,Finset.card_univ,Fintype.card_fin] at counts
    omega
  have one : B.card=1 := by omega
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp one
  exact ⟨y,(Finset.mem_filter.mp (hy.symm ▸ Finset.mem_singleton_self y : y∈B)).1,hy⟩

theorem general_parent (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) 
    (high : 2≤(positiveOwners d).card)
    (noChord : ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2)
    {x : Fin n} (alone : rest (positiveOwners d) Q={x}) :
    ∃ y∈Q,(Q.filter (fun j => j∈neighbors D.labels.1 x))={y} := by
  apply general_parent_budget A P _ alone
  let O := positiveOwners d
  let R := rimEdges D.labels.2
  let sides := fun e : Finset (Fin n) => D.labels.1.filter (fun f => e⊆f)
  have sub : D.labels.1.filter (fun f => 1<(f∩O).card)⊆R.biUnion sides := by
    intro f h
    obtain ⟨hf,two⟩ := Finset.mem_filter.mp h
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp two
    obtain ⟨af,ao⟩ := Finset.mem_inter.mp ha
    obtain ⟨bf,bo⟩ := Finset.mem_inter.mp hb
    let e := ({a,b}:Finset (Fin n))
    have sub : e⊆f := by simp [e,Finset.insert_subset_iff,af,bf]
    have edge : e∈diskEdges D.labels.1 :=
      Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_powersetCard.mpr ⟨sub,by simp [e,ab]⟩⟩
    have owners : e ⊆ O := by
      simpa only [e, Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ao bo
    exact Finset.mem_biUnion.mpr ⟨e,noChord e edge owners,Finset.mem_filter.mpr ⟨hf,sub⟩⟩
  have top := Finset.card_biUnion_le_card_mul R sides 1 (fun e he => incident_rim D high he)
  exact (Finset.card_le_card sub).trans (by simpa only [mul_one] using top.trans (by simpa [R] using rim_limited D))

theorem parent_under_no_chords (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (_hs : P.size=9)
    (_hn : n=29) (hb : (positiveOwners d).card=17) (_hq : Q.card=11)
    (noChord : ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2)
    {x : Fin n} (alone : rest (positiveOwners d) Q={x}) :
    ∃ y∈Q,(Q.filter (fun j => j∈neighbors D.labels.1 x))={y} :=
  general_parent A P (by omega) noChord alone

/-- The two faces of the bridge and all other leaf-star faces use the
same actual center X. The number of SOO leaf faces is exactly its
original degree minus two, and its parent is an actual shell site. -/
theorem parent_faces (A : Autonomous d mark r D.labels Q) {x y : Fin n}
    (alone : rest (positiveOwners d) Q={x})
    (parent : Q.filter (fun j => j∈neighbors D.labels.1 x)={y}) :
    y∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) ∧
    (sideFaces D.labels.1 (positiveOwners d) x).card+2=(neighbors D.labels.1 x).card ∧
    ∃ a∈positiveOwners d,∃ b∈positiveOwners d,a≠b ∧
      ({x,y,a}:Finset (Fin n))∈D.labels.1 ∧ ({x,y,b}:Finset (Fin n))∈D.labels.1 := by
  let O := positiveOwners d
  have hx : x∈rest O Q := alone.symm ▸ Finset.mem_singleton_self x
  have xO : x∉O := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ h)
  have yh : y∈Q.filter (fun j => j∈neighbors D.labels.1 x) := parent.symm ▸ Finset.mem_singleton_self y
  obtain ⟨yQ,yN⟩ := Finset.mem_filter.mp yh
  have xy : x≠y := fun eq => not_self _ _ (eq.symm ▸ yN)
  have yO : y∉O := Finset.disjoint_left.mp A.nonowners yQ
  let e := ({x,y}:Finset (Fin n))
  let F := D.labels.1.filter (fun f => e⊆f)
  let X := D.labels.1.filter (fun f => x∈f)
  let S := sideFaces D.labels.1 O x
  have ec : e.card=2 := by simp [e,xy]
  obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp (mem_neighbors.mp yN)
  have sub := (Finset.mem_powersetCard.mp he).1
  have num := D.incidences.recurs.edge_incidence hf sub ec
  have notR : e∉rimEdges D.labels.2 := by
    intro mem
    obtain ⟨ij,ijR,eq⟩ := Finset.mem_image.mp mem
    obtain ⟨j,_,eq'⟩ := Finset.mem_image.mp (D.listed.2.2.symm ▸ ijR)
    have xo : x∈({D.owner j,D.owner (cycleNext j)}:Finset (Fin n)) := by
      have q : x∈e := by simp [e]
      rw [←eq,←eq'] at q; exact q
    have owns (j) : D.owner j∈O := by
      change D.owner j ∈ positiveOwners d
      rw [←D.listed.2.1]
      exact Finset.mem_image_of_mem D.owner (Finset.mem_univ j)
    rcases Finset.mem_insert.mp xo with h|h
    · exact xO (h.symm ▸ owns j)
    · exact xO ((Finset.mem_singleton.mp h).symm ▸ owns _)
  change F.card=(if e∈rimEdges D.labels.2 then 1 else 2) at num
  rw [ite_eq_right notR] at num
  have owner (f : Finset (Fin n)) (hf : f∈D.labels.1) (xf : x∈f) {j : Fin n}
      (jf : j∈f) (jx : j≠x) (jy : j≠y) : j∈O := by
    rcases site_cases x alone j with jq|jo|eq
    · have mem := Finset.mem_filter.mpr ⟨jq,adjacent_of_face hf jx.symm xf jf⟩
      exact (jy (Finset.mem_singleton.mp (parent ▸ mem))).elim
    · exact jo
    · exact (jx eq).elim
  have one (g) (hg : g∈F) : ∃ a∈O,g={x,y,a} := by
    obtain ⟨realG,ge⟩ := Finset.mem_filter.mp hg
    have two := Finset.card_sdiff_add_card_eq_card ge
    have sz := (D.incidences.faces _ realG).1
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (g\e).card=1 by omega)
    have am : a∈g\e := ha.symm ▸ Finset.mem_singleton_self _
    obtain ⟨af,an⟩ := Finset.mem_sdiff.mp am
    have neq : a≠x ∧ a≠y := by simpa [e] using an
    refine ⟨a,owner g realG (ge (by simp [e])) af neq.1 neq.2,?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,ge (by simp [e] : x∈e),ge (by simp [e] : y∈e),af]
    · rw [sz]
      have xne : x≠a := neq.1.symm
      have yne : y≠a := neq.2.symm
      simp [xy,xne,yne]
  obtain ⟨f,g,fg,Fg⟩ := Finset.card_eq_two.mp num
  have fm : f∈F := Fg.symm ▸ (by simp : f∈({f,g}:Finset (Finset (Fin n))))
  have gm : g∈F := Fg.symm ▸ (by simp : g∈({f,g}:Finset (Finset (Fin n))))
  obtain ⟨a,ao,af⟩ := one f fm
  obtain ⟨b,bo,bf⟩ := one g gm
  have fa := (Finset.mem_filter.mp fm).1
  have gb := (Finset.mem_filter.mp gm).1
  rw [af] at fa
  rw [bf] at gb
  have ab : a≠b := by rintro rfl; exact fg (af.trans bf.symm)
  have yne : y≠a := fun eq => yO (eq.symm ▸ ao)
  have yShell : y ∈ ownerShell Q O (diskEdges D.labels.1) :=
    Finset.mem_filter.mpr ⟨yQ,a,ao,mem_neighbors.mp (adjacent_of_face fa yne (by simp) (by simp))⟩
  have partition : X\F=S := by
    ext f
    simp only [X,F,S,sideFaces,Finset.mem_sdiff,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hf,xf⟩,out⟩
      have yf : y∉f := fun yf => out ⟨hf,by simp [e,Finset.insert_subset_iff,xf,yf]⟩
      refine ⟨hf,xf,?_⟩
      intro j hj
      obtain ⟨ne,jf⟩ := Finset.mem_erase.mp hj
      exact owner f hf xf jf ne (fun eq => yf (eq ▸ jf))
    · rintro ⟨hf,xf,rest'⟩
      refine ⟨⟨hf,xf⟩,?_⟩
      rintro ⟨_,ge⟩
      exact yO (rest' (Finset.mem_erase.mpr ⟨xy.symm,ge (by simp [e])⟩))
  have subF : F⊆X := fun f hf => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2 (by simp [e])⟩
  have total := Finset.card_sdiff_add_card_eq_card subF
  rw [partition,num] at total
  exact ⟨yShell,total.trans (original_degree D xO).2,a,ao,b,bo,ab,fa,gb⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
