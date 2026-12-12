module

public import DiskCovering.N29.Lower.B17.K10.CompactGeometry
public import DiskCovering.N29.Lower.B18.TwoFans

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)
open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- The original DD edge sees two different true third shell centers.
The virtual chords used to remove outer ears do not occur here. -/
theorem two_seams (P : ShellPatch (positiveOwners d) Q D.labels.1)
    {x y : Fin n} (hxy : x≠y) (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (edge : y∈neighbors D.labels.1 x) :
    let S := shell Q (positiveOwners d) D.labels.1
    let F := onBlock D.labels.1 Q
    (F.filter (fun f => x∈f ∧ y∈f)).card=2 ∧
      ∃ i∈S,∃ j∈S,i≠j ∧ ({x,y,i}:Finset (Fin n))∈F ∧ ({x,y,j}:Finset (Fin n))∈F := by
  let S := shell Q (positiveOwners d) D.labels.1
  let F := onBlock D.labels.1 Q
  let G := F.filter (fun f => x∈f ∧ y∈f)
  let e : Finset (Fin n) := {x,y}
  have xm : x∈Q\S := by rw [deep];simp
  have ym : y∈Q\S := by rw [deep];simp
  have pair_subset (s : Finset (Fin n)) : e⊆s ↔ x∈s ∧ y∈s := by
    simp only [e,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  have eq : e⊆Q := (pair_subset Q).2 ⟨(Finset.mem_sdiff.mp xm).1,(Finset.mem_sdiff.mp ym).1⟩
  have inside := P.incidence e (Finset.mem_filter.mpr ⟨mem_neighbors.mp edge,eq⟩)
  have no : e∉cyclicEdges P.vertices := by
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    have sp (k : Fin P.size) : P.vertices k∈S := by
      change P.vertices k∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
      rw [←P.vertex_set]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hx : x∈({P.vertices j,P.vertices (finRotate P.size j)}:Finset (Fin n)) := hj.symm ▸ (by simp [e])
    rcases Finset.mem_insert.mp hx with m|tail
    · exact (Finset.mem_sdiff.mp xm).2 (m.symm ▸ sp j)
    · exact (Finset.mem_sdiff.mp xm).2 ((Finset.mem_singleton.mp tail).symm ▸ sp _)
  have g2 : G.card=2 := by
    rw [ite_eq_right no] at inside
    simpa only [G,F,pair_subset] using inside
  obtain ⟨f,g,hfg,hG⟩ := Finset.card_eq_two.mp g2
  have third (f) (hf : f∈G) : ∃ i∈S,f={x,y,i} := by
    obtain ⟨hf,hx,hy⟩ := Finset.mem_filter.mp hf
    have h3 := (D.incidences.faces _ (Finset.mem_filter.mp hf).1).1
    have hsub : ({x,y}:Finset (Fin n))⊆f := (pair_subset f).2 ⟨hx,hy⟩
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show (f \ {x,y}).card=1 by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hxy] at h; omega)
    have him : i∈f \ {x,y} := by rw [hi]; simp
    obtain ⟨hif,hine⟩ := Finset.mem_sdiff.mp him
    have hiS : i∈S := by
      by_contra bad
      have hd : i∈Q \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hf).2 hif,bad⟩
      exact hine (deep ▸ hd)
    refine ⟨i,hiS,?_⟩
    ext k
    constructor
    · intro hk
      by_cases hxy' : k∈({x,y}:Finset (Fin n))
      · simpa [Finset.mem_insert,Finset.mem_singleton] using
          (show k=x ∨ k=y ∨ k=i from (Finset.mem_insert.mp hxy').elim Or.inl
            (fun h => Or.inr (Or.inl (Finset.mem_singleton.mp h))))
      · have hki : k∈f \ {x,y} := Finset.mem_sdiff.mpr ⟨hk,hxy'⟩
        have h : k=i := Finset.mem_singleton.mp (hi ▸ hki)
        simp [h]
    · intro hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl <;> assumption
  have fm : f∈G := by rw [hG]; simp
  have gm : g∈G := by rw [hG]; simp
  obtain ⟨i,hi,hf⟩ := third f fm
  obtain ⟨j,hj,hg⟩ := third g gm
  refine ⟨g2,i,hi,j,hj,?_,hf ▸ (Finset.mem_filter.mp fm).1,hg ▸ (Finset.mem_filter.mp gm).1⟩
  rintro rfl;exact hfg (hf.trans hg.symm)

def DeepStars (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x y : Fin n) : Prop :=
  let S := shell Q (positiveOwners d) D.labels.1
  let F := onBlock D.labels.1 Q
  let a := (starOnly F x y).card
  let b := (starOnly F y x).card
  let j := (F.filter (fun f => f⊆S)).card
  F.card=12 ∧ (F.filter (fun f => x∈f ∧ y∈f)).card=2 ∧
  (∃ i∈S,∃ k∈S,i≠k ∧ ({x,y,i}:Finset (Fin n))∈F ∧ ({x,y,k}:Finset (Fin n))∈F) ∧
  2≤a ∧ 2≤b ∧ a+2=(neighbors D.labels.1 x).card ∧ b+2=(neighbors D.labels.1 y).card ∧ a+b+j=10

/-- All twelve real central faces occur exactly once in a DDS seam, one
of the two actual single-deep star sets, or the remaining all-shell set. -/
theorem deep_stars (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (A : Autonomous d mark r D.labels Q) (size : P.size=10) (qsize : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) {x y : Fin n} (xy : x≠y)
    (pair : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) (adj : y∈neighbors D.labels.1 x) : DeepStars D Q x y := by
  let S := shell Q (positiveOwners d) D.labels.1
  let F := onBlock D.labels.1 Q
  have xm : x∈Q \ S := by rw [pair]; simp
  have ym : y∈Q \ S := by rw [pair]; simp
  have e : Q∪positiveOwners d=Finset.univ := by
    rw [full];ext i;simp
  have X := block_degree D A e xm
  have Y := block_degree D A e ym
  have total : F.card=12 := by have h := P.face_count; change F.card+P.size+2=2*Q.card at h;omega
  obtain ⟨dds,labels⟩ := two_seams P xy pair adj
  refine ⟨total,dds,labels,?_⟩
  have eqn : F.filter (fun f => f⊆S)=noDeep F x y := by
    ext f
    simp only [noDeep,Finset.mem_filter]
    constructor
    · rintro ⟨hf,sub⟩
      exact ⟨hf,fun h => (Finset.mem_sdiff.mp xm).2 (sub h),fun h => (Finset.mem_sdiff.mp ym).2 (sub h)⟩
    · rintro ⟨hf,hx,hy⟩
      refine ⟨hf,fun k hk => ?_⟩
      by_contra bad
      have hin : k∈Q \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hf).2 hk,bad⟩
      rw [pair] at hin
      simp only [Finset.mem_insert,Finset.mem_singleton] at hin
      rcases hin with rfl|rfl
      · exact hx hk
      · exact hy hk
  let N := fun i : Fin n => (F.filter (fun f => i∈f)).card
  let K := fun i j : Fin n => (starOnly F i j).card
  have by_x := (F.filter (fun f => x∈f)).card_filter_add_card_filter_not (fun f => y∈f)
  have by_y := (F.filter (fun f => y∈f)).card_filter_add_card_filter_not (fun f => x∈f)
  have by_nx := (F.filter (fun f => x∉f)).card_filter_add_card_filter_not (fun f => y∈f)
  have all := F.card_filter_add_card_filter_not (fun f => x∈f)
  simp only [Finset.filter_filter] at by_x by_y by_nx
  have two : (F.filter (fun f => x∈f ∧ y∈f)).card=2 := dds
  have two' : (F.filter (fun f => y∈f ∧ x∈f)).card=2 := by simpa only [and_comm] using two
  have dx : 2+K x y=N x := by simpa only [two,K,N,starOnly] using by_x
  have dy : 2+K y x=N y := by simpa only [two',K,N,starOnly] using by_y
  have rest : K y x+(noDeep F x y).card=(F.filter (fun f => x∉f)).card := by
    have order : F.filter (fun f => x∉f ∧ y∈f)=starOnly F y x := by
      ext f; simp only [starOnly,Finset.mem_filter]; tauto
    simpa only [order,K,noDeep] using by_nx
  change 2≤K x y ∧ 2≤K y x ∧ K x y+2=_ ∧ K y x+2=_ ∧ K x y+K y x+(F.filter (fun f => f⊆S)).card=10
  rw [eqn]
  change 4≤_ ∧ N x=_ at X
  change 4≤_ ∧ N y=_ at Y
  change N x+_=F.card at all
  omega

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
