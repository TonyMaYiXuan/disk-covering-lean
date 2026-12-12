module

public import DiskCovering.N29.Lower.Residual.Twelve.Exterior
public import DiskCovering.N29.Lower.B17.Bridge.FaceMap
public import DiskCovering.N29.Lower.B17.ThreeEarsExit
public import DiskCovering.N29.Lower.B17.ThreeChord
public import DiskCovering.N29.Lower.B15.ClusterEdges
meta import DiskCovering.N29.Lower.B17.Bridge.FaceMap
meta import DiskCovering.N29.Lower.B17.ThreeEarsExit

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
open Bridge.Receiver.BridgeLeaf (Slot ownerAt rim17 supportTri)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Classification.FifteenOuter B15.Classification.FifteenOuter B17.K11.Classification.SeventeenEleven.Ear B17.Bridge.Classification.SeventeenBridgeCorner
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

/-- Every one of the 26 outer triangles is an original, named face. The thirteen other
triangles are precisely those whose three sites lie in the autonomous block. -/
structure Exterior (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) where
  actual : B17.K11.Classification.SeventeenEleven.Ear.Many.Packet D hb
  ears : (origins D hb).card=1 ∨ (origins D hb).card=2
  separated : ∀ i∈origins D hb,tip i∉origins D hb ∧ ∀ j,P.supporter j≠ownerAt D hb (tip i)
  shell : ∀ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),actual.w i∈Finset.univ.image P.vertices
  core : (onBlock D.labels.1 Q).card=13
  sso : Finset.univ.image (supportTri P)=row D 1
  soo : (B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)).image (B17.K11.Classification.SeventeenEleven.Ear.Many.face actual)=row D 2
  ooo : (origins D hb).image (triangle D hb)=owners D
  complete : ∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨
    (∃ j,f=supportTri P j) ∨ (∃ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),f=B17.K11.Classification.SeventeenEleven.Ear.Many.face actual i) ∨
      ∃ i∈origins D hb,f=triangle D hb i

private theorem center_row (full : Q=Finset.univ \ positiveOwners d) :
    row D 0=onBlock D.labels.1 Q := by
  ext f
  simp only [row,onBlock,Finset.mem_filter,Finset.card_eq_zero]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro empty j hj
    rw [full];refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro ow
    exact Finset.notMem_empty j (empty ▸ Finset.mem_inter.mpr ⟨hj,ow⟩)
  · intro sub;apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v vm
    obtain ⟨fv,ov⟩ := Finset.mem_inter.mp vm
    exact (Finset.mem_sdiff.mp (full ▸ sub fv)).2 ov

private theorem nine_frame : B15.Classification.AnnularPrice.Cluster.Frame 9 := by
  unfold B15.Classification.AnnularPrice.Cluster.Frame Function.Injective
  native_decide

theorem original (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29)
    (hs : P.size=9) (full : Q=Finset.univ \ positiveOwners d) (exist : ∃ f∈D.labels.1,f⊆positiveOwners d) :
    Nonempty (Exterior D Q hb P) := by
  let S := origins D hb
  let O := positiveOwners d
  let F := D.labels.1
  have short : B17.K10.Classification.SeventeenTen.BridgeEars.short D hb := fun i j adj =>
    B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le adj
  obtain ⟨ordinary,separate⟩ := enumerate D hb P A short
  obtain ⟨E⟩ := B17.K11.Classification.SeventeenEleven.Ear.Many.packet D hb ordinary
  have count := outer_count D hb P A short
  have complement := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
  have size : Q.card=12 := by rw [full];simp only [Finset.card_univ,Fintype.card_fin] at complement;omega
  have cf := P.face_count
  have cen : (onBlock D.labels.1 Q).card=13 := by omega
  have f39 := D.incidences.face_count
  change F.card+(positiveOwners d).card+2=2*n at f39
  have class0 := center_row (D:=D) full
  have all_sets : (row D 0∪row D 1)∪outerRows D=F := by
    ext f
    simp only [row,outerRows,F,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ((⟨m,_⟩|⟨m,_⟩)|⟨m,_⟩) <;> exact m
    · intro m
      let k := (f∩positiveOwners d).card
      rcases (show k=0 ∨ k=1 ∨ 1<k by omega) with zero|one|big
      · exact Or.inl (Or.inl ⟨m,zero⟩)
      · exact Or.inl (Or.inr ⟨m,one⟩)
      · exact Or.inr ⟨m,big⟩
  have dis01 : Disjoint (row D 0) (row D 1) := by
    refine Finset.disjoint_left.mpr (fun f x y => ?_)
    have a := (Finset.mem_filter.mp x).2;have b := (Finset.mem_filter.mp y).2;omega
  have dis2 : Disjoint (row D 0∪row D 1) (outerRows D) := by
    refine Finset.disjoint_left.mpr (fun f u h => ?_)
    have b := (Finset.mem_filter.mp h).2
    rcases Finset.mem_union.mp u with u|u <;> have a := (Finset.mem_filter.mp u).2 <;> omega
  have equation := congrArg Finset.card all_sets
  rw [Finset.card_union_of_disjoint dis2,Finset.card_union_of_disjoint dis01,count,class0,cen] at equation
  have size1 : (row D 1).card=9 := by omega
  have single : Finset.univ.image (supportTri P)=row D 1 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · rintro f fmem;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp fmem
      exact B15.Classification.AnnularPrice.Cluster.row_one P A i
    · have inj := B15.Classification.AnnularPrice.Cluster.outer_injective P A (hs.symm ▸ nine_frame)
      rw [Finset.card_image_of_injective _ (show Function.Injective (supportTri P) from inj),Finset.card_univ,
        Fintype.card_fin,hs,size1]
  have two := all_faces D hb E ordinary count
  have oneOrTwo : S.card=1 ∨ S.card=2 := by
    have le := B17.Classification.SeventeenThreeEars.at_most_two D hb M coarse cap hn.le
    obtain ⟨f,hf,sf⟩ := exist
    have own : f∈owners D := Finset.mem_filter.mpr ⟨hf,sf⟩
    rw [ordinary] at own
    obtain ⟨i,ii,_⟩ := Finset.mem_image.mp own
    have above : 0 < (origins D hb).card := Finset.card_pos.mpr ⟨i,ii⟩
    dsimp only [S];omega
  have shell (i : Slot) (kept : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S) : E.w i∈Finset.univ.image P.vertices := by
    rw [P.vertex_set]
    let o := ownerAt D hb
    have own : o i∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have no := E.non i kept
    have present : E.w i∈Q := full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no⟩
    apply Finset.mem_filter.mpr
    refine ⟨present,o i,own,mem_neighbors.mp (adjacent_of_face (E.actual i kept) (fun eq => no (eq.symm ▸ own))
      (by simp) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem o (Finset.mem_insert_self _ _))))⟩
  refine ⟨⟨E,oneOrTwo,separate,shell,cen,single,two,ordinary.symm,?_⟩⟩
  intro f
  constructor
  · intro real
    have split := Finset.mem_union.mp (all_sets.symm ▸ (show f∈F from real))
    rcases split with c|o
    · rcases Finset.mem_union.mp c with zero|one
      · exact Or.inl (class0 ▸ zero)
      · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp (single.symm ▸ one);exact Or.inr (Or.inl ⟨j,eq.symm⟩)
    · have gt := (Finset.mem_filter.mp o).2
      by_cases yes : (f∩positiveOwners d).card=2
      · have m : f∈row D 2 := Finset.mem_filter.mpr ⟨real,yes⟩
        rw [←two] at m
        obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp m
        exact Or.inr (Or.inr (Or.inl ⟨j,hj,eq.symm⟩))
      · have top := (D.incidences.faces _ real).1
        have lim := Finset.card_le_card (show f∩positiveOwners d⊆f from Finset.inter_subset_left)
        have all : f∩positiveOwners d=f := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have m : f∈owners D := Finset.mem_filter.mpr ⟨real,Finset.inter_eq_left.mp all⟩
        rw [ordinary] at m
        obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp m
        exact Or.inr (Or.inr (Or.inr ⟨j,hj,eq.symm⟩))
  · rintro (c|⟨j,rfl⟩|⟨j,k,rfl⟩|⟨j,m,rfl⟩)
    · exact (Finset.mem_filter.mp c).1
    · exact P.outside j
    · exact E.actual j k
    · exact (Finset.mem_filter.mp m).2

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
