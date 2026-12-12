module

public import DiskCovering.N29.Lower.B16.Leaf.ClusterFaces
public import DiskCovering.N29.Lower.B16.Leaf.ShortExit
meta import DiskCovering.N29.Lower.B16.Leaf.ClusterFaces
meta import DiskCovering.N29.Lower.B16.Leaf.ShortExit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalAngles
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open B15.Classification.AnnularPrice.Cluster (outerFace charged)
open Residual.Bridge.Receiver.BridgeLeaf (sideFaces)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1} {x y : Fin n}

theorem split_remaining (E : SmallFan D Q hb P x y) (C : Clusters E) (h : Finset (Fin n)→ℝ) :
    (∑ f∈remains D x,h f)=(∑ f∈originalCore P,h f)+(∑ j,h (outerFace P j))+(∑ j∈Finset.univ\sites E,h (ordinary E j)) := by
  rw [C.division,restHull,Finset.sum_union C.plain,Finset.sum_union C.central_shell,shellRows,outerRows,Finset.sum_image C.distinct.injOn,Finset.sum_image (rim_index E).injOn]

theorem rim_corner (E : SmallFan D Q hb P x y) (j : Slot) :
    innerAngle d (ordinary E j)=corner d (ordinary E j) (E.original.w j) := by
  let o:=ownerAt D hb;let w:=E.original.w j
  have own (k:Slot) : o k∈positiveOwners d := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ k)
  have one : ordinary E j\positiveOwners d={w} := by
    ext s;change (s∈({w,o j,o (j+1)}:Finset (Fin n))\positiveOwners d)↔s∈({w}:Finset (Fin n))
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl,away⟩
      · rfl
      · exact (away (own j)).elim
      · exact (away (own (j+1))).elim
    · rintro rfl;exact ⟨Or.inl rfl,E.original.inner j⟩
  rw [innerAngle,one,Finset.sum_singleton]

private theorem rim_angles (M : CappedMinimum 29 n r d) (E : SmallFan D Q hb P x y) (j : Slot) :
    ownerAngle d (ordinary E j)=Real.pi-innerAngle d (ordinary E j) := by
  have h:=DiskCovering.N29.Lower.Classification.OriginalAngles.face D M (E.original.actual j)
  have both : innerAngle d (ordinary E j)+ownerAngle d (ordinary E j)=Real.pi := by
    rw [innerAngle,ownerAngle,←Finset.sum_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter];exact h
  linarith only [both]

theorem removed_owner (M : CappedMinimum 29 n r d) (E : SmallFan D Q hb P x y) (G : Ledger E)
    (xo : x∉positiveOwners d) (yo : y∉positiveOwners d) (xy : x≠y) :
    (∑ f∈D.labels.1.filter (fun f=>x∈f),ownerAngle d f)=(E.width.val:ℝ)*Real.pi-parentAngle E := by
  let A:=heads E;let B:=tail E;let o:=ownerAt D hb
  have own (j:Slot) : o j∈positiveOwners d := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ j)
  have ao : A∈positiveOwners d := own _;have bo : B∈positiveOwners d := own _
  have ab : A≠B := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((by native_decide : ∀ (i:Slot) (v:Fin 6),2≤v.val → i≠finish i v) _ _ (by rcases E.small with h|h <;> omega))
  let L:Finset (Fin n):={x,y,A};let R:Finset (Fin n):={x,y,B};let S:=sideFaces D.labels.1 (positiveOwners d) x
  have subset (a : Fin n) (aO : a∈positiveOwners d) : ownerAngle d {x,y,a}=corner d {x,y,a} a := by
    have eq : ({x,y,a}:Finset (Fin n))∩positiveOwners d={a} := by ext j;simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton];grind
    rw [ownerAngle,eq,Finset.sum_singleton]
  have absent (a) : ({x,y,a}:Finset (Fin n))∉S := fun h=>yo ((Finset.mem_filter.mp h).2.2 (Finset.mem_erase.mpr ⟨xy.symm,by simp⟩))
  have lr : L≠R := by intro eq;have h : A∈R := eq ▸ (by simp [L]);simp only [R,Finset.mem_insert,Finset.mem_singleton] at h;grind
  have ex:=(E.star A ao B bo ab G.endpoints.1 G.endpoints.2).1
  have lR : L∉insert R S := by simp [lr,absent A,L]
  rw [ex,Finset.sum_insert lR,Finset.sum_insert (absent B),subset A ao,subset B bo]
  let g:=DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.row D hb x
  have physical (j:Slot) (m:j∈sites E) : ordinary E j=g j := by
    have w:=(E.apex j).mpr m
    unfold ordinary rimTriple
    rw [w];ext u;simp [g,DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf.row,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner,or_comm,or_left_comm]
  have one (j:Slot) (m:j∈sites E) : ownerAngle d (g j)=Real.pi-corner d (g j) x := by
    have h:=rim_angles M E j;rw [rim_corner E j,physical j m,(E.apex j).mpr m] at h;exact h
  have star:=sides E xo
  have faces : (sites E).image g=S := star.1
  rw [←faces,Finset.sum_image star.2.injOn,Finset.sum_congr rfl one,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have sz : (sites E).card=E.width.val := by
    have count:=congrArg Finset.card star.1
    rw [Finset.card_image_of_injective _ star.2,E.side_count] at count;exact count
  rw [sz]
  have t:=G.angles;change (∑ j∈sites E,corner d (g j) x)=parentAngle E+corner d L A+corner d R B at t
  linarith only [t]

theorem compressed_angles (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q) (hn : n=29)
    (shape : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.Attached D Q x y) (E : SmallFan D Q hb P x y) (G : Ledger E) (C : Clusters E) :
    (∑ j∈Finset.univ\sites E,innerAngle d (ordinary E j))+parentAngle E-(∑ j,ownerAngle d (outerFace P j))=2*Real.pi := by
  have out:=(Finset.mem_sdiff.mp (shape.1.symm ▸ Finset.mem_singleton_self x : x∈Residual.Bridge.Receiver.BridgeLeaf.rest (positiveOwners d) Q)).2
  have xo : x∉positiveOwners d := fun h=>out (Finset.mem_union_right _ h)
  have yo : y∉positiveOwners d := Finset.disjoint_left.mp A.nonowners shape.2.1
  have xy : x≠y := fun eq=>out (Finset.mem_union_left _ (eq.symm ▸ shape.2.1))
  have star:=removed_owner M E G xo yo xy
  have core (f) (m:f∈originalCore P) : ownerAngle d f=0 := by
    have dis:Disjoint f (positiveOwners d) := Finset.disjoint_left.mpr (fun j hj=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp m).2 hj))
    simp [ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp dis]
  have zero:=Finset.sum_congr rfl core
  have rest:=split_remaining E C (ownerAngle d)
  rw [zero,Finset.sum_const_zero,zero_add] at rest
  simp only [rim_angles M E,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at rest
  have rem:=Finset.sum_filter_add_sum_filter_not D.labels.1 (fun f=>x∈f) (ownerAngle d)
  change (∑ f∈D.labels.1.filter (fun f=>x∈f),ownerAngle d f)+(∑ f∈remains D x,ownerAngle d f)=∑ f∈D.labels.1,ownerAngle d f at rem
  have count:=D.incidences.face_count;change D.labels.1.card+(positiveOwners d).card+2=2*n at count
  have fc : D.labels.1.card=40 := by omega
  have cc:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d));rw [hb,Finset.card_univ,Fintype.card_fin] at cc
  have inc : (Finset.univ\positiveOwners d).card=13 := by omega
  have all:=owner_total (D:=D) M;rw [fc,inc] at all;norm_num at all
  have sc:=congrArg Finset.card (sides E xo).1;rw [Finset.card_image_of_injective _ (sides E xo).2,E.side_count] at sc
  have nc:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (sites E));rw [sc,Finset.card_univ,Fintype.card_fin] at nc
  have real' : (((Finset.univ\sites E).card:ℝ)+E.width.val)*Real.pi=16*Real.pi := by rw [show ((Finset.univ\sites E).card:ℝ)+E.width.val=16 by exact_mod_cast nc]
  linarith only [real',all,rem,rest,star]
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
