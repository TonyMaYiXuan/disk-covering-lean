module

public import DiskCovering.N29.Lower.B16.Ear.TenOriginal
public import DiskCovering.N29.Lower.B16.DeepPair
public import DiskCovering.N29.Lower.B16.Sole.RimCounts
public import DiskCovering.N29.Lower.B15.StarPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Ten (deep_pair)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed body demand η)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}

structure Observed (D : PhysicalDiagram d m r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (i : Slot) (R : Compressed D hb i) where
  site : Fin 3→Fin n
  injective : Function.Injective site
  labels : Finset.univ.image site=deep D Q
  core : (onBlock D.labels.1 Q).card=14
  shells : Function.Injective (outerFace P)
  cells : onBlock D.labels.1 Q∪Finset.univ.image (outerFace P)=body D hb i
  quietOwners : 5≤(quiet hb i P).card
  outside_fee : ∀ T : Orientation D.labels,(∀ f,0<tripleArea d (T.val f)) →
    demand R T=(∑ f∈onBlock D.labels.1 Q,area T d f)+∑ j,charged η T (outerFace P j)
  degree : ∀ l,(neighbors D.labels.1 (site l)).card∈Finset.Icc 4 8
  stars : ∀ l,((onBlock D.labels.1 Q).filter (fun f=>site l∈f)).card=(neighbors D.labels.1 (site l)).card ∧
    ∑ f∈(onBlock D.labels.1 Q).filter (fun f=>site l∈f),DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (site l)=2*Real.pi
  pairs : ∀ l k,l≠k → (DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces (onBlock D.labels.1 Q) (site l) (site k)).card=
    if site k∈neighbors D.labels.1 (site l) then 2 else 0
  triangle : ({site 0,site 1,site 2}:Finset (Fin n))∈onBlock D.labels.1 Q ↔
    site 1∈neighbors D.labels.1 (site 0) ∧ site 2∈neighbors D.labels.1 (site 1) ∧ site 0∈neighbors D.labels.1 (site 2)

theorem original (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (q13 : Q.card=13)
    (ten : P.size=10) (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (R : Compressed D hb i) :
    Nonempty (Observed D Q hb P i R) := by
  have sh : ownerShell Q (positiveOwners d) (diskEdges D.labels.1)⊆Q := Finset.filter_subset _ _
  have tally:=Finset.card_sdiff_add_card_eq_card sh
  rw [←P.size_eq] at tally;change (deep D Q).card+P.size=Q.card at tally
  have size : (deep D Q).card=3 := by omega
  let b:=fun l:Fin 3=>(deep D Q).orderEmbOfFin size l
  have ds (l) : b l∈deep D Q := (deep D Q).orderEmbOfFin_mem size l
  have inj : Function.Injective b:=((deep D Q).orderEmbOfFin size).injective
  have labels : Finset.univ.image b=deep D Q:=by dsimp only [b];rw [Finset.image_orderEmbOfFin_univ]
  have core : (onBlock D.labels.1 Q).card=14:=by have:=P.face_count;omega
  have split (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)):=split_body A M hn q13 (Or.inl ten) one R T pos
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  refine ⟨⟨b,inj,labels,core,(split T pos).2.1,(split T pos).2.2.2.1,quiet_count ten,
    fun a pa=>(split a pa).2.2.2.2,fun l=>Finset.mem_Icc.mpr (degrees A M coarse cap hn q13 ten B one R (ds l)),
    fun l=>(B.star _ (ds l)).2,fun l k ne=>deep_pair P (ds l) (ds k) (inj.ne ne),?_⟩⟩
  constructor
  · intro hit
    have f:=(Finset.mem_filter.mp hit).1
    have n01 : b 0≠b 1:=inj.ne (by decide)
    have n12 : b 1≠b 2:=inj.ne (by decide)
    have n20 : b 2≠b 0:=inj.ne (by decide)
    have m0 : b 0∈({b 0,b 1,b 2}:Finset (Fin n)) := Finset.mem_insert_self _ _
    have m1 : b 1∈({b 0,b 1,b 2}:Finset (Fin n)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have m2 : b 2∈({b 0,b 1,b 2}:Finset (Fin n)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact ⟨adjacent_of_face f n01 m0 m1,adjacent_of_face f n12 m1 m2,
      adjacent_of_face f n20 m2 m0⟩
  · rintro ⟨xy,yz,zx⟩
    apply Finset.mem_filter.mpr
    refine ⟨original_three D xy yz zx,?_⟩
    intro y h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact (Finset.mem_sdiff.mp (ds 0)).1
    · exact (Finset.mem_sdiff.mp (ds 1)).1
    · exact (Finset.mem_sdiff.mp (ds 2)).1
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed demand single single_cap η)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

theorem one_edge (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (ten : P.size=10) (H : Observed D Q hb P i R) :
    ∃ j k : Fin 3,j≠k ∧ H.site k∈neighbors D.labels.1 (H.site j) := by
  by_contra! none
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  let C:=onBlock D.labels.1 Q
  let tax:=fun (j:Fin 3) (f:Finset (Fin n))=>if H.site j∈f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (H.site j) else 0
  have cluster (f) (h:f∈C) : area T d f+(∑ j:Fin 3,tax j f)/2≤18733/10000 := by
    let E:=Finset.univ.filter (fun j : Fin 3=>H.site j∈f)
    have hf:=(Finset.mem_filter.mp h).1
    have little : E.card≤1:=Finset.card_le_one.mpr (fun a am b bm=>by
      by_contra ne
      exact none a b ne (adjacent_of_face hf (H.injective.ne ne) (Finset.mem_filter.mp am).2 (Finset.mem_filter.mp bm).2))
    by_cases z : E=∅
    · have ts : ∀ j,tax j f=0 := fun j=>ite_eq_right (fun hit=>by
        have mem : j∈E:=Finset.mem_filter.mpr ⟨Finset.mem_univ j,hit⟩;rw [z] at mem;exact Finset.notMem_empty _ mem)
      simp only [ts,Finset.sum_const_zero,zero_div,add_zero]
      exact (absolute_cap T pos M cap hf).trans (by norm_num)
    · obtain ⟨j,unique⟩:=Finset.card_eq_one.mp (show E.card=1 by have:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z);omega)
      have fmem : H.site j∈f := (Finset.mem_filter.mp (unique.symm ▸ Finset.mem_singleton_self j : j∈E)).2
      have eq : (∑ k:Fin 3,tax k f)=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (H.site j) := by
        rw [Finset.sum_eq_single j]
        · exact ite_eq_left fmem
        · intro k _ ne;apply ite_eq_right;intro hit
          exact ne (Finset.mem_singleton.mp (unique ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ k,hit⟩ : k∈E)))
        · simp
      have v:=corner_area M cap T pos hf fmem
      have slope:=B15.Classification.FifteenStarPrice.all_angles ⟨v.1.1.le,v.1.2.le⟩
      have area:=v.2
      rw [Real.sin_two_mul] at area
      norm_num [B15.Classification.FifteenStarPrice.ceiling] at slope
      rw [eq];nlinarith only [slope,area]
  have total (j:Fin 3) : (∑ f∈C,tax j f)=2*Real.pi := by
    simpa only [tax,←Finset.sum_filter] using (H.stars j).2
  have fee : (∑ f∈C,(∑ j:Fin 3,tax j f)/2)=3*Real.pi := by
    rw [←Finset.sum_div,Finset.sum_comm]
    simp only [total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring
  have charges:=Finset.sum_le_sum cluster
  rw [Finset.sum_add_distrib,fee,Finset.sum_const,nsmul_eq_mul,H.core] at charges
  have outside:=Finset.sum_le_sum (s:=Finset.univ) (fun j (_ : j∈(Finset.univ:Finset (Fin P.size)))=>
    DiskCovering.N29.Lower.Classification.AnnularPrice.one_price T pos M cap (by norm_num [η]) single_cap (P.outside j)
      (show P.supporter j∈outerFace P j by simp [outerFace]) (P.genuine_owner j))
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,ten,Nat.cast_ofNat] at outside
  change (∑ j,charged η T (outerFace P j))≤10*(single:ℝ) at outside
  have split:=H.outside_fee T pos
  change demand R T=(∑ f∈C,area T d f)+∑ j,charged η T (outerFace P j) at split
  have floor:=rim_floor M coarse cap one R T pos
  norm_num [single,DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.unit] at outside floor
  norm_num only [Nat.cast_ofNat] at charges
  linarith only [outside,floor,charges,split,Real.pi_gt_d6]
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten
