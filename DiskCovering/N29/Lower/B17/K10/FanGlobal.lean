module

public import DiskCovering.N29.Lower.B17.Central.AnnularReadout
public import DiskCovering.N29.Lower.B17.K10.FanStepOriginal

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Central.Classification.SeventeenCentral Bridge.Classification.SeventeenBridgeCorner DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.OriginalArea Fan.B17Unit22.FanLedger
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem columns (C : Central.Classification.SeventeenCentral.Annular.Chart D Q hb cover) (full : Q=Finset.univ\positiveOwners d)
    (A : Autonomous d mark r D.labels Q) (hn : n=29) (short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb) :
    (row D 0).card=12 ∧ (row D 1).card=10 := by
  let O:=positiveOwners d
  have eq : row D 0=onBlock D.labels.1 Q := by
    ext f
    simp only [row,onBlock,Finset.mem_filter]
    constructor
    · rintro ⟨h,z⟩
      have empty : f∩O=∅:=Finset.card_eq_zero.mp z
      refine ⟨h,fun i m=>?_⟩
      rw [full];apply Finset.mem_sdiff.mpr;refine ⟨Finset.mem_univ _,fun oi=>?_⟩
      have both:=Finset.mem_inter.mpr (And.intro m oi);rw [empty] at both;exact Finset.notMem_empty _ both
    · rintro ⟨h,sub⟩
      refine ⟨h,Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)⟩
      intro i m;obtain ⟨fm,oi⟩:=Finset.mem_inter.mp m;exact (Finset.mem_sdiff.mp (full ▸ sub fm)).2 oi
  have inner : (row D 0).card=12:=by
    rw [eq,←Central.Classification.SeventeenCentral.Network.central_image C.labels C.key C.pose C.agrees,Finset.card_image_of_injective _ (Central.Classification.SeventeenCentral.Network.central_injective C.labels C.key C.pose)]
    simp
  have dis : Disjoint (row D 0) (row D 1):=Finset.disjoint_left.mpr (fun _ a b=>by
    have l:=(Finset.mem_filter.mp a).2;have m:=(Finset.mem_filter.mp b).2;omega)
  have count:=inside_count A C.patch hb hn short
  rw [innerRows,Finset.card_union_of_disjoint dis,inner] at count
  exact ⟨inner,by omega⟩

private theorem sso_price (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {f : Finset (Fin n)} (fm : f∈row D 1) :
    area T d f-(eta:ℝ)*ownerAngle d f≤7/8 := by
  obtain ⟨real,one⟩:=Finset.mem_filter.mp fm
  obtain ⟨u,only⟩:=Finset.card_eq_one.mp one
  have um : u∈f:=(Finset.mem_inter.mp (only.symm ▸ Finset.mem_singleton_self _)).1
  have two:=Finset.card_erase_add_one um
  have three:=(D.incidences.faces f real).1
  obtain ⟨i,j,ij,rem⟩:=Finset.card_eq_two.mp (show (f.erase u).card=2 by omega)
  have inR (k) (m : k∈({i,j}:Finset (Fin n))) : k≠u:= (Finset.mem_erase.mp (rem.symm ▸ m)).1
  have ui:= (inR i (by simp)).symm;have uj:=(inR j (by simp)).symm
  have orig : f={u,i,j}:=by rw [←Finset.insert_erase um,rem]
  obtain ⟨R,_,r0,r1,angles,_,fee⟩:=DiskCovering.N29.Lower.Classification.AnnularPrice.original_apex D M cap T pos ui uj ij (orig ▸ real)
  have a : ownerAngle d f=corner d f u:=by
    change (∑ i∈f∩positiveOwners d,corner d f i)=_;rw [only,Finset.sum_singleton]
  rw [a,orig];linarith only [fee,apex_cap ⟨r0,r1⟩ ⟨angles.1.le,angles.2.le⟩]

/-- Whole signed fan budget from the original wedge boundary, all
16 SOO faces (in the single-ear case), ten SSO and twelve central faces. -/
theorem global (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) (hn : n=29)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (full : Q=Finset.univ\positiveOwners d)
    (C : Central.Classification.SeventeenCentral.Annular.Chart D Q hb M.covering) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    (∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),debit D hb C.ears T i)+2*(971/100:ℝ)*Real.pi≤12*(13/10)+10*(7/8) := by
  let S:=origins D hb;let K:=K11.Classification.SeventeenEleven.Ear.Many.kept S;let f:=K11.Classification.SeventeenEleven.Ear.Many.face C.ears;let o:=ownerAt D hb;let w:=fun i=>wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next S i))
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have outer:=outer_count D hb C.patch A short
  have all:=(enumerate D hb C.patch A short).1
  have bij : K.image f=row D 2:=all_faces D hb C.ears all outer
  obtain ⟨zero,one⟩:=columns C full A hn short
  have same (i) (ki : i∈K) : innerAngle d (f i)=corner d (f i) (C.ears.w i) := by
    have owns (v : Slot):o v∈positiveOwners d:=(rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v)
    have id : (f i)\positiveOwners d={C.ears.w i} := by
      ext z
      simp only [f,K11.Classification.SeventeenEleven.Ear.Many.face,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hit|hit,no⟩
        · exact hit
        · obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hit;exact (no (owns v)).elim
      · rintro rfl;exact ⟨Or.inl rfl,C.ears.non i ki⟩
    change (∑ z∈(f i)\positiveOwners d,corner d (f i) z)=_;rw [id,Finset.sum_singleton]
  have degree:=annular_angle D M hn hb outer
  have boundary:=graded_area D hb all T pos
  have inner : (∑ i∈K,corner d (f i) (C.ears.w i))=∑ z∈row D 2,innerAngle d z := by
    rw [←bij,Finset.sum_image (face_injective C.ears)];exact Finset.sum_congr rfl (fun i m=>(same i m).symm)
  have areaId : (∑ i∈K,area T d (f i))=∑ z∈row D 2,area T d z := by rw [←bij,Finset.sum_image (face_injective C.ears)]
  have a0:=Finset.sum_le_sum (s:=row D 0) (fun z m=>absolute_cap T pos M cap (Finset.mem_filter.mp m).1)
  have a1:=Finset.sum_le_sum (s:=row D 1) (fun z m=>sso_price M cap T pos m)
  simp only [Finset.sum_const,nsmul_eq_mul,zero,one,Nat.cast_ofNat,Finset.sum_sub_distrib,←Finset.mul_sum] at a0 a1
  have turn:=mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.clipped_turns D hb M) (by norm_num : (0:ℝ)≤926/100)
  change (∑ i ∈ K, (w i - area T d (f i) - (slope : ℝ) * K11.Classification.SeventeenEleven.Ear.Many.advance D hb i -
    (eta : ℝ) * corner d (f i) (C.ears.w i))) + _ ≤ _
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,areaId,inner]
  change (∑ i∈K,w i)=_ at boundary
  norm_num [slope,eta] at *
  linarith only [turn,a0,a1,boundary,degree]

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
