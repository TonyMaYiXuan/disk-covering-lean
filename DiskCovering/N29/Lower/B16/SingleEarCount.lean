module

public import DiskCovering.N29.Lower.B16.SingleEarAngles
public import DiskCovering.N29.Lower.B16.SingleEarApexPrice
meta import DiskCovering.N29.Lower.B16.SingleEarAngles
meta import DiskCovering.N29.Lower.B16.SingleEarApexPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalArea
open B15.Classification.AnnularPrice.Cluster (outerFace row_one outer_injective Frame)
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot triangle)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}

private theorem frames {b : ℕ} (h : b=10 ∨ b=11 ∨ b=12) : Frame b := by
  rcases h with rfl|rfl|rfl <;> unfold B15.Classification.AnnularPrice.Cluster.Frame Function.Injective <;> native_decide

theorem shell_count (A : Autonomous d m r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (h : 10≤P.size ∧ P.size≤12) : P.size≤(row D 1).card := by
  have inj:=outer_injective P A (frames (by omega))
  have sub : Finset.univ.image (outerFace P)⊆row D 1 := by
    intro f hf;obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hf;exact row_one P A k
  simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card sub

theorem bridge_count (A : Autonomous d m r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (h : P.size=10 ∨ P.size=11) {x y : Fin n} (leaf : OwnerAnnulus.Sixteen.Cut.Attached D Q x y) : P.size+2≤(row D 1).card := by
  let O:=positiveOwners d;let S:=Finset.univ.image (outerFace P)
  have inj:=outer_injective P A (frames (by omega))
  have count : S.card=P.size := by simp [S,Finset.card_image_of_injective _ inj]
  obtain ⟨one,yQ,_,_,_,_,_,a,ao,b,bo,ab,fa,fb⟩:=leaf
  have outside : x∈Residual.Bridge.Receiver.BridgeLeaf.rest O Q := one.symm ▸ Finset.mem_singleton_self x
  have xO : x∉O := fun z=>(Finset.mem_sdiff.mp outside).2 (Finset.mem_union_right Q z)
  have xQ : x∉Q := fun z=>(Finset.mem_sdiff.mp outside).2 (Finset.mem_union_left O z)
  have yO : y∉O := fun z=>Finset.disjoint_left.mp A.nonowners yQ z
  have part (t : Fin n) (inO : t∈O) : ({x,y,t}:Finset (Fin n))∩O={t} := by
    ext z;simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl,h⟩
      · exact (xO h).elim
      · exact (yO h).elim
      · rfl
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),inO⟩
  have bridge (t : Fin n) (isO : t∈O) (tf : ({x,y,t}:Finset (Fin n))∈D.labels.1) : ({x,y,t}:Finset (Fin n))∈row D 1 :=
    Finset.mem_filter.mpr ⟨tf,(congrArg Finset.card (part t isO)).trans (Finset.card_singleton _)⟩
  have no (k : Fin P.size) : x∉outerFace P k := by
    have iq (s) : P.vertices s∈Q := (Finset.mem_filter.mp (P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ s))).1
    change x∉({P.vertices k,P.vertices (finRotate P.size k),P.supporter k}:Finset (Fin n))
    intro mem;rcases Finset.mem_insert.mp mem with eq|two
    · exact xQ (eq.symm ▸ iq k)
    · rcases Finset.mem_insert.mp two with eq|eq
      · exact xQ (eq.symm ▸ iq _)
      · exact xO ((Finset.mem_singleton.mp eq).symm ▸ P.genuine_owner k)
  have fresh (t) : ({x,y,t}:Finset (Fin n))∉S := by
    intro mem;obtain ⟨k,_,id⟩:=Finset.mem_image.mp mem;exact no k (id.symm ▸ Finset.mem_insert_self x _)
  have different : ({x,y,a}:Finset (Fin n))≠{x,y,b} := by
    intro eq;apply ab
    simpa only [Finset.singleton_inj] using ((part a ao).symm.trans ((congrArg (fun h:Finset (Fin n)=>h∩O) eq).trans (part b bo)))
  have sub : insert ({x,y,a}:Finset (Fin n)) (insert {x,y,b} S)⊆row D 1 := by
    refine Finset.insert_subset_iff.mpr ⟨bridge a ao fa,Finset.insert_subset_iff.mpr ⟨bridge b bo fb,?_⟩⟩
    intro f hf;obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hf;exact row_one P A k
  have c:=Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_insert,not_or] using And.intro different (fresh a)),
    Finset.card_insert_of_notMem (fresh b),count] at c
  omega

theorem inside_bound (M : CappedMinimum 29 n r d) (hn : n=29) (hu : r≤(Root.cap:ℝ))
    (unique : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (R : Compressed D hb i) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (many : 12≤(row D 1).card) :
    (∑ f∈body D hb i,(area T d f-(η:ℝ)*ownerAngle d f))≤12*(single:ℝ)+12*(13/10:ℝ) := by
  let B:=body D hb i;let S:=row D 1;let O:=positiveOwners d
  let bill:=fun f=>area T d f-(η:ℝ)*ownerAngle d f
  have all:=identity M hn unique R T pos 0
  have b24 : B.card=24 := all.1
  have sub : S⊆B := by
    have e3 : ((triangle D hb i)∩O).card=3 := by
      have ef:=Finset.mem_filter.mp (unique.2.1.symm ▸ Finset.mem_singleton_self (triangle D hb i) : triangle D hb i∈B17.K10.Classification.SeventeenTen.BridgeEars.allOwner D)
      rw [Finset.inter_eq_left.mpr ef.2,(D.incidences.faces _ ef.1).1]
    intro f hf
    obtain ⟨face,h1⟩:=Finset.mem_filter.mp hf
    change (f∩O).card=1 at h1
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun e=>by subst f;omega,face⟩,
      fun h=>by have h2:=(Finset.mem_filter.mp h).2;change (f∩O).card=2 at h2;omega⟩
  have ord (f) (mem : f∈S) : bill f≤(single:ℝ) := by
    obtain ⟨face,h⟩:=Finset.mem_filter.mp mem
    obtain ⟨j,jf⟩:=Finset.card_pos.mp (by omega : 0<(f∩positiveOwners d).card)
    exact DiskCovering.N29.Lower.Classification.AnnularPrice.one_price T pos M hu (by norm_num [η]) single_cap face (Finset.mem_inter.mp jf).1 (Finset.mem_inter.mp jf).2
  have others (f) (h : f∈B\S) : bill f≤13/10 := by
    have face:=(Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).2
    have nonneg : 0≤ownerAngle d f := Finset.sum_nonneg (fun j _=>by unfold DiskCovering.N29.Lower.Classification.OriginalAngles.corner;split <;> first | exact (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 | exact le_rfl)
    exact (sub_le_self _ (mul_nonneg (by norm_num [η]) nonneg)).trans (DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap T pos M hu face)
  have a:=Finset.sum_le_sum ord;have b:=Finset.sum_le_sum others
  rw [Finset.sum_const,nsmul_eq_mul] at a b
  have summ:=Finset.sum_sdiff (f:=bill) sub
  have card:=Finset.card_sdiff_add_card_eq_card sub
  have total : ((B\S).card:ℝ)+S.card=24 := by exact_mod_cast card.trans b24
  have lo : (12:ℝ)≤S.card := by exact_mod_cast many
  change (∑ f∈B,bill f)≤_
  norm_num [single] at a ⊢;linarith only [a,b,total,lo,summ]

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
