module

public import DiskCovering.N29.Lower.B16.SingleEarFaces
meta import DiskCovering.N29.Lower.B16.SingleEarFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot triangle)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}

def body (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16) (i : Slot) :=
  (D.labels.1.erase (triangle D hb i))\row D 2

theorem turn_split (f : Slot→ℝ) (i : Slot) : (∑ k:Fin 15,f (fromSlot i k))+f (i+1)=∑ k,f k := by
  have p : ∀ i:Slot,((List.ofFn (fromSlot i))++[i+1]).Perm (List.finRange 16) := by native_decide
  simpa only [List.map_append,List.map_ofFn,List.sum_append,List.sum_ofFn,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,List.finRange,Function.comp_def,id_eq] using ((p i).map f).sum_eq

theorem area_surgery (_M : CappedMinimum 29 n r d) (unique : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    let z:=fun k:Slot=>scaled d (ownerAt D hb k)
    (∑ j:Fin 15,cross (z (fromSlot i j)) (z (toSlot i j))/2)=
      (∑ f∈D.labels.1,area T d f)-area T d (triangle D hb i) := by
  let o:=ownerAt D hb;let z:=fun k:Slot=>scaled d (o k)
  let old:=fun k:Slot=>cross (z k) (z (k+1))/2
  let new:=fun j:Fin 15=>cross (z (fromSlot i j)) (z (toSlot i j))/2
  let J:=cross (z i) (z (i+2))/2
  have each (j:Fin 15) : new j=old (fromSlot i j)+(if j=0 then J-old i else 0) := by
    by_cases m : j=0
    · subst j;have ends:=(by decide : ∀ k:Slot,fromSlot k 0=k ∧ toSlot k 0=k+2) i
      simp only [new,ends.1,ends.2];change J=old i+(J-old i);ring
    · rw [ite_eq_right m,add_zero];dsimp only [new,old];rw [((layout i).2.2.2 j m).1]
  have walk:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _=>each j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at walk
  have snap:=turn_split old i
  have ne:=(by decide : ∀ k:Slot,k≠k+1 ∧ k≠k+2 ∧ k+1≠k+2) i
  have rim : (o i,o (i+1))∈D.labels.2 := (OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have orig : i∈DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.origins D hb := unique.1.symm ▸ Finset.mem_singleton_self i
  have cut:=B17.Classification.SeventeenEleven.Ear.Compound.rim_area T pos ((OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ne.1) ((OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ne.2.1)
    ((OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ne.2.2) rim (Finset.mem_filter.mp orig).2
  have rev : cross (z (i+2)) (z i)= -cross (z i) (z (i+2)) := by dsimp [cross];ring
  have ef : area T d (triangle D hb i)=old i+old (i+1)-J := by
    change area T d (triangle D hb i)=(cross (z i) (z (i+1))+cross (z (i+1)) (z (i+2))+cross (z (i+2)) (z i))/2 at cut
    rw [rev] at cut;dsimp only [old,J];rw [show i+1+1=i+2 by abel];linarith only [cut]
  have st:=DiskCovering.N29.Lower.Classification.OriginalArea.stokes T d
  let value:=fun e:Fin n×Fin n=>cross (scaled d e.1) (scaled d e.2)/2
  have whole : (∑ j,old j)=∑ e∈D.labels.2,value e := by
    rw [(OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2,Finset.sum_image]
    · rfl
    · intro x _ y _ h
      exact (OwnerAnnulus.Sixteen.Cut.rim16 D hb).1 (congrArg Prod.fst h)
  change (∑ f∈D.labels.1,area T d f)=∑ e∈D.labels.2,value e at st;rw [←whole] at st
  change (∑ j,new j)=_
  linarith only [snap,ef,walk,st]

/-- One and the same competitor provides the fifteen apex angles on the new boundary,
the signed area along it and the total charge on the twenty-four surviving inside faces. -/
theorem identity (M : CappedMinimum 29 n r d) (hn : n=29) (unique : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (R : Compressed D hb i)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (η : ℝ) :
    let z:=fun k:Slot=>scaled d (ownerAt D hb k)
    (body D hb i).card=24 ∧
      (∑ j:Fin 15,(cross (z (fromSlot i j)) (z (toSlot i j))/2-
        (area T d (rimRow D hb i R.w j)+η*innerAngle d (rimRow D hb i R.w j))))+2*η*Real.pi=
      ∑ f∈body D hb i,(area T d f-η*ownerAngle d f) := by
  let F:=D.labels.1;let E:=triangle D hb i;let O:=positiveOwners d
  let S:=row D 2;let B:=body D hb i;let face:=rimRow D hb i R.w
  let z:=fun k:Slot=>scaled d (ownerAt D hb k)
  let flux:=fun j:Fin 15=>cross (z (fromSlot i j)) (z (toSlot i j))/2
  have cap:=D.incidences.face_count;change F.card+O.card+2=2*n at cap
  have o16 : O.card=16 := hb
  have f40 : F.card=40 := by omega
  have cnt:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ O);rw [Finset.card_univ,Fintype.card_fin] at cnt
  have c13 : (Finset.univ\O).card=13 := by omega
  have t14:=DiskCovering.N29.Lower.Classification.OriginalArea.owner_total (D:=D) M
  change (∑ f∈F,ownerAngle d f)=((F.card:ℝ)-2*((Finset.univ\O).card:ℝ))*Real.pi at t14
  rw [f40,c13] at t14
  have orig : i∈DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.origins D hb := unique.1.symm ▸ Finset.mem_singleton_self i
  have ear : E∈F := (Finset.mem_filter.mp orig).2
  have belongs : E∈B17.K10.Classification.SeventeenTen.BridgeEars.allOwner D := unique.2.1.symm ▸ Finset.mem_singleton_self E
  have owns : E⊆O := (Finset.mem_filter.mp belongs).2
  have e3 : (E∩O).card=3 := by rw [Finset.inter_eq_left.mpr owns,(D.incidences.faces _ ear).1]
  have sub : S⊆F.erase E := by
    intro f h;obtain ⟨hf,h2⟩:=Finset.mem_filter.mp h
    exact Finset.mem_erase.mpr ⟨fun e=>by subst f;change (E∩O).card=2 at h2;omega,hf⟩
  have size : S.card=15 := by change (row D 2).card=15;rw [R.source,Finset.card_image_of_injective _ R.distinct];simp
  have remain:=Finset.card_sdiff_add_card_eq_card sub;rw [Finset.card_erase_of_mem ear] at remain
  refine ⟨by change ((F.erase E)\S).card=24;omega,?_⟩
  have split (g : Finset (Fin n)→ℝ) : (∑ f∈B,g f)+(∑ j,g (face j))+g E=∑ f∈F,g f := by
    have e:=Finset.sum_erase_add F g ear
    have s:=Finset.sum_sdiff (f:=g) sub
    have im : (∑ f∈S,g f)=∑ j,g (face j) := by change (∑ f∈row D 2,g f)=_;rw [R.source,Finset.sum_image R.distinct.injOn]
    rw [im] at s;change (∑ f∈B,g f)+(∑ j,g (face j))=_ at s;linarith only [s,e]
  have corner (j:Fin 15) : innerAngle d (face j)+ownerAngle d (face j)=Real.pi := by
    rw [innerAngle,ownerAngle,←Finset.sum_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter]
    exact DiskCovering.N29.Lower.Classification.OriginalAngles.face D M (R.face j)
  have «local»:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _=>corner j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at «local»
  have eπ : ownerAngle d E=Real.pi := by change (∑ k∈E∩O,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d E k)=Real.pi;rw [Finset.inter_eq_left.mpr owns];exact DiskCovering.N29.Lower.Classification.OriginalAngles.face D M ear
  have ang:=split (ownerAngle d);rw [eπ] at ang
  have balance : (∑ j,innerAngle d (face j))-(∑ f∈B,ownerAngle d f)=2*Real.pi := by norm_num at t14;linarith only [«local»,ang,t14]
  have st:=area_surgery M unique T pos
  change (∑ j,flux j)=(∑ f∈F,area T d f)-area T d E at st
  change (∑ j,(flux j-(area T d (face j)+η*innerAngle d (face j))))+2*η*Real.pi=
    ∑ f∈B,(area T d f-η*ownerAngle d f)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  nlinarith only [st,split (area T d),congrArg (fun v:ℝ=>η*v) balance]

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
