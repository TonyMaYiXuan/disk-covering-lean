module

public import DiskCovering.N29.Lower.B16.FourLeafLower

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length_nonneg vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim}
variable (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16)

/-- The physical fan's four genuine faces are erased. Four directed radial sides
cancel; the only added term is a single signed triangle with both legs at most two. -/
theorem impossible (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    {x : Fin n} {i : Slot} (fan : Fan D hb x i) : False := by
  let o:=ownerAt D hb;let z:=fun j:Slot=>scaled d (o j);let X:=scaled d x
  let c:=fun j:Slot=>cross (z j) (z (j+1))/2;let h:=fun j:Slot=>cross (z j) X/2
  let J:=cross (z i) (z (i+4))/2
  have own (j) : o j∈positiveOwners d := (OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ j)
  have out := fan.1
  have diff (s) : o s≠x := fun e=>out (e ▸ own s)
  have oi:=(OwnerAnnulus.Sixteen.Cut.rim16 D hb).1
  let F:=D.labels.1;let f:=fun j:Fin 4=>row D hb x (atSlot i j);let U:=Finset.univ.image f
  have sub : U⊆F := by intro g h;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h;exact fan.2 j
  let key:=fun j:Fin 4=>({atSlot i j,atSlot i j+1}:Finset Slot)
  have clip (j:Fin 4) : f j∩positiveOwners d=(key j).image o := by
    ext t;simp only [f,key,row,Finset.image_insert,Finset.image_singleton,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,o]
    constructor
    · rintro ⟨rfl|rfl|rfl,m⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (out m).elim
    · rintro (rfl|rfl)
      · exact ⟨Or.inl rfl,own _⟩
      · exact ⟨Or.inr (Or.inl rfl),own _⟩
  have keys : Function.Injective key := (by decide : ∀ i:Slot,Function.Injective (fun j:Fin 4=>({atSlot i j,atSlot i j+1}:Finset Slot))) i
  have inj : Function.Injective f := by
    intro a b eq;apply keys;exact Finset.image_injective oi ((clip a).symm.trans ((congrArg (fun s:Finset (Fin n)=>s∩positiveOwners d) eq).trans (clip b)))
  have u4 : U.card=4 := by simp [U,Finset.card_image_of_injective _ inj]
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  let A:=area T d
  have cf (j:Fin 4) : A (f j)=c (atSlot i j)+h (atSlot i j+1)-h (atSlot i j) := by
    let a:=atSlot i j
    have ne : a≠a+1 := (by decide : ∀ a:Slot,a≠a+1) a
    have side : (o a,o (a+1))∈D.labels.2 := (OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
    have cut:=B17.Classification.SeventeenEleven.Ear.Compound.rim_area T pos (oi.ne ne) (diff a) (diff (a+1)) side (fan.2 j)
    have rev : cross X (z a)= -cross (z a) X := by dsimp [cross];ring
    change A (f j)=(cross (z a) (z (a+1))+cross (z (a+1)) X+cross X (z a))/2 at cut
    rw [rev] at cut;change A (f j)=c a+h (a+1)-h a;dsimp only [c,h];linarith only [cut]
  have a0:=cf 0;have a1:=cf 1;have a2:=cf 2;have a3:=cf 3
  have keys':=(by decide : ∀ i:Slot,atSlot i 0=i ∧ atSlot i 1=i+1 ∧ atSlot i 2=i+2 ∧ atSlot i 3=i+3 ∧
    i+1+1=i+2 ∧ i+2+1=i+3 ∧ i+3+1=i+4) i
  rcases keys' with ⟨k0,k1,k2,k3,k4,k5,k6⟩
  rw [k0] at a0;rw [k1,k4] at a1;rw [k2,k5] at a2;rw [k3,k6] at a3
  have sumU : (∑ g∈U,A g)=A (f 0)+A (f 1)+A (f 2)+A (f 3) := by
    change (∑ g∈Finset.univ.image f,A g)=_;rw [Finset.sum_image inj.injOn];simp [Fin.sum_univ_succ,add_assoc]
  have sumA : (∑ g∈U,A g)=c i+c (i+1)+c (i+2)+c (i+3)+h (i+4)-h i := by linarith only [sumU,a0,a1,a2,a3]
  have lens:=rods D hb M cap fan
  have product:=mul_le_mul lens.1 lens.2 (length_nonneg _) (by norm_num : 0≤(2:ℝ))
  have crossCap:=mul_le_mul_of_nonneg_left (Real.sin_le_one (Geometry.Basic.SignedAngle.value (vsub (z i) X) (vsub (z (i+4)) X)))
    (mul_nonneg (length_nonneg (vsub (z i) X)) (length_nonneg (vsub (z (i+4)) X)))
  have vSigned:=Geometry.Basic.SignedAngle.cross_value (vsub (z i) X) (vsub (z (i+4)) X)
  have crossEq : 2*(h (i+4)-h i+J)=cross (vsub (z i) X) (vsub (z (i+4)) X) := by dsimp [cross,vsub,h,J];ring
  have credit : h (i+4)-h i+J≤2 := by linarith only [crossEq,vSigned,crossCap,product]
  have fc:=D.incidences.face_count;change F.card+(positiveOwners d).card+2=2*n at fc
  have uc:=Finset.card_sdiff_add_card_eq_card sub
  have n36 : ((F\U).card:ℝ)≤36 := by exact_mod_cast (show (F\U).card≤36 by omega)
  have rem:=Finset.sum_le_sum (s:=F\U) (fun f h=>DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap T pos M cap (Finset.mem_sdiff.mp h).1)
  rw [Finset.sum_const,nsmul_eq_mul] at rem;change (∑ g∈F\U,A g)≤_ at rem
  have split:=Finset.sum_sdiff (f:=A) sub
  have st:=DiskCovering.N29.Lower.Classification.OriginalArea.stokes T d
  let cost:=fun e:Fin n×Fin n=>cross (scaled d e.1) (scaled d e.2)/2
  have rim : (∑ j,c j)=∑ e∈D.labels.2,cost e := by
    rw [(OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2,Finset.sum_image]
    · rfl
    · intro k _ l _ h;exact oi (congrArg Prod.fst h)
  change (∑ g∈F,A g)=∑ e∈D.labels.2,cost e at st;rw [←rim] at st
  have need:=lower D hb M coarse cap fan
  change 36*(13/10:ℝ)+2<(∑ j,c j)-c i-c (i+1)-c (i+2)-c (i+3)+J at need
  linarith only [split,st,sumA,credit,need,rem,n36]

end
end DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf
