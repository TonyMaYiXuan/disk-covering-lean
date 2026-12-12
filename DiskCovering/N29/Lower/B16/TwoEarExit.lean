module

public import DiskCovering.N29.Lower.B16.TwoEarTrace

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea Exact.Interval
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii turn step rim_turns triangle)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)

theorem at_most_one (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    (origins D hb).card≤1 := by
  by_contra! many
  obtain ⟨i,hi,j,hj,ij⟩:=Finset.one_lt_card.mp many
  have x : i+1≠j := fun e=>(separated D hb hi) (e.symm ▸ hj)
  have y : j+1≠i := fun e=>(separated D hb hj) (e.symm ▸ hi)
  obtain ⟨u,v,ui,vj,n10,perm⟩:=select i j ij x y
  let z:=fun k:Slot=>scaled d (ownerAt D hb k)
  let t:=turn D hb
  let c:=fun k:Slot=>cross (z k) (z (k+1))/2
  let J:=fun k:Slot=>cross (z k) (z (k+2))/2
  let p:ℝ:=(Price.rate:ℝ)
  let f:=fun k=>c k-p*t k
  let H:=fun k=>J k-p*(t k+t (k+1))
  choose bin hit using fun k=>B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap k)
  have big (k) : 1<length (z k) := by
    have low:=(radii D hb M coarse cap k).1;norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at low;linarith only [low]
  have ordinary (k) : (SixteenSmallEar.Price.feeAt Price.rate false (bin k) (bin (k+1)):ℝ)≤f k := by
    obtain ⟨_,phase,lim⟩:=step D hb M cap big k
    have paid:=SixteenSmallEar.Price.edge_at Price.rate (b:=false) (hit k) (hit (k+1)) (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 lim
    change Geometry.Basic.SignedAngle.value (z k) (z (k+1))=t k at phase
    have cs:=Geometry.Basic.SignedAngle.cross_value (z k) (z (k+1));rw [phase] at cs
    change p*t k+(SixteenSmallEar.Price.feeAt Price.rate false (bin k) (bin (k+1)):ℝ)≤
      length (z k)*length (z (k+1))/2*Real.sin (t k) at paid
    change _≤cross (z k) (z (k+1))/2-p*t k
    linarith only [paid,cs]
  have jump (k : Slot) (m : k∈origins D hb) : (SixteenSmallEar.Price.feeAt Price.rate true (bin k) (bin (k+2)):ℝ)≤H k := by
    obtain ⟨phase,lim⟩:=DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.skip D hb M cap big k (Finset.mem_filter.mp m).2
    have paid:=SixteenSmallEar.Price.edge_at Price.rate (b:=true) (hit k) (hit (k+2))
      (add_nonneg (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1) lim
    change Geometry.Basic.SignedAngle.value (z k) (z (k+2))=t k+t (k+1) at phase
    have cs:=Geometry.Basic.SignedAngle.cross_value (z k) (z (k+2));rw [phase] at cs
    change p*(t k+t (k+1))+(SixteenSmallEar.Price.feeAt Price.rate true (bin k) (bin (k+2)):ℝ)≤
      length (z k)*length (z (k+2))/2*Real.sin (t k+t (k+1)) at paid
    change _≤cross (z k) (z (k+2))/2-p*(t k+t (k+1))
    linarith only [paid,cs]
  let L:=fun (b:Bool) (k:Slot)=>((Price.least b).get (bin k):ℝ)
  have endpoint (b:Bool) (k l:Slot) : L b k≤(SixteenSmallEar.Price.feeAt Price.rate b (bin k) (bin l):ℝ) ∧
      L b l≤(SixteenSmallEar.Price.feeAt Price.rate b (bin k) (bin l):ℝ) := by
    constructor
    · exact (Rat.cast_le (K:=ℝ)).2 (Price.endpoints b (bin k) (bin l)).1
    · exact (Rat.cast_le (K:=ℝ)).2 (Price.endpoints b (bin k) (bin l)).2
  have bulk' (k:Slot) : (Price.ordinary:ℝ)≤f k := (show (Price.ordinary:ℝ)≤L false k from (Rat.cast_le (K:=ℝ)).2 (Price.plain (bin k))).trans
    ((endpoint false k (k+1)).1.trans (ordinary k))
  have pair (a b : Slot) (ear : a∈origins D hb) (shared : linked a b) : (Price.coupled:ℝ)≤H a+f b := by
    have h (q:Slot) : (Price.coupled:ℝ)≤L true q+L false q := by
      simpa only [L,Rat.cast_add] using (Rat.cast_le (K:=ℝ)).2 (Price.shared (bin q))
    rcases shared with m|m
    · have one:=(endpoint false b (b+1)).2.trans (ordinary b);rw [m] at one
      exact (h a).trans (add_le_add ((endpoint true a (a+2)).1.trans (jump a ear)) one)
    · subst b
      exact (h (a+2)).trans (add_le_add ((endpoint true a (a+2)).2.trans (jump a ear))
        ((endpoint false (a+2) (a+2+1)).1.trans (ordinary _)))
  have ten:=bulk f (Price.ordinary:ℝ) bulk' (rest i j u v);rw [n10] at ten
  have all:=split perm f
  have one:=pair i u hi ui;have two:=pair j v hj vj
  have lower : 10*(Price.ordinary:ℝ)+2*(Price.coupled:ℝ)≤(∑ k,f k)-f i-f (i+1)-f j-f (j+1)+H i+H j := by
    norm_num at ten;linarith only [all,ten,one,two]
  simp only [f,H,Finset.sum_sub_distrib,←Finset.mul_sum] at lower
  have turns:=rim_turns D hb M;change 2*Real.pi≤∑ k,t k at turns
  have πlow : (3141592/1000000:ℝ)≤Real.pi := by linarith only [Real.pi_gt_d6]
  have angles:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left πlow (by norm_num : 0≤(2:ℝ))).trans turns)
    (show 0≤p by norm_num [p,Price.rate])
  have scalar : 38*(13/10:ℝ)<10*(Price.ordinary:ℝ)+2*(Price.coupled:ℝ)+p*(2*(3141592/1000000:ℝ)) := by
    have cast := (Rat.cast_lt (K:=ℝ)).2 Price.surplus
    simpa only [p,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using cast
  have compressed : 38*(13/10:ℝ)<(∑ k,c k)-c i-c (i+1)-c j-c (j+1)+J i+J j := by linarith only [angles,scalar,lower]
  obtain ⟨ori,pos⟩:=D.incidences.recurs.original_orientation M
  let F:=D.labels.1
  let U:=triangle D hb i;let V:=triangle D hb j
  let area:=DiskCovering.N29.Lower.Classification.OriginalArea.area ori d
  have cut (k : Slot) (m : k∈origins D hb) : area (triangle D hb k)=c k+c (k+1)-J k := by
    let o:=ownerAt D hb
    have ne:=(by decide : ∀ k:Slot,k≠k+1 ∧ k≠k+2 ∧ k+1≠k+2) k
    have side : (o k,o (k+1))∈D.labels.2 := (OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have face:=B17.Classification.SeventeenEleven.Ear.Compound.rim_area ori pos ((OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ne.1)
      ((OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ne.2.1) ((OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ne.2.2) side (Finset.mem_filter.mp m).2
    have rev : cross (z (k+2)) (z k)= -cross (z k) (z (k+2)) := by dsimp [cross];ring
    change area (triangle D hb k)=
      (cross (z k) (z (k+1))+cross (z (k+1)) (z (k+2))+cross (z (k+2)) (z k))/2 at face
    rw [rev] at face;dsimp only [c,J];rw [show k+1+1=k+2 by abel];linarith only [face]
  have fu : U∈F := (Finset.mem_filter.mp hi).2
  have fv : V∈F := (Finset.mem_filter.mp hj).2
  let keys:=fun k:Slot=>({k,k+1,k+2}:Finset Slot)
  have same (k) : (keys k).image (ownerAt D hb)=triangle D hb k := by simp [keys,triangle]
  have distinct : U≠V := by
    intro h;apply ij
    exact (by decide : Function.Injective (fun k:Slot=>({k,k+1,k+2}:Finset Slot)))
      (Finset.image_injective (OwnerAnnulus.Sixteen.Cut.rim16 D hb).1 ((same i).trans (h.trans (same j).symm)))
  have keep : V∈F.erase U := Finset.mem_erase.mpr ⟨distinct.symm,fv⟩
  have total:=D.incidences.face_count
  change F.card+(positiveOwners d).card+2=2*n at total
  have size : ((F.erase U).erase V).card≤38 := by rw [Finset.card_erase_of_mem keep,Finset.card_erase_of_mem fu];omega
  have card : (((F.erase U).erase V).card:ℝ)≤38 := by exact_mod_cast size
  have capsum:=Finset.sum_le_sum (s:=(F.erase U).erase V)
    (fun k h=>DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap ori pos M cap (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
  rw [Finset.sum_const,nsmul_eq_mul] at capsum
  have E1:=Finset.sum_erase_add F area fu
  have E2:=Finset.sum_erase_add (F.erase U) area keep
  let cost:=fun e:Fin n×Fin n=>cross (scaled d e.1) (scaled d e.2)/2
  have rim : (∑ k,c k)=∑ e∈D.labels.2,cost e := by
    rw [(OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2,Finset.sum_image]
    · rfl
    · intro k _ l _ h;exact (OwnerAnnulus.Sixteen.Cut.rim16 D hb).1 (congrArg Prod.fst h)
  have stokes:=DiskCovering.N29.Lower.Classification.OriginalArea.stokes ori d
  change (∑ f∈F,area f)=∑ e∈D.labels.2,cost e at stokes
  rw [←rim] at stokes
  change (∑ f∈(F.erase U).erase V,area f)≤_ at capsum
  linarith only [compressed,card,capsum,E1,E2,stokes,cut i hi,cut j hj]

end
end DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar
