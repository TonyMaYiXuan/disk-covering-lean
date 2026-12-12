module

public import DiskCovering.N29.Lower.Residual.Nine.EarClippedPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17)
open Geometry.Basic (cross vsmul vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.K11.Classification.SeventeenEleven.Ear B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain
open B17.Classification.SeventeenEleven.Ear.Compound Classification.OriginalArea Exact.Interval
open scoped BigOperators Classical
noncomputable section

private theorem split (S : Finset Slot) (separated : ∀ i∈S,i+1∉S) (f : Slot→ℝ) :
    let C:=Finset.univ\(S∪S.image (fun i => i+1))
    (∑ i∈C,f i)+(∑ i∈S,(f i+f (i+1)))=∑ i,f i := by
  have sep : Disjoint S (S.image (fun i => i+1)) := by
    apply Finset.disjoint_left.mpr;intro i hi hj
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hj;exact separated k hk hi
  have inj : Function.Injective (fun i : Slot => i+1) := by decide
  have sum:=Finset.sum_sdiff (Finset.subset_univ (S∪S.image (fun i => i+1))) (f:=f)
  rw [Finset.sum_union sep,Finset.sum_image inj.injOn] at sum
  simpa only [Finset.sum_add_distrib,add_assoc] using sum

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

/-- Delete the actual one or two ears before estimating the area. Each omitted
triangle is measured at its two original consecutive owner edges. -/
theorem subset (hb : (positiveOwners d).card=17) (M : CappedMinimum 29 n r d) (hn : n=29)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (two : Bool) (S : Finset Slot)
    (physical : S⊆origins D hb) (sz : S.card=count two) (separated : ∀ i∈S,i+1∉S) (T : Orientation D.labels)
    (F : FaceSet n) (live : F⊆D.labels.1\S.image (triangle D hb)) :
    (F.card*(faceCap:ℝ)-(allowance two:ℝ))*r^2≤∑ f∈F,raw T d f := by
  let o:=ownerAt D hb
  let Z:=fun i : Slot => scaled d (o i)
  let a:=ownerTurn D hb
  let v:=fun i : Slot => cross (Z i) (Z (i+1))/2
  let C:=Finset.univ\(S∪S.image (fun i => i+1))
  let U:=S.image (triangle D hb)
  let V:=D.labels.1\U
  let ear:=fun i : Slot => (B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (triangle D hb i)
  have rad:=owner_radii D hb M coarse cap
  choose bin hit using fun i => B17.Classification.SeventeenThreeEars.cover (rad i)
  have pos (i) : 0≤a i := (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
  have ordinary (i : Slot) : (rate two:ℝ)*a i-(debit two false:ℝ)≤v i := by
    have H:=owner_step_of_large D M cap hb (fun k => by linarith only [radius_large rad k]) i
    have bi:=edge two false (hit i) (hit (i+1)) (pos i) H.2.2
    have eq:=Geometry.Basic.SignedAngle.cross_value (Z i) (Z (i+1))
    have angle : Geometry.Basic.SignedAngle.value (Z i) (Z (i+1))=a i := H.2.1
    rw [angle] at eq
    change _≤cross (Z i) (Z (i+1))/2
    linarith only [bi,eq]
  have cut (i : Slot) (yes : i∈S) : (rate two:ℝ)*(a i+a (i+1))-(debit two true:ℝ)≤v i+v (i+1)-ear i := by
    have H:=B17.Classification.SeventeenThreeEars.skip rad M cap (physical yes)
    have bi:=edge two true (hit i) (hit (i+2)) (add_nonneg (pos i) (pos (i+1))) H.2
    have eq:=Geometry.Basic.SignedAngle.cross_value (Z i) (Z (i+2))
    rw [H.1] at eq
    have lower : (rate two:ℝ)*(a i+a (i+1))-(debit two true:ℝ)≤cross (Z i) (Z (i+2))/2 := by linarith only [bi,eq]
    have verts : triangle D hb i=({o i,o (i+1),o (i+2)}:Finset (Fin n)) := by
      simp [triangle,start,tip,nextOwner,o,show i+1+1=i+2 by abel]
    have actual : ({o i,o (i+1),o (i+2)}:Finset (Fin n))∈D.labels.1 := verts ▸ (Finset.mem_filter.mp (physical yes)).2
    have ne:=(by decide : ∀ i : Slot,i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) i
    have border : (o i,o (i+1))∈D.labels.2 := (rim17 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have raw:=rim_raw T ((rim17 D hb).1.ne ne.1) ((rim17 D hb).1.ne ne.2.1) ((rim17 D hb).1.ne ne.2.2) border actual
    change Classification.OriginalArea.raw T d ({o i,o (i+1),o (i+2)}:Finset (Fin n))=
      orient (d (o i)) (d (o (i+1))) (d (o (i+2)))/2 at raw
    have surgery : v i+v (i+1)-ear i=cross (Z i) (Z (i+2))/2 := by
      simp only [v,ear,verts,raw,show i+1+1=i+2 by abel];dsimp [Z,orient,cross,vsub,scaled,vsmul];ring
    rwa [surgery]
  have sep : Disjoint S (S.image (fun i => i+1)) := by
    apply Finset.disjoint_left.mpr;intro i hi hj;obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hj;exact separated k hk hi
  have inj : Function.Injective (fun i : Slot => i+1) := by decide
  have nr : C.card=17-2*count two := by
    unfold C
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_union_of_disjoint sep,
      Finset.card_image_of_injective _ inj,sz,two_mul]
    rfl
  have A:=Finset.sum_le_sum (s:=C) (fun i _ => ordinary i)
  have B:=Finset.sum_le_sum (s:=S) cut
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,nr,sz] at A B
  have pa:=split S separated a
  have pv:=split S separated v
  change (∑ i∈C,a i)+(∑ i∈S,(a i+a (i+1)))=_ at pa
  change (∑ i∈C,v i)+(∑ i∈S,(v i+v (i+1)))=_ at pv
  have turn := border_turn D hb M
  have pi0 : 2*(3141592/1000000:ℝ)≤∑ i,a i := by linarith only [turn,Real.pi_gt_d6]
  have charge:=mul_le_mul_of_nonneg_left pi0 (by cases two <;> norm_num [rate]:0≤(rate two:ℝ))
  have priced : (((39-count two:ℕ):ℝ)*(faceCap:ℝ)-(allowance two:ℝ))≤
      (rate two:ℝ)*(2*(3141592/1000000:ℝ))-((17-2*count two:ℕ):ℝ)*(debit two false:ℝ)-(count two:ℝ)*(debit two true:ℝ) := by
    cases two <;> norm_num [rate,count,debit,allowance,faceCap]
  have bound : (((39-count two:ℕ):ℝ)*(faceCap:ℝ)-(allowance two:ℝ))≤(∑ i,v i)-∑ i∈S,ear i := by
    linarith only [priced,charge,A,B,pv,congrArg (fun t : ℝ => (rate two:ℝ)*t) pa]
  have ident : Function.Injective (triangle D hb) := (Finset.image_injective (rim17 D hb).1).comp (by decide : Function.Injective start)
  have sub : U⊆D.labels.1 := by
    rintro f m;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp m;exact (Finset.mem_filter.mp (physical hi)).2
  have share : (∑ i∈S,ear i)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*(∑ g∈U,raw T d g) := by rw [Finset.mul_sum,Finset.sum_image ident.injOn]
  have outer : (B18.Classification.Eighteen.Chord.q:ℝ)^2*(∑ g∈D.labels.1,raw T d g)=∑ i,v i := by
    rw [raw_stokes,(rim17 D hb).2.2,Finset.sum_image]
    · rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
      change (B18.Classification.Eighteen.Chord.q:ℝ)^2*(cross (d (o i)) (d (o (i+1)))/2)=v i
      dsimp [v,Z,scaled,vsmul,cross]
      ring
    · intro i _ j _ eq;exact (rim17 D hb).1 (congrArg Prod.fst eq)
  have exactV:=Finset.sum_sdiff (f:=raw T d) sub
  change (∑ f∈V,raw T d f)+(∑ g∈U,raw T d g)=_ at exactV
  rw [←outer,share,←exactV,mul_add,add_sub_cancel_right] at bound
  have all39 : D.labels.1.card=39 := by have f:=D.incidences.face_count;omega
  have nV : V.card=39-count two := by rw [Finset.card_sdiff_of_subset sub,all39,Finset.card_image_of_injective _ ident,sz]
  let c:ℝ:=V.card*(faceCap:ℝ)-(allowance two:ℝ)
  have nn : 0≤c := by dsimp [c];rw [nV];cases two <;> norm_num [count,faceCap,allowance]
  have qr : (B18.Classification.Eighteen.Chord.q:ℝ)*r≤1 := by
    have h:=mul_le_mul_of_nonneg_left cap (by norm_num [B18.Classification.Eighteen.Chord.q]:0≤(B18.Classification.Eighteen.Chord.q:ℝ));norm_num [B18.Classification.Eighteen.Chord.q,Root.cap] at h ⊢;linarith only [h]
  have qsq : (B18.Classification.Eighteen.Chord.q:ℝ)^2*r^2≤1 := by
    have nonneg:=mul_nonneg (by norm_num [B18.Classification.Eighteen.Chord.q]:0≤(B18.Classification.Eighteen.Chord.q:ℝ)) M.covering.1
    simpa [mul_pow] using pow_le_pow_left₀ nonneg qr 2
  have total : c*r^2≤∑ f∈V,raw T d f := by
    apply le_of_mul_le_mul_left (a:=(B18.Classification.Eighteen.Chord.q:ℝ)^2) _ (by norm_num [B18.Classification.Eighteen.Chord.q])
    calc
      _ = c*((B18.Classification.Eighteen.Chord.q:ℝ)^2*r^2) := by ring
      _ ≤ c := (mul_le_mul_of_nonneg_left qsq nn).trans_eq (mul_one _)
      _ ≤ _ := by simpa [c,nV] using bound
  have rem:=Finset.sum_le_sum (s:=V\F) (fun f hf => raw_cap T M.covering (show f∈D.labels.1 from (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hf).1).1))
  have splitV:=Finset.sum_sdiff (f:=raw T d) live
  have card:=Finset.card_sdiff_add_card_eq_card live
  change (∑ f∈V\F,raw T d f)+(∑ f∈F,raw T d f)=∑ f∈V,raw T d f at splitV
  have sizes : (((V\F).card:ℝ)+(F.card:ℝ))=V.card := by exact_mod_cast card
  simp only [Finset.sum_const,nsmul_eq_mul] at rem
  dsimp only [c] at total
  linarith only [total,rem,splitV,congrArg (fun t : ℝ => t*(faceCap:ℝ)*r^2) sizes]

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped
