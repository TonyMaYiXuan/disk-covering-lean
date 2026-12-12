module

public import DiskCovering.N29.Lower.B16.SmallEarGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea Exact.Interval
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim}
variable (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16)

private theorem split16 (f : Slot→ℝ) (i : Slot) :
    (∑ k:Fin 12,f (i+((k.val+3:ℕ):Slot)))+f (i+15)+f i+f (i+1)+f (i+2)=∑ j,f j := by
  have perm : ∀ a : Slot,((List.ofFn (fun k:Fin 12=>a+((k.val+3:ℕ):Slot)))++[a+15,a,a+1,a+2]).Perm (List.finRange 16) := by decide
  have E:=((perm i).map f).sum_eq
  simpa only [List.map_append,List.map_ofFn,List.sum_append,List.sum_ofFn,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,List.finRange,Function.comp_def,id_eq,add_assoc] using E

/-- Price on one genuine two-rim-side face. Both neighbouring edges keep
the same owner radial bins at their common endpoints with the jump. -/
theorem lower (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (i : Slot) (face : triangle D hb i∈D.labels.1) :
    let z:=fun s=>scaled d (ownerAt D hb s)
    let flux:=fun s:Slot=>cross (z s) (z (s+1))/2
    37*(13/10:ℝ)<(∑ j,flux j)-flux i-flux (i+1)+cross (z i) (z (i+2))/2 := by
  let z:=fun j:Slot=>scaled d (ownerAt D hb j)
  let t:=turn D hb
  let c:=fun j:Slot=>cross (z j) (z (j+1))/2
  let J:=cross (z i) (z (i+2))/2
  choose cell inside using fun j=>B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap j)
  have large (s:Slot) : 1<length (z s) := by
    have lo:=(radii D hb M coarse cap s).1
    norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at lo;linarith only [lo]
  have reg (j:Slot) : (Price.rate:ℝ)*t j+(Price.fee false (cell j) (cell (j+1)):ℝ)≤c j := by
    obtain ⟨_,sign,limit⟩:=step D hb M cap large j
    have p:=Price.physical_edge (b:=false) (inside j) (inside (j+1)) (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 limit
    have cs:=Geometry.Basic.SignedAngle.cross_value (z j) (z (j+1))
    rw [sign] at cs
    change (Price.rate:ℝ)*t j+(Price.fee false (cell j) (cell (j+1)):ℝ)≤
      length (z j)*length (z (j+1))/2*Real.sin (t j) at p
    change _≤cross (z j) (z (j+1))/2
    linarith only [cs,p]
  have jump : (Price.rate:ℝ)*(t i+t (i+1))+(Price.fee true (cell i) (cell (i+2)):ℝ)≤J := by
    obtain ⟨phase,limit⟩:=skip D hb M cap large i face
    have h:=Price.physical_edge (b:=true) (inside i) (inside (i+2)) (add_nonneg (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1) limit
    have cs:=Geometry.Basic.SignedAngle.cross_value (z i) (z (i+2));rw [phase] at cs
    change (Price.rate:ℝ)*(t i+t (i+1))+(Price.fee true (cell i) (cell (i+2)):ℝ)≤
      length (z i)*length (z (i+2))/2*Real.sin (t i+t (i+1)) at h
    change _≤cross (z i) (z (i+2))/2
    linarith only [cs,h]
  let f:=fun j=>(c j-(Price.rate:ℝ)*t j)
  have plain (j:Slot) : (Price.ordinary:ℝ)≤f j := by
    have cost : (Price.ordinary:ℝ)≤(Price.fee false (cell j) (cell (j+1)):ℝ) := by exact_mod_cast (Price.regular _ _).1
    dsimp [f];linarith only [reg j,cost]
  have A (j:Slot) : ((Price.adjacent.get (cell j):ℚ):ℝ)≤f j ∧ ((Price.adjacent.get (cell (j+1)):ℚ):ℝ)≤f j := by
    have a : ((Price.adjacent.get (cell j):ℚ):ℝ)≤(Price.fee false (cell j) (cell (j+1)):ℝ) := by exact_mod_cast (Price.regular _ _).2.1
    have b : ((Price.adjacent.get (cell (j+1)):ℚ):ℝ)≤(Price.fee false (cell j) (cell (j+1)):ℝ) := by exact_mod_cast (Price.regular _ _).2.2
    dsimp [f];constructor <;> linarith only [reg j,a,b]
  have sum12:=Finset.sum_le_sum (s:=Finset.univ) (fun k (_:k∈(Finset.univ:Finset (Fin 12)))=>plain (i+((k.val+3:ℕ):Slot)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sum12
  have tri : (Price.triple:ℝ)≤((Price.adjacent.get (cell i):ℚ):ℝ)+(Price.fee true (cell i) (cell (i+2)):ℝ)+((Price.adjacent.get (cell (i+2)):ℚ):ℝ) := by exact_mod_cast Price.linked (cell i) (cell (i+2))
  have a:= (A (i+15)).2;rw [show i+15+1=i from (by decide : ∀ i:Slot,i+15+1=i) i] at a
  have b:=(A (i+2)).1
  have group : (Price.triple:ℝ)≤f (i+15)+f (i+2)+J-(Price.rate:ℝ)*(t i+t (i+1)) := by linarith only [a,b,jump,tri]
  have sum:=split16 f i
  have scalar : (37*(13/10:ℝ))<12*(Price.ordinary:ℝ)+(Price.triple:ℝ)+(Price.rate:ℝ)*(2*(3141592/1000000:ℝ)) := by
    have cast := (Rat.cast_lt (K:=ℝ)).2 Price.budget
    simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using cast
  have pi : (3141592/1000000:ℝ)<Real.pi := by linarith only [Real.pi_gt_d6]
  have tSum:=rim_turns D hb M
  change 2*Real.pi≤∑ k,t k at tSum
  have ang:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left pi.le (by norm_num : 0≤(2:ℝ))).trans tSum)
    (show 0≤(Price.rate:ℝ) by norm_num [Price.rate])
  change _ < (∑ k,c k)-c i-c (i+1)+J
  simp only [f,Finset.sum_sub_distrib,←Finset.mul_sum] at sum sum12 group
  linarith only [sum,sum12,group,scalar,ang]

include hb in
theorem impossible (M : CappedMinimum 29 n r d) (hn : n=28) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    {f : Finset (Fin n)} (face : f∈D.labels.1) (only : f⊆positiveOwners d) : False := by
  obtain ⟨i,ear⟩:=actual_ear D hb M cap face only
  obtain ⟨ori,pos⟩:=D.incidences.recurs.original_orientation M
  let o:=ownerAt D hb
  let z:=fun j:Slot=>scaled d (o j)
  let flux:=fun j:Slot=>cross (z j) (z (j+1))/2
  let F:=D.labels.1;let u:=triangle D hb i
  have count:=D.incidences.face_count
  change F.card+(positiveOwners d).card+2=2*n at count
  have n38 : F.card=38 := by omega
  have n37 : (F.erase u).card=37 := by rw [Finset.card_erase_of_mem ear,n38]
  have rem:=Finset.sum_le_sum (s:=F.erase u) (fun g hg=>DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap ori pos M cap (Finset.mem_erase.mp hg).2)
  rw [Finset.sum_const,nsmul_eq_mul,n37] at rem
  have total:=Finset.sum_erase_add F (fun g=>DiskCovering.N29.Lower.Classification.OriginalArea.area ori d g) ear
  have actual:=DiskCovering.N29.Lower.Classification.OriginalArea.stokes ori d
  let V:=fun e:Fin n×Fin n=>cross (scaled d e.1) (scaled d e.2)/2
  have rim : (∑ j,flux j)=∑ e∈D.labels.2,V e := by
    rw [(OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2,Finset.sum_image]
    · rfl
    · intro j _ k _ h;exact (OwnerAnnulus.Sixteen.Cut.rim16 D hb).1 (congrArg Prod.fst h)
  change (∑ g∈F,DiskCovering.N29.Lower.Classification.OriginalArea.area ori d g)=∑ e∈D.labels.2,V e at actual
  rw [←rim] at actual
  have ne:=(by decide : ∀ t:Slot,t≠t+1 ∧ t≠t+2 ∧ t+1≠t+2) i
  have edge : (o i,o (i+1))∈D.labels.2 := by
    rw [(OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have cut:=B17.Classification.SeventeenEleven.Ear.Compound.rim_area ori pos ((OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ne.1) ((OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ne.2.1)
    ((OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ne.2.2) edge ear
  have rev : cross (z (i+2)) (z i)= -cross (z i) (z (i+2)) := by dsimp [cross];ring
  have glued : DiskCovering.N29.Lower.Classification.OriginalArea.area ori d u=flux i+flux (i+1)-cross (z i) (z (i+2))/2 := by
    change DiskCovering.N29.Lower.Classification.OriginalArea.area ori d u=
      (cross (z i) (z (i+1))+cross (z (i+1)) (z (i+2))+cross (z (i+2)) (z i))/2 at cut
    rw [rev] at cut;unfold flux;rw [show i+1+1=i+2 by abel];linarith only [cut]
  have low:=lower D hb M coarse cap i ear
  change 37*(13/10:ℝ)<(∑ j,flux j)-flux i-flux (i+1)+cross (z i) (z (i+2))/2 at low
  norm_num at rem
  linarith only [total,actual,glued,rem,low]

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar
