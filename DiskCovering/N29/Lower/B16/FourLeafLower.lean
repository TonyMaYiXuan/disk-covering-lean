module

public import DiskCovering.N29.Lower.B16.FourLeafGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea Exact.Interval
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii turn step rim_turns)
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim}
variable (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16)

private theorem split16 (f : Slot→ℝ) (i : Slot) :
    (∑ k:Fin 10,f (i+((k.val+5:ℕ):Slot)))+f (i+15)+f i+f (i+1)+f (i+2)+f (i+3)+f (i+4)=∑ j,f j := by
  have perm : ∀ a : Slot,((List.ofFn (fun k:Fin 10=>a+((k.val+5:ℕ):Slot)))++[a+15,a,a+1,a+2,a+3,a+4]).Perm (List.finRange 16) := by decide
  have E:=((perm i).map f).sum_eq
  simpa only [List.map_append,List.map_ofFn,List.sum_append,List.sum_ofFn,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,List.finRange,Function.comp_def,id_eq,add_assoc] using E

/-- Price after replacing a real four-side fan by the diagonal between its endpoint owners. -/
theorem lower (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    {i : Slot} {x : Fin n} (fan : Fan D hb x i) :
    let z:=fun s=>scaled d (ownerAt D hb s)
    let flux:=fun s:Slot=>cross (z s) (z (s+1))/2
    36*(13/10:ℝ)+2<(∑ j,flux j)-flux i-flux (i+1)-flux (i+2)-flux (i+3)+cross (z i) (z (i+4))/2 := by
  let z:=fun j:Slot=>scaled d (ownerAt D hb j)
  let t:=turn D hb
  let c:=fun j:Slot=>cross (z j) (z (j+1))/2
  let J:=cross (z i) (z (i+4))/2
  choose cell inside using fun j=>B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap j)
  have large (s:Slot) : 1<length (z s) := by
    have lo:=(radii D hb M coarse cap s).1
    norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at lo;linarith only [lo]
  have reg (j:Slot) : (Price.rate:ℝ)*t j+(Price.straight (cell j) (cell (j+1)):ℝ)≤c j := by
    obtain ⟨_,sign,lim⟩:=step D hb M cap large j
    have p:=SixteenSmallEar.Price.edge_at Price.rate (b:=false) (inside j) (inside (j+1)) (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 lim
    have cs:=Geometry.Basic.SignedAngle.cross_value (z j) (z (j+1))
    rw [sign] at cs
    change (Price.rate:ℝ)*t j+(Price.straight (cell j) (cell (j+1)):ℝ)≤
      length (z j)*length (z (j+1))/2*Real.sin (t j) at p
    change _≤cross (z j) (z (j+1))/2
    linarith only [cs,p]
  have jump : (Price.rate:ℝ)*(sweep D hb i)+(Price.skip (cell i) (cell (i+4)):ℝ)≤J := by
    obtain ⟨p0,phase⟩:=arc D hb M coarse cap i
    have paid:=Price.charge (inside i) (inside (i+4)) p0 (limit D hb M coarse cap fan)
    have cs:=Geometry.Basic.SignedAngle.cross_value (z i) (z (i+4));rw [phase] at cs
    dsimp [J,z] at cs paid ⊢;linarith only [cs,paid]
  let f:=fun j=>(c j-(Price.rate:ℝ)*t j)
  have plain (j:Slot) : (Price.scalar:ℝ)≤f j := by
    have cost : (Price.scalar:ℝ)≤(Price.straight (cell j) (cell (j+1)):ℝ) := by exact_mod_cast (Price.fees _ _).1
    dsimp [f];linarith only [reg j,cost]
  have A (j:Slot) : ((Price.adjacent.get (cell j):ℚ):ℝ)≤f j ∧ ((Price.adjacent.get (cell (j+1)):ℚ):ℝ)≤f j := by
    have a : ((Price.adjacent.get (cell j):ℚ):ℝ)≤(Price.straight (cell j) (cell (j+1)):ℝ) := by exact_mod_cast (Price.fees _ _).2.1
    have b : ((Price.adjacent.get (cell (j+1)):ℚ):ℝ)≤(Price.straight (cell j) (cell (j+1)):ℝ) := by exact_mod_cast (Price.fees _ _).2.2.1
    dsimp [f];constructor <;> linarith only [reg j,a,b]
  have sum10:=Finset.sum_le_sum (s:=Finset.univ) (fun k (_:k∈(Finset.univ:Finset (Fin 10)))=>plain (i+((k.val+5:ℕ):Slot)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sum10
  have tri : (Price.triple:ℝ)≤((Price.adjacent.get (cell i):ℚ):ℝ)+(Price.skip (cell i) (cell (i+4)):ℝ)+((Price.adjacent.get (cell (i+4)):ℚ):ℝ) := by exact_mod_cast (Price.fees (cell i) (cell (i+4))).2.2.2.1
  have a:= (A (i+15)).2;rw [show i+15+1=i from (by decide : ∀ i:Slot,i+15+1=i) i] at a
  have b:=(A (i+4)).1
  have group : (Price.triple:ℝ)≤f (i+15)+f (i+4)+J-(Price.rate:ℝ)*(sweep D hb i) := by linarith only [a,b,jump,tri]
  have sum:=split16 f i
  have scalar : (36*(13/10:ℝ)+2)<10*(Price.scalar:ℝ)+(Price.triple:ℝ)+(Price.rate:ℝ)*(2*(3141592/1000000:ℝ)) := by
    have cast := (Rat.cast_lt (K:=ℝ)).2 Price.budget
    simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using cast
  have pi : (3141592/1000000:ℝ)<Real.pi := by linarith only [Real.pi_gt_d6]
  have tSum:=rim_turns D hb M
  change 2*Real.pi≤∑ k,t k at tSum
  have ang:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left pi.le (by norm_num : 0≤(2:ℝ))).trans tSum)
    (show 0≤(Price.rate:ℝ) by norm_num [Price.rate])
  change _ < (∑ k,c k)-c i-c (i+1)-c (i+2)-c (i+3)+J
  simp only [f,Finset.sum_sub_distrib,←Finset.mul_sum] at sum sum10 group
  change _≤_+_+J-(Price.rate:ℝ)*(t i+t (i+1)+t (i+2)+t (i+3)) at group
  linarith only [sum,sum10,group,scalar,ang]

end
end DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf
