module

public import DiskCovering.N29.Lower.B16.ThreeOwnerGeometry
meta import DiskCovering.N29.Lower.B16.ThreeOwnerGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii turn step rim_turns)
open Residual.Bridge.Receiver.BridgeLeaf (steps)
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)

private theorem split16 (f : Slot→ℝ) (i : Slot) :
    (∑ k:Fin 11,f (i+((k.val+4:ℕ):Slot)))+f (i+15)+f i+f (i+1)+f (i+2)+f (i+3)=∑ j,f j := by
  have perm : ∀ a : Slot,((List.ofFn (fun k:Fin 11=>a+((k.val+4:ℕ):Slot)))++[a+15,a,a+1,a+2,a+3]).Perm (List.finRange 16) := by decide
  have E:=((perm i).map f).sum_eq
  simpa only [List.map_append,List.map_ofFn,List.sum_append,List.sum_ofFn,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,List.finRange,Function.comp_def,id_eq,add_assoc] using E

/-- A true three-step chord forces more signed area than all forty original faces. -/
theorem impossible (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (i : Slot) (edge : ownerAt D hb (i+3)∈neighbors D.labels.1 (ownerAt D hb i)) : False := by
  let z:=fun j:Slot=>scaled d (ownerAt D hb j)
  let t:=turn D hb
  let c:=fun j:Slot=>cross (z j) (z (j+1))/2
  let p:ℝ:=(Price.rate:ℝ);let g:ℝ:=(Price.base:ℝ)
  let f:=fun j=>c j-p*t j
  choose bin inside using fun j=>B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap j)
  have big (j) : 1<length (z j) := by
    have h:=(radii D hb M coarse cap j).1;norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at h;linarith only [h]
  have reg (j:Slot) : (SixteenSmallEar.Price.feeAt Price.rate false (bin j) (bin (j+1)):ℝ)≤f j ∧ (g-p)*t j≤f j := by
    obtain ⟨_,phase,up⟩:=step D hb M cap big j
    have nonneg : 0≤t j := (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
    have small:=Price.small (inside j) (inside (j+1)) nonneg up
    have paid:=SixteenSmallEar.Price.edge_at Price.rate (b:=false) (inside j) (inside (j+1)) nonneg up
    have cheap:=Price.cheap (radii D hb M coarse cap j) (radii D hb M coarse cap (j+1)) nonneg small
    have cs:=Geometry.Basic.SignedAngle.cross_value (z j) (z (j+1))
    change Geometry.Basic.SignedAngle.value (z j) (z (j+1))=t j at phase
    rw [phase] at cs
    change _≤c j-(Price.rate:ℝ)*t j ∧ ((Price.base:ℝ)-(Price.rate:ℝ))*t j≤c j-(Price.rate:ℝ)*t j
    dsimp [c,z,t] at cs cheap paid ⊢
    constructor <;> linarith only [cs,cheap,paid]
  have initial (j:Slot) : (Price.regular:ℝ)≤f j := by
    exact (show (Price.regular:ℝ)≤(SixteenSmallEar.Price.feeAt Price.rate false (bin j) (bin (j+1)):ℝ) by exact_mod_cast (Price.amounts _ _).1).trans (reg j).1
  have left (j:Slot) : ((Price.adj.get (bin j):ℚ):ℝ)≤f j := by
    exact (show ((Price.adj.get (bin j):ℚ):ℝ)≤(SixteenSmallEar.Price.feeAt Price.rate false (bin j) (bin (j+1)):ℝ) by exact_mod_cast (Price.amounts _ _).2.1).trans (reg j).1
  have right (j:Slot) : ((Price.adj.get (bin (j+1)):ℚ):ℝ)≤f j := by
    exact (show ((Price.adj.get (bin (j+1)):ℚ):ℝ)≤(SixteenSmallEar.Price.feeAt Price.rate false (bin j) (bin (j+1)):ℝ) by exact_mod_cast (Price.amounts _ _).2.2.1).trans (reg j).1
  let U:=fun j=>((SixteenSmallEar.Price.angles true).get (bin j):ℝ)
  have skip:=three_cap D hb M coarse cap i edge
  have e : t i+t (i+1)+t (i+2)≤U i+U (i+3) := skip.trans (add_le_add (Price.endpoint true (inside i)) (Price.endpoint true (inside (i+3))))
  have rebate:=mul_le_mul_of_nonpos_left e (show g-p≤0 by norm_num [g,p,Price.base,Price.rate])
  have chain : (Price.group:ℝ)≤((Price.adj.get (bin i):ℚ):ℝ)+((Price.adj.get (bin (i+3)):ℚ):ℝ)+(g-p)*(U i+U (i+3)) := by
    have cast := (Rat.cast_le (K:=ℝ)).2 (Price.amounts (bin i) (bin (i+3))).2.2.2.1
    simpa only [g,p,U,Rat.cast_add,Rat.cast_sub,Rat.cast_mul] using cast
  have bound:=right (i+15);rw [show i+15+1=i from (by decide : ∀ k:Slot,k+15+1=k) i] at bound
  have cluster : (Price.group:ℝ)≤f (i+15)+f i+f (i+1)+f (i+2)+f (i+3) := by linarith only [chain,rebate,(reg i).2,(reg (i+1)).2,(reg (i+2)).2,bound,left (i+3)]
  have bulk:=Finset.sum_le_sum (s:=Finset.univ) (fun k (_:k∈(Finset.univ:Finset (Fin 11)))=>initial (i+((k.val+4:ℕ):Slot)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at bulk
  have charge : 11*(Price.regular:ℝ)+(Price.group:ℝ)≤∑ j,f j := by linarith only [bulk,cluster,split16 f i]
  have turns:=rim_turns D hb M
  change 2*Real.pi≤∑ k,t k at turns
  have smallPi : (3141592/1000000:ℝ)≤Real.pi := by linarith only [Real.pi_gt_d6]
  have angle:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left smallPi (by norm_num : 0≤(2:ℝ))).trans turns)
    (show 0≤p by norm_num [p,Price.rate])
  have scalar : (40*(13/10:ℝ))<11*(Price.regular:ℝ)+(Price.group:ℝ)+p*(2*(3141592/1000000:ℝ)) := by
    have cast := (Rat.cast_lt (K:=ℝ)).2 Price.surplus
    simpa only [p,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using cast
  simp only [f,Finset.sum_sub_distrib,←Finset.mul_sum] at charge
  have lower : 40*(13/10:ℝ)<∑ j,c j := by linarith only [charge,angle,scalar]
  obtain ⟨ori,pos⟩:=D.incidences.recurs.original_orientation M
  have paid:=Finset.sum_le_sum (s:=D.labels.1) (fun j h=>DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap ori pos M cap h)
  rw [Finset.sum_const,nsmul_eq_mul] at paid
  have count:=D.incidences.face_count
  change D.labels.1.card+(positiveOwners d).card+2=2*n at count
  have F : D.labels.1.card≤40 := by omega
  have fr : (D.labels.1.card:ℝ)≤40 := by exact_mod_cast F
  have total:=DiskCovering.N29.Lower.Classification.OriginalArea.stokes ori d
  let V:=fun e:Fin n×Fin n=>cross (scaled d e.1) (scaled d e.2)/2
  have rim : (∑ j,c j)=∑ e∈D.labels.2,V e := by
    rw [(OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2,Finset.sum_image]
    · rfl
    · intro j _ k _ h;exact (OwnerAnnulus.Sixteen.Cut.rim16 D hb).1 (congrArg Prod.fst h)
  change (∑ j∈D.labels.1,DiskCovering.N29.Lower.Classification.OriginalArea.area ori d j)=∑ e∈D.labels.2,V e at total
  rw [←rim] at total
  linarith only [lower,total,paid,fr]

theorem short (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) : steps i j≤2 ∨ steps j i≤2 := by
  have keys : ∀ i j:Slot,steps i j=3 → j=i+3 := by native_decide
  by_contra! notShort
  rcases OwnerAnnulus.Sixteen.Cut.owner_chord_steps D hb M.covering cap edge with a|b
  · have eq:=keys i j (by omega);rw [eq] at edge
    exact impossible D hb M hn coarse cap i edge
  · have eq:=keys j i (by omega);have h:=neighbor_symm edge;rw [eq] at h
    exact impossible D hb M hn coarse cap j h

end
end DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner
