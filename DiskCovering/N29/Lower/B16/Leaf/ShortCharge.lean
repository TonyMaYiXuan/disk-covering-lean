module

public import DiskCovering.N29.Lower.B16.Leaf.ShortGeometry
meta import DiskCovering.N29.Lower.B16.Leaf.ShortGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii turn step)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1} {x y : Fin n}

def keepSet (i:Slot) (v:Fin 6) := Finset.univ\innerPairs (window i v.val)
def restSet (i:Slot) (v:Fin 6) := ((keepSet i v).erase (i-1)).erase (finish i v)

private theorem bins : ∀ (i:Slot) (v:Fin 6),2≤v.val → v.val≤3 →
    i-1∈keepSet i v ∧ finish i v∈(keepSet i v).erase (i-1) ∧
    (restSet i v).card+v.val=14 ∧ (i-1)+1=i := by native_decide

theorem pay (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : SmallFan D Q hb P x y) (g : Bool) (mode : E.width.val=ShortPrice.width g)
    (short : sqDist (scaled d (heads E)) (scaled d (tail E))≤(ShortPrice.lengthCap g:ℝ)^2) :
    let w:ℝ:=E.width.val
    (38-w)*(13/10)+(ShortPrice.floor g:ℝ)<(∑ j∈Finset.univ\sites E,rimFlux D hb j)+flux d (heads E) (tail E) := by
  let z:=fun j=>scaled d (ownerAt D hb j);let t:=turn D hb;let c:=rimFlux D hb
  let K:=keepSet E.start E.width;let R:=restSet E.start E.width;let a:=E.start;let b:=finish a E.width
  let p:ℝ:=ShortPrice.price g;let jmp:=flux d (heads E) (tail E);let q:=fun j=>c j-p*t j
  have gp : 0<p := by cases g <;> norm_num [p,ShortPrice.price]
  have opts:=(bins a E.width (by rcases E.small with h|h <;> omega) (by rcases E.small with h|h <;> omega))
  have parts (w:Slot→ℝ) : (∑ j∈R,w j)+w (a-1)+w b=∑ j∈K,w j := by
    have h:=Finset.sum_erase_add _ w opts.1
    have l:=Finset.sum_erase_add _ w opts.2.1
    change (∑ j∈R,w j)+w b=_ at l
    change (∑ j∈K.erase (a-1),w j)+w (a-1)=∑ j∈K,w j at h
    linarith only [l,h]
  choose bin inside using fun j=>B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap j)
  have large (j:Slot) : 1<length (z j) := by
    have lo:=(radii D hb M coarse cap j).1;norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at lo;linarith only [lo]
  have reg (j:Slot) : (ShortPrice.straight g (bin j) (bin (j+1)):ℝ)≤q j := by
    obtain ⟨_,sign,lim⟩:=step D hb M cap large j
    have l:=DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.Price.edge_at (ShortPrice.price g) (b:=false) (t:=t j) (inside j) (inside (j+1)) (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 lim
    have cs:=Geometry.Basic.SignedAngle.cross_value (z j) (z (j+1));rw [sign] at cs
    dsimp [z,t,q,c,rimFlux,flux,ShortPrice.straight,p] at cs l ⊢;linarith only [cs,l]
  have jump : (ShortPrice.skip g (bin a) (bin b):ℝ)≤jmp-p*totalTurn E := by
    obtain ⟨p0,sign⟩:=original_turn M coarse cap E
    have l:=ShortPrice.charge g (inside a) (inside b) p0 (midpoint_cap M coarse cap E g short)
    have cs:=Geometry.Basic.SignedAngle.cross_value (z a) (z b)
    change Geometry.Basic.SignedAngle.value (z a) (z b)=totalTurn E at sign
    rw [sign] at cs
    dsimp [jmp,z,flux,heads,tail,a,b,p] at cs l ⊢;linarith only [cs,l]
  have plain (j:Slot) : (ShortPrice.scalar g:ℝ)≤q j := by
    apply le_trans _ (reg j);exact_mod_cast (ShortPrice.fees g (bin j) (bin (j+1))).1
  have near (j:Slot) : (((ShortPrice.adjacent g).get (bin j):ℚ):ℝ)≤q j ∧ (((ShortPrice.adjacent g).get (bin (j+1)):ℚ):ℝ)≤q j := by
    constructor <;> apply le_trans _ (reg j)
    · exact_mod_cast (ShortPrice.fees g (bin j) (bin (j+1))).2.1
    · exact_mod_cast (ShortPrice.fees g (bin j) (bin (j+1))).2.2.1
  have all:=Finset.sum_le_sum (s:=R) (fun j _=>plain j)
  rw [Finset.sum_const,nsmul_eq_mul] at all
  have early:=(near (a-1)).2;rw [opts.2.2.2] at early
  have late:=(near b).1
  have fee : (ShortPrice.joint g:ℝ)≤((ShortPrice.adjacent g).get (bin a):ℚ)+(ShortPrice.skip g (bin a) (bin b):ℝ)+((ShortPrice.adjacent g).get (bin b):ℚ) := by exact_mod_cast (ShortPrice.fees g (bin a) (bin b)).2.2.2.1
  have joint : (ShortPrice.joint g:ℝ)≤q (a-1)+q b+jmp-p*totalTurn E := by linarith only [early,late,jump,fee]
  have k:=parts q
  have price : ((38:ℝ)-E.width.val)*(13/10)+(ShortPrice.floor g:ℝ)=(14-(E.width.val:ℝ))*(ShortPrice.scalar g:ℝ)+(ShortPrice.joint g:ℝ)+p*(2*(3141592/1000000:ℝ)) := by
    rw [mode]
    have h := congrArg (fun v : ℚ => (v:ℝ)) (ShortPrice.budget g)
    push_cast at h
    exact h
  have count : (R.card:ℝ)+E.width.val=14 := by exact_mod_cast opts.2.2.1
  have ncount : (R.card:ℝ)=14-E.width.val := by linarith only [count]
  rw [ncount] at all
  have turns:=DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.rim_turns D hb M
  have angleSplit:=Finset.sum_sdiff (f:=t) (Finset.subset_univ (sites E))
  change (∑ j∈K,t j)+totalTurn E=∑ j,t j at angleSplit
  have pi : (3141592/1000000:ℝ)<Real.pi := by linarith only [Real.pi_gt_d6]
  have ang:=mul_lt_mul_of_pos_left (show 2*(3141592/1000000:ℝ)<(∑ j∈K,t j)+totalTurn E by linarith only [pi,turns,angleSplit]) gp
  change _ < (∑ j∈K,c j)+jmp
  rw [price];simp only [q,Finset.sum_sub_distrib,←Finset.mul_sum] at k
  dsimp only [q] at all joint
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at all
  linarith only [all,joint,k,ang]
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
