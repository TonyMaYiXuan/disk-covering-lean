module

public import DiskCovering.N29.Lower.B16.Leaf.FineSound
public import DiskCovering.N29.Lower.B16.Leaf.FineRoot
public import DiskCovering.N29.Lower.B16.Leaf.MarketPath

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Fine
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Basic (length)
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii turn)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1} {x y : Fin n}

theorem exclude (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (E:SmallFan D Q hb P x y) (G:Ledger E) (S:Short E) (bill:MeasuredCost E) (two:E.width.val=2) (ten:P.size=10) : False := by
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  let a:=E.start
  let radius:=fun j:Slot=>length (scaled d (ownerAt D hb j))
  choose b enc using fun j=>cover (radii D hb M coarse cap j)
  let v:=fun j:Slot=>line (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.depthAt a j) (b j) (radius j)
  have ids:=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.levels false a
  have band : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.walk false a=Finset.univ\sites E := by simp [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.walk,sites,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.width,two,a]
  have ending : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.stopAt false a=finish E.start E.width := by
    unfold DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.stopAt finish;apply congrArg (E.start+·);apply Fin.ext;simpa [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.width] using two.symm
  have paid (j:Slot) (m:j∈DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.walk false a) : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.charge a j v≤ordinaryBill E false T j := by
    obtain ⟨k,h⟩:=ids.2.2.2 j m
    have use:=ordinary_paid M coarse cap E T pos j (enc j) (enc (j+1)) (all_cells false (b j) (b (j+1))) k
    cases z:DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.down a j
    · simp only [z,Bool.false_eq_true,ite_false] at h
      simp only [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.charge,z,Bool.false_eq_true,ite_false,v,h.1,h.2]
      exact use.2
    · simp only [z,ite_true] at h
      simp only [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.charge,z,ite_true,v,h.1,h.2]
      exact use.1
  have all:=Finset.sum_le_sum paid
  rw [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.cancellation,band] at all
  have start : v a=line 7 (b a) (radius a) := by simp [v,ids.1]
  have last : v (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.stopAt false a)=line 7 (b (finish E.start E.width)) (radius (finish E.start E.width)) := by
    calc
      _ = line 7 (b (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.stopAt false a)) (radius (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.stopAt false a)) := by
        change line (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.depthAt a (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.stopAt false a)) _ _=_
        simp only [ids.2.1,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.last,Bool.false_eq_true,ite_false]
      _ = _ := by rw [ending]
  have bottom : v (a+9)=0 := by rw [show v (a+9)=line 0 (b (a+9)) (radius (a+9)) by simp [v,ids.2.2.1],zero]
  rw [start,last,bottom,mul_zero,sub_zero] at all
  have jump:=jump_paid M coarse cap E G S two (enc a) (enc (finish E.start E.width)) (all_cells true (b a) (b (finish E.start E.width)))
  change (minimum:ℝ)-line 7 (b a) (radius a)-line 7 (b (finish E.start E.width)) (radius (finish E.start E.width))≤jumpBill E false at jump
  have supply:=bill false T pos;rw [ten] at supply
  norm_num only [Nat.cast_ofNat] at supply
  have lt := (Rat.cast_lt (K:=ℝ)).mpr arithmetic
  push_cast at lt
  have bigger:=mul_le_mul_of_nonneg_right (show (3141592/1000000:ℝ)≤Real.pi by linarith only [Real.pi_gt_d6])
    (show 0≤2*((slope false:ℝ)+(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate false:ℝ)) by norm_num [slope,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate])
  linarith only [all,jump,supply,lt,bigger]
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Fine
