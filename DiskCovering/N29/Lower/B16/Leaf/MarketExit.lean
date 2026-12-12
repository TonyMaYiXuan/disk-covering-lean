module

public import DiskCovering.N29.Lower.B16.Leaf.MarketPhysical
public import DiskCovering.N29.Lower.B16.Leaf.MarketPath
public import DiskCovering.N29.Lower.B16.Leaf.MarketRoot

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (length)
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii turn)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1} {x y : Fin n}

private theorem ordinary_cell_paid (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (E : SmallFan D Q hb P x y) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (g : Bool) (j : Slot) (i k : Bin)
    (sv : Contains (cell i) (length (scaled d (ownerAt D hb j))))
    (sw : Contains (cell k) (length (scaled d (ownerAt D hb (j+1))))) :
    (threshold g false i k:ℝ)≤ordinaryBill E g T j :=
  ordinary_paid M coarse cap E T pos g j sv sw (all_cells g false i k)

private theorem jump_cell_paid (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (E : SmallFan D Q hb P x y) (G : Ledger E) (S : Short E)
    (g : Bool) (mode : E.width.val=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.ShortPrice.width g) (i k : Bin)
    (sv : Contains (cell i) (length (scaled d (heads E))))
    (sw : Contains (cell k) (length (scaled d (tail E)))) :
    (threshold g true i k:ℝ)≤jumpBill E g :=
  jump_paid M coarse cap E G S g mode sv sw (all_cells g true i k)

private theorem budget_contradiction (g : Bool) (size low quoted pay jump : ℝ)
    (enough : (leastShell g:ℝ)≤size) (pathSum : (minimum g:ℝ)≤low+quoted)
    (bill : low≤pay) (jumpBound : quoted≤jump)
    (signed : pay+jump+2*Real.pi*((slope g:ℝ)+(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g:ℝ))≤
      (22-size)*(13/10)+size*(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.unit g:ℝ)) : False := by
  have pass := (Rat.cast_lt (K:=ℝ)).mpr (arithmetic g)
  push_cast at pass
  have room : (22-size)*(13/10)+size*(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.unit g:ℝ)≤
      (22-(leastShell g:ℝ))*(13/10)+(leastShell g:ℝ)*(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.unit g:ℝ) := by
    have unit : (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.unit g:ℝ)≤13/10 := by cases g <;> norm_num [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.unit]
    nlinarith only [mul_nonneg (sub_nonneg.mpr enough) (sub_nonneg.mpr unit)]
  have bigger:=mul_le_mul_of_nonneg_right (show (3141592/1000000:ℝ)≤Real.pi by linarith only [Real.pi_gt_d6])
    (show 0≤2*((slope g:ℝ)+(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g:ℝ)) by cases g <;> norm_num [slope,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate])
  linarith only [pathSum,bill,jumpBound,signed,pass,bigger,room]

theorem exclude (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : SmallFan D Q hb P x y) (G : Ledger E) (S : Short E) (paid : MeasuredCost E) (g:Bool)
    (mode : E.width.val=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.ShortPrice.width g) (_shell : P.size=10 ∨ P.size=11) (enough : (leastShell g:ℝ)≤P.size) : False := by
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  choose b enc using fun j=>DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.cover (radii D hb M coarse cap j)
  have width' : E.width.val=width g := mode
  have same : stopAt g E.start=finish E.start E.width := by
    unfold stopAt finish;apply congrArg (E.start+·);rw [←width'];apply Fin.ext;simp [Nat.mod_eq_of_lt (show E.width.val<16 by omega)]
  have block : walk g E.start=Finset.univ\sites E := by simp [walk,sites,←width']
  let K:=Finset.univ\sites E
  have one (j:Slot) (_:j∈K) : (threshold g false (b j) (b (j+1)):ℝ)≤ordinaryBill E g T j :=
    ordinary_cell_paid M coarse cap E T pos g j (b j) (b (j+1)) (enc j) (enc (j+1))
  have jump := jump_cell_paid M coarse cap E G S g mode (b E.start) (b (finish E.start E.width))
    (enc E.start) (enc (finish E.start E.width))
  have pathSum:=path g E.start b;rw [same,block] at pathSum
  have bill:=Finset.sum_le_sum one
  have signed:=paid g T pos
  exact budget_contradiction g P.size _ _ _ _ enough pathSum bill jump signed

theorem residual (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : SmallFan D Q hb P x y) (G : Ledger E) (S : Short E) (paid : MeasuredCost E) (shell : P.size=10 ∨ P.size=11) :
    E.width.val=2 ∧ P.size=10 := by
  have two : E.width.val=2 := E.small.resolve_right (fun three =>
    exclude M coarse cap E G S paid true three shell (by change (10:ℝ)≤P.size;rcases shell with h|h <;> rw [h] <;> norm_num))
  exact ⟨two,shell.resolve_right (fun eleven=>exclude M coarse cap E G S paid false two shell (by rw [eleven];norm_num [leastShell]))⟩
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market
