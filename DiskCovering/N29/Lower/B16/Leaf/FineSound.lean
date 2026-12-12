module

public import DiskCovering.N29.Lower.B16.Leaf.FineGrid
public import DiskCovering.N29.Lower.B16.Leaf.MarketPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Fine
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (length)
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Geometry.Circle.HarmonicCapTree
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii turn)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1} {x y : Fin n}

theorem consume {v w t:ℝ} {i j:Bin} {jump:Bool} {Goal:Prop}
    (accept : ∀ {V W T:Bounds},Contains V v → Contains W w → Contains T t → test jump i j V W T=true → Goal)
    (k:ℕ) {V W T:Bounds} (sv:Contains V v) (sw:Contains W w) (st:Contains T t) (ok:run jump i j V W T k=true) : Goal := by
  induction k generalizing V W T with
  | zero=>exact accept sv sw st ok
  | succ k ih=>
    rw [run,Bool.or_eq_true_iff] at ok;rcases ok with leaf|both
    · exact accept sv sw st leaf
    split at both
    · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
      exact (midpoint_cases st).elim (fun h=>ih sv sw h l) (fun h=>ih sv sw h r)
    · split at both
      · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
        exact (midpoint_cases sv).elim (fun h=>ih h sw st l) (fun h=>ih h sw st r)
      · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
        exact (midpoint_cases sw).elim (fun h=>ih sv h st l) (fun h=>ih sv h st r)

theorem ordinary_paid (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (E:SmallFan D Q hb P x y) (ori:Orientation D.labels) (pos:∀ f,0<tripleArea d (ori.val f)) (j:Slot)
    {i k:Bin} (l:Contains (box i) (length (scaled d (ownerAt D hb j)))) (r':Contains (box k) (length (scaled d (ownerAt D hb (j+1)))))
    (ck:check false i k=true) (s:Fin 7) :
    let v:=length (scaled d (ownerAt D hb j));let w:=length (scaled d (ownerAt D hb (j+1)))
    line (s.val+1) i v-line s.val k w≤ordinaryBill E false ori j ∧
    line (s.val+1) k w-line s.val i v≤ordinaryBill E false ori j := by
  obtain ⟨⟨R,loc⟩,hi,formula⟩:=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.ordinary_geometry M coarse cap E ori pos false j
  refine consume (jump:=false) (k:=54) (v:=length (scaled d (ownerAt D hb j))) (w:=length (scaled d (ownerAt D hb (j+1))))
    (t:=turn D hb j) (i:=i) (j:=k) ?_ l r' (show Contains ⟨0,1⟩ (turn D hb j) from ⟨by simpa using loc.turn0,by simpa using hi⟩) ck
  intro V W T a b c leaf
  have bounds:=edge_bounds a b i k s
  have price:=DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.leaf_sound (c:=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.rule false (ordinaryFee i k V W)) loc a b c leaf
  have sum : (ordinaryFee i k V W:ℝ)≤ordinaryBill E false ori j := by rw [formula];dsimp [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.rule] at price;linarith only [price]
  exact ⟨bounds.1.trans sum,bounds.2.trans sum⟩

theorem jump_paid (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (E:SmallFan D Q hb P x y) (G:Ledger E) (S:Short E) (two:E.width.val=2)
    {i k:Bin} (l:Contains (box i) (length (scaled d (heads E)))) (r':Contains (box k) (length (scaled d (tail E))))
    (ck:check true i k=true) :
    (minimum:ℝ)-line 7 i (length (scaled d (heads E)))-line 7 k (length (scaled d (tail E)))≤jumpBill E false := by
  obtain ⟨H,hi,formula⟩:=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.jump_geometry M coarse cap E G S false two
  refine consume (jump:=true) (k:=54) (v:=length (scaled d (heads E))) (w:=length (scaled d (tail E))) (t:=totalTurn E)
    (i:=i) (j:=k) ?_ l r' (show Contains ⟨0,3/2⟩ (totalTurn E) from ⟨by simpa using H.turn0,by simpa using hi⟩) ck
  intro V W T a b c leaf
  have bound:=jump_bound a b i k
  have paid:=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.test_sound H a b c (show DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market.test false (jumpFee i k V W) V W T=true from leaf)
  rw [formula];exact bound.trans paid
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Fine
