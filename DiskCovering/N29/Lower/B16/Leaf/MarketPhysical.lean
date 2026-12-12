module

public import DiskCovering.N29.Lower.B16.Leaf.MarketRule
meta import DiskCovering.N29.Lower.B16.Leaf.MarketRule

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (cross length sqDist_pos vsmul vsub)
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii turn step)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1} {x y : Fin n}

theorem owner_foot (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (i:Slot) :
    beta B18.Classification.Eighteen.Chord.q (length (scaled d (ownerAt D hb i)))≤(halfFoot:ℝ) := by
  obtain ⟨c,h⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap i)
  exact (DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.Price.endpoint false h).trans (by exact_mod_cast halfFeet c)

theorem ordinary_geometry (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : SmallFan D Q hb P x y) (ori : Orientation D.labels) (pos : ∀ f,0<tripleArea d (ori.val f)) (g:Bool) (j:Slot)
    : let v:=length (scaled d (ownerAt D hb j));let w:=length (scaled d (ownerAt D hb (j+1)))
      let t:=turn D hb j;let L:=length (vsub (scaled d (ownerAt D hb j)) (scaled d (ownerAt D hb (j+1))))
      let f:=ordinary E j;let θ:=innerAngle d f
      (∃ R:ℝ,DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.Local 0 v w t L R θ (area ori d f)) ∧ t≤1 ∧
      ordinaryBill E g ori j=v*w*Real.sin t/2-(slope g:ℝ)*t-(area ori d f+(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g:ℝ)*θ) := by
  let v:=length (scaled d (ownerAt D hb j));let w:=length (scaled d (ownerAt D hb (j+1)))
  let t:=turn D hb j;let b:=length (vsub (scaled d (ownerAt D hb j)) (scaled d (ownerAt D hb (j+1))))
  let f:=ordinary E j;let θ:=innerAngle d f
  obtain ⟨R,l,z,u,angle,sine,law,paid,flux,up⟩:=ordinary_metrics M coarse cap E ori pos j
  have loc : DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.Local 0 v w t b R θ (area ori d f) := ⟨(Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1,
    (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).2,by simpa only [foot_scale,Rat.cast_zero,add_zero] using up,l,z,u,angle,sine,law,paid⟩
  have lt:=owner_foot (D:=D) (hb:=hb) M coarse cap j
  have rt:=owner_foot (D:=D) (hb:=hb) M coarse cap (j+1)
  have hi : t≤1 := by norm_num [halfFoot] at lt rt;linarith only [lt,rt,up]
  refine ⟨⟨R,loc⟩,hi,?_⟩
  change 2*rimFlux D hb j=v*w*Real.sin t at flux
  change rimFlux D hb j-(slope g:ℝ)*t-(area ori d f+(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g:ℝ)*θ)=_
  linarith only [flux]

theorem ordinary_paid (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : SmallFan D Q hb P x y) (ori : Orientation D.labels) (pos : ∀ f,0<tripleArea d (ori.val f)) (g:Bool) (j:Slot)
    {V W : Bounds} (sv : Contains V (length (scaled d (ownerAt D hb j)))) (sw : Contains W (length (scaled d (ownerAt D hb (j+1)))))
    {fee:ℚ} (ck : DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.run 0 (rule g fee) V W ⟨0,1⟩ 44=true) : (fee:ℝ)≤ordinaryBill E g ori j := by
  obtain ⟨⟨R,loc⟩,hi,formula⟩:=ordinary_geometry M coarse cap E ori pos g j
  have paid:=DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.run_sound loc 44 sv sw (show Contains ⟨0,1⟩ (turn D hb j) from
    ⟨by simpa using loc.turn0,by simpa using hi⟩) ck
  rw [formula];dsimp [rule] at paid;linarith only [paid]

theorem jump_geometry (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : SmallFan D Q hb P x y) (G : Ledger E) (S : Short E) (g:Bool) (mode : E.width.val=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.ShortPrice.width g)
    : let A:=scaled d (heads E);let B:=scaled d (tail E);let t:=totalTurn E
      Jump g (scaled d y) A (scaled d x) B t ∧ t≤3/2 ∧
        jumpBill E g=length A*length B*Real.sin t/2-(slope g:ℝ)*t-(signedArea E+(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g:ℝ)*parentAngle E) := by
  let A:=scaled d (heads E);let B:=scaled d (tail E);let Y:=scaled d y;let X:=scaled d x;let t:=totalTurn E
  have ab : heads E≠tail E := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((by native_decide : ∀ (s:Slot) (v:Fin 6),2≤v.val → s≠finish s v) _ _ (by rcases E.small with h|h <;> omega))
  have separated:=sqDist_pos (M.distinct.ne ab)
  have eq : sqDist A B=(B18.Classification.Eighteen.Chord.q:ℝ)^2*sqDist (d (heads E)) (d (tail E)) := by dsimp [A,B,scaled,sqDist,vsmul];ring
  have positive : 0<length (vsub A B) := Real.sqrt_pos.mpr (show 0<sqDist A B from eq.symm ▸ mul_pos (by norm_num [B18.Classification.Eighteen.Chord.q]) separated)
  obtain ⟨non,sig⟩:=original_turn M coarse cap E
  have val : Geometry.Basic.VectorAngle.angle A B=t := by rw [←Geometry.Basic.SignedAngle.abs_value,sig,abs_of_nonneg non]
  have foot:=footprint M coarse cap E
  have tariff : (extra g:ℝ)=2*((E.width.val:ℝ)-1)*(halfFoot:ℝ) := by rw [mode];cases g <;> norm_num [DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.ShortPrice.width,extra,halfFoot]
  have law:=DiskCovering.N29.Lower.Classification.AnnularPrice.sector_law A B;rw [val] at law
  have H : Jump g Y A X B t := ⟨G.metric,positive,non,val ▸ (Geometry.Basic.VectorAngle.angle_mem_Icc A B).2,tariff.symm ▸ foot,law,
    fun eq=>S.three (by simpa [eq,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.ShortPrice.width] using mode),
    fun eq h=>(S.two (by simpa [eq,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.ShortPrice.width] using mode) h).2.le⟩
  have l:=owner_foot (D:=D) (hb:=hb) M coarse cap E.start
  have r':=owner_foot (D:=D) (hb:=hb) M coarse cap (finish E.start E.width)
  have hi : t≤3/2 := by
    have domain:=H.foot
    change beta B18.Classification.Eighteen.Chord.q (length A)≤_ at l;change beta B18.Classification.Eighteen.Chord.q (length B)≤_ at r'
    cases g <;> norm_num [extra,halfFoot] at l r' domain <;> linarith only [l,r',domain]
  refine ⟨H,hi,?_⟩
  have fl:=Geometry.Basic.SignedAngle.cross_value A B;rw [sig] at fl
  change cross A B/2-(slope g:ℝ)*t-(signedArea E+(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Cluster.rate g:ℝ)*parentAngle E)=_
  rw [fl]

theorem jump_paid (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : SmallFan D Q hb P x y) (G : Ledger E) (S : Short E) (g:Bool) (mode : E.width.val=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.ShortPrice.width g)
    {V W : Bounds} (sv : Contains V (length (scaled d (heads E)))) (sw : Contains W (length (scaled d (tail E))))
    {fee:ℚ} (ck : run g fee V W ⟨0,3/2⟩ 44=true) : (fee:ℝ)≤jumpBill E g := by
  obtain ⟨H,hi,formula⟩:=jump_geometry M coarse cap E G S g mode
  have result:=run_sound H 44 sv sw (show Contains ⟨0,3/2⟩ (totalTurn E) from ⟨by simpa using H.turn0,by simpa using hi⟩) ck
  rw [formula];exact result

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market
