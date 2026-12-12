module

public import DiskCovering.N29.Lower.B17.K10.Zero.FiveAnnuli
public import DiskCovering.N29.Lower.B17.K10.TightWalletCertified
public import DiskCovering.N29.Lower.B17.K10.Twin.Exit
public import DiskCovering.N29.Lower.B17.K10.WordPatchExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim attained positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Adjacent Inner inner)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
structure Source (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17) (cover : covers n d r)
    extends toHighAnnuli : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.Received D Q hb cover where
  five_word : (origins D hb).card=0 →
    let C:=toHighAnnuli.toCoordinates
    ∃ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,∃ p : Central.Classification.SeventeenCentral.Catalog.Pose,∃ s b,width C.cumulative p=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i ∧
      (∀ j,width C.cumulative C.pose j=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i (perm s b j)) ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.dispatch C i ∧
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i≤1→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.fixed i=false) ∧ (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.ticket C.key i=false) ∧
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=3→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.ticket C.key i=false) ∧ (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.recorded i=true→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.ticket C.key (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.position i)=false) ∧
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key≤5→ recorded i=true→ticket C.key (position i)=false) ∧
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.complete=true→complete=true→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=5→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.recorded i=false ∧ recorded i=false) ∧
      ∃ U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.SourceCosts U C.key ∧
        (∀ row∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.bank,row.id≠i) ∧ (∀ row∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.bank,row.wallet.id=i→¬(∀ v∈row.phases,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.covered (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) v.2=false → DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.within U v.2)) ∧
        (∀ row∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.TightWallet.bank,row.row.wallet.id≠i)
  double_ears : (origins D hb).card=2 → DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Inner D Q → DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Adjacent D Q →
    let C:=toHighAnnuli.toCoordinates
    Twin.Classification.SeventeenTen.FanLength.ZeroSource.Dispatch C
  two_ear_matrices : (origins D hb).card=2 → DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Inner D Q → DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Adjacent D Q →
    let C:=toHighAnnuli.toCoordinates
    Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.Receives C
  fewer_ears : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Inner D Q → DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Adjacent D Q → (origins D hb).card≠2
  patches :
    let C:=toHighAnnuli.toCoordinates
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.Physical C
theorem original (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (A : Autonomous d mark r D.labels Q) (coarse : 10/49≤r) (hn : n=29) (full : Q=Finset.univ\positiveOwners d)
    (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.Received D Q hb cover)) :
    Nonempty (Source D Q hb cover):=by
  obtain ⟨V⟩:=stock
  refine ⟨⟨V,?_,?_,(fun ec inner adj=>Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.source _ M A coarse cap hn full inner adj ec),(fun inner adj=>Twin.Classification.SeventeenTen.FanLength.ZeroSource.excluded V.toCoordinates M A hn full coarse cap inner adj),DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.original _ M cap V.single⟩⟩
  swap
  · intro two inner adjacent;exact Twin.Classification.SeventeenTen.FanLength.ZeroSource.from_original _ M cap inner adjacent two
  intro none
  let G:=V.toReceived.toDelivered
  let C:=G.toCoordinates
  obtain ⟨i,p,s,b,e,w,src,early,common,joint,U,crossed,loc,area,mom,dir,sites,lo,universal⟩:=G.toGraded.toJointRows.original_direct none
  obtain ⟨fees,_⟩:=G.true_grade none p U loc
  have upper:=G.toGraded.no_nine none
  have high (h:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.recorded i=true):=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.physical e (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.position i) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.directory.2.2.2.1 i h) _ U cover.1 cap
    sites crossed area mom dir lo fees.whole_lower universal
  have low (small:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key≤5) (h:recorded i=true):=physical e (position i) (directory.2.2.2.2.1 i h) _ U cover.1 cap sites crossed area mom dir lo fees small
    (full_turn C.cumulative p (Finset.card_eq_zero.mp none)).2 universal (attained C p M cap U loc)
  refine ⟨i,p,s,b,e,w,src,early,common,fun k=>(joint k).2.2,high,low,?_,U,loc,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Direct.source_cost fees,
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.excluded_at e U sites crossed area mom lo M.covering.1 cap (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.original_moment C p M cap U loc),
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.PhaseWallet.lost e U sites crossed area mom lo M.covering.1 cap (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.original_moment C p M cap U loc),
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.TightWallet.rejected e U sites crossed area mom lo M.covering.1 cap (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.original_moment C p M cap U loc)⟩
  intro allH allF grade
  constructor
  · cases h:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.recorded i with
    | false=>rfl
    | true=>exfalso; exact Bool.false_ne_true ((high h).symm.trans (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.paid allH C.key (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.HighAnnuli.position i)))
  · cases h:recorded i with
    | false=>rfl
    | true=>exfalso; exact Bool.false_ne_true ((low grade.le h).symm.trans (paid allF C.key grade upper.1 (position i)))
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli
