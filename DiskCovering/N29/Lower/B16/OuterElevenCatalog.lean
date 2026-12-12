module

public import DiskCovering.N29.Lower.B16.OuterCover
public import DiskCovering.N29.Lower.B16.OuterElevenRoot
meta import DiskCovering.N29.Lower.B16.OuterCover
meta import DiskCovering.N29.Lower.B16.OuterElevenRoot

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Eleven
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_words : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Cover.complete 11 9312 codes=true:=
  DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Cover.complete_of_fast 11 9312 codes (by native_decide)
def Active {k:ℕ} [NeZero k] (g:Fin k→ℕ) (h:k=11) : Prop:=
  DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Cover.Retained input codes (fun i=>g ((finCongr h).symm i)) 9312

theorem physical {n k:ℕ} [NeZero k] {d:Fin n→Point} {mark:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d mark r}
    {hb:(positiveOwners d).card=16} {v o:Fin k→Fin n} (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (obs:OwnerAnnulus.Sixteen.Wide.Arcs.Observed W)
    (h:k=11) (hr:0≤r) (hu:r≤(Root.cap:ℝ)) : Active W.g h := by
  subst k
  change DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Cover.Retained input codes W.g _
  exact
    (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Cover.route W obs input codes all_words all_rows hr hu)
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Eleven
