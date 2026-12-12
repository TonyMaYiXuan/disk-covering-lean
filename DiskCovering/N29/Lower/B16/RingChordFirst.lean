module

public import DiskCovering.N29.Lower.B16.RingChordWindow
public import DiskCovering.N29.Lower.B16.OuterTenKeys
public import DiskCovering.N29.Lower.B16.OuterCover
meta import DiskCovering.N29.Lower.B16.RingChordWindow
meta import DiskCovering.N29.Lower.B16.OuterTenKeys
meta import DiskCovering.N29.Lower.B16.OuterCover

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
def source97 : Fin 10→ℕ:=Outer.Book.Cover.atWord Outer.Book.Ten.codes (97:Fin 1652)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_check : feasibleWith source97 0 3=true ∧ feasibleWith source97 1 4=false:=by native_decide

theorem first_excluded {n:ℕ} {r:ℝ} {d:Fin n→Point} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
    {v o:Fin 10→Fin n} {hb:(positiveOwners d).card=16} (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (M:CappedMinimum 29 n r d) (hu:r≤(Root.cap:ℝ)) (address:W.g=source97) :
    v (W.perm 4)∉neighbors D.labels.1 (v (W.perm 1)):=by
  intro ed;have h:=under_chord W M hu ed
  rw [address,first_check.2] at h;contradiction
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow
