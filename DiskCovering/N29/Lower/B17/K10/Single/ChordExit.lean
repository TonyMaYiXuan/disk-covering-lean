module

public import DiskCovering.N29.Lower.B17.K10.Single.ChordData
public import DiskCovering.N29.Lower.B17.K10.Single.ChordWallet
public import DiskCovering.N29.Lower.B17.K10.Single.Nine
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordData
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordWallet
meta import DiskCovering.N29.Lower.B17.K10.Single.Nine

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner)
open Geometry.Basic (length length_nonneg length_sq vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral Zero.Classification.SeventeenTen.FanLength.ZeroSource Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open scoped BigOperators Classical

theorem shapes : ∀ i:Model,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.Physical.shape (entry i)=true:=by native_decide
def ticket (i:Model):DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.Physical.Model:=⟨entry i,Bool.and_eq_true_iff.mpr
  ⟨List.all_eq_true.mp paid_rows (entry i) (used i),shapes i⟩⟩

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

/-- Shortening the original shared deep edge makes the weighted 22-face budget
strictly smaller than the independent one-ear exterior lower bound. -/
theorem required_length (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (A:Autonomous d m r D.labels S)
    (M:CappedMinimum 29 n r d) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D S) (one:(origins D hb).card=1) (lo:5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤7)
    (extra:5<Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key) : (required C.key:ℝ)<length (vsub (scaled d (sites C 10)) (scaled d (sites C 11))) :=by
  obtain ⟨i,eq,req⟩:=selected C.key lo hi extra
  let k:=ticket i
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have lower:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleNine.weighted_nine M A C.patch hn coarse cap T pos one
  by_contra! short
  have mr : length (vsub (scaled d (sites C 10)) (scaled d (sites C 11)))≤(bound (entry i):ℝ):=short.trans (by exact_mod_cast req)
  have quad:=pow_le_pow_left₀ (length_nonneg _) mr 2;rw [length_sq] at quad
  have price : 0≤(rate (entry i):ℝ):=by exact_mod_cast (invoice i).2.1
  have pay := DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.Physical.total C A M hn coarse cap inner k eq T pos (by
    change (rate (entry i):ℝ)*sqDist (scaled d (sites C 10)) (scaled d (sites C 11))≤_
    exact mul_le_mul_of_nonneg_left quad price)
  linarith only [pay,lower]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord
