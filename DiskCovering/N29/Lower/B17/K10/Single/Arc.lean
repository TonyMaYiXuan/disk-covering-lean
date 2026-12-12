module

public import DiskCovering.N29.Lower.B17.K10.Single.ArcData
public import DiskCovering.N29.Lower.B17.K10.Single.PairTurns

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Arc
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot length_sq sqNorm)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource K11.Classification.SeventeenEleven.Ear
open B17Unit22.SecondFrontier DiskCovering.N29.Lower.Exact.CirclePhaseSupport Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}
theorem original (A:Drawn C) (W:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding A.frame C) (M:CappedMinimum 29 n r d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) {j k:Slot10} {f g:Core}
    (left:deepSide C j f) (right:deepSide C k g) (h:Fin 5) (at':k=j+((step h).val:Slot10)) :
    (let p:=bank.get h
     let x:=A.V (crossNode j)
     let y:=A.V (crossNode k);
     -(p.cosine:ℝ)*dot x y-(p.sine:ℝ)*cross x y≤((q-2:ℚ):ℝ)^2*(p.intercept:ℝ)) := by
  let p:=bank.get h;let x:=A.V (crossNode j);let y:=A.V (crossNode k)
  obtain ⟨u,lo,hi,rot⟩:=windows A W M coarse cap left right (step h) (by dsimp [step];omega) at'
  obtain ⟨check,pLo,pHi⟩:=valid h
  have a:(p.lo:ℝ)≤u:=by rw [show p.lo=_ from pLo];push_cast;exact lo
  have b:u≤(p.hi:ℝ):=by rw [show p.hi=_ from pHi];push_cast;exact hi
  have q2:sqNorm x=((q-2:ℚ):ℝ)^2:=by
    rw [←length_sq,(A.crosses j f left).1];norm_num [B17Unit22.SecondFrontier.boundary,q,B17Unit22.DeepCircle.Q]
  have xy : rotatePoint u x=y:=rot
  have same : dot x y=Real.cos (2*Real.pi*u)*sqNorm x ∧ cross x y=Real.sin (2*Real.pi*u)*sqNorm x:=by
    rw [←xy];dsimp [rotatePoint,dot,cross,sqNorm];constructor <;> ring
  have slope:=mul_le_mul_of_nonneg_right (DiskCovering.N29.Lower.Exact.CirclePhaseSupport.support p check a b) (by rw [q2];positivity : 0≤sqNorm x)
  change -(p.cosine:ℝ)*dot x y-(p.sine:ℝ)*cross x y≤_
  rw [same.1,same.2,←q2];linarith only [slope]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Arc
