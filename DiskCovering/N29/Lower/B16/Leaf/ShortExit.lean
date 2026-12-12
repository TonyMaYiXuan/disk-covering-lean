module

public import DiskCovering.N29.Lower.B16.Leaf.ShortCharge

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Basic (length length_nonneg vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1} {x y : Fin n}

def jumpSquare (E : SmallFan D Q hb P x y) := sqDist (scaled d (heads E)) (scaled d (tail E))
def signedArea (E : SmallFan D Q hb P x y) := orient (scaled d y) (scaled d (heads E)) (scaled d (tail E))/2
def parentAngle (E : SmallFan D Q hb P x y) := B17.Bridge.Classification.SeventeenBridgeCorner.omega (scaled d y) (scaled d (heads E)) (scaled d x) (scaled d (tail E))

theorem area_floor (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : SmallFan D Q hb P x y) (G : Ledger E) (g : Bool) (mode : E.width.val=ShortPrice.width g)
    (h : jumpSquare E≤(ShortPrice.lengthCap g:ℝ)^2) : (ShortPrice.floor g:ℝ)<signedArea E := by
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have count:=G.count
  have faces:=D.incidences.face_count
  change D.labels.1.card+(positiveOwners d).card+2=2*n at faces
  have bound : (remains D x).card+E.width.val≤38 := by omega
  have nn : ((remains D x).card:ℝ)+(E.width.val:ℝ)≤38 := by exact_mod_cast bound
  have cost:=Finset.sum_le_sum (s:=remains D x) (fun f m=>DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap T pos M cap (Finset.mem_filter.mp m).1)
  rw [Finset.sum_const,nsmul_eq_mul] at cost
  have lower:=pay M coarse cap E g mode h
  have sum:=G.stokes T pos
  change (∑ f∈remains D x,area T d f)=_+flux d (heads E) (tail E)-signedArea E at sum
  change (38-(E.width.val:ℝ))*(13/10)+(ShortPrice.floor g:ℝ)<_ at lower
  linarith only [lower,sum,cost,nn]

structure Short (E : SmallFan D Q hb P x y) : Prop where
  two : E.width.val=2 → jumpSquare E≤25/4 → (51771/125000:ℝ)<signedArea E ∧ parentAngle E<Real.pi
  three : E.width.val=3 → 9<jumpSquare E

theorem short_exit (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : SmallFan D Q hb P x y) (G : Ledger E) : Short E := by
  constructor
  · intro two cut
    have lo:=area_floor M hn coarse cap E G false two (by norm_num [ShortPrice.lengthCap]; exact cut)
    norm_num [ShortPrice.floor] at lo
    refine ⟨lo,?_⟩
    by_contra! high
    have ceil:=G.metric.bounds.2;change parentAngle E<2*Real.pi at ceil
    have si:=Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤parentAngle E-Real.pi by linarith only [high]) (show parentAngle E-Real.pi≤Real.pi by linarith only [ceil])
    have hi : Real.sin (parentAngle E)≤0 := by rw [←sub_add_cancel (parentAngle E) Real.pi,Real.sin_add_pi];linarith only [si]
    let u:=length (vsub (scaled d (heads E)) (scaled d y));let v:=length (vsub (scaled d (tail E)) (scaled d y))
    have eq:=G.metric.area;change u*v*Real.sin (parentAngle E)=_ at eq
    have neg:=mul_nonpos_of_nonneg_of_nonpos (show 0≤u*v from mul_nonneg (length_nonneg _) (length_nonneg _)) hi
    change _<orient (scaled d y) (scaled d (heads E)) (scaled d (tail E))/2 at lo
    linarith only [eq,neg,lo]
  · intro three
    by_contra! cut
    have lo:=area_floor M hn coarse cap E G true three (by norm_num [ShortPrice.lengthCap]; exact cut)
    norm_num [ShortPrice.floor] at lo
    have lens:=G.metric.lens
    change 16*(signedArea E)^2≤jumpSquare E*(16-jumpSquare E) at lens
    have up : signedArea E≤2 := by nlinarith only [lens,sq_nonneg (jumpSquare E-8),sq_nonneg (signedArea E-2)]
    linarith only [up,lo]
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
