module

public import DiskCovering.N30.Lower.B18.Lenses.Cells

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensDisk
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.N30.Lower.B18.Lenses.B18Actual.PairLens Pair.B18Actual.PairLens DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensCells Exact.Root.IntegerDifferenceClosure

def contacts (fs : List (List Nat)) (l : Lens) :=
  let reachable:=K8.B18Actual.EightPath.reaches fs l.site l.legs
  decide (l.first.pin.val∈reachable ∧ l.last.pin.val∈reachable)

def checked (fs : List (List Nat)) (w : Motif) (t : Tree) :=
  let M:=DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.closed fs
  (contacts fs w.left && contacts fs w.right) &&
    (decide (w.left.site∈K8.B18Actual.EightPath.reaches fs w.right.site w.cost) && t.check M w (root M w))

noncomputable section
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {hB : V.B=18} {fs : List (List Nat)}

theorem from_frame (F : DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.Frame V.rho fs) (w : Motif) (t : Tree) (pass : checked fs w t=true) : False := by
  obtain ⟨contacts',others⟩:=Bool.and_eq_true_iff.mp pass
  obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp contacts'
  obtain ⟨cost,body⟩:=Bool.and_eq_true_iff.mp others
  let x:=F.phase
  have pins:=F.pins
  have windows:=DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.frame_bounds (V:=V) F
  let clock:=time x
  have physical : Bounds (DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.closed fs) clock:=by
    intro a b
    have win:=windows a.pin b.pin
    dsimp [clock,time,upper]
    push_cast
    linarith only [win]
  have endpoint (e : End) : F.measure.point e.pin.val=boundaryPoint (x e.pin+(e.turns:ℝ)):=by
    rw [boundaryPoint_int_shift,pins]
  have charge (k : Nat) : (k:ℝ)*V.rho≤(k:ℝ)*upperRadius:=
    mul_le_mul_of_nonneg_left (V.rho_lt.trans radius_lt_upperRadius).le (by positivity)
  have actual (l : Lens) (hits : contacts fs l=true) :
      At (F.measure.point l.site) (mid clock l) (half clock l) ((l.legs:ℝ)*upperRadius) := by
    obtain ⟨lo,hi⟩:=of_decide_eq_true hits
    have positive : mid clock l+half clock l=x l.last.pin+(l.last.turns:ℝ):=by
      dsimp [mid,half,width,clock,time];ring
    have negative : mid clock l-half clock l=x l.first.pin+(l.first.turns:ℝ):=by
      dsimp [mid,half,width,clock,time];ring
    exact lens_on F.measure V.radius_nonneg hi lo (charge l.legs) (positive.symm ▸ endpoint l.last) (negative.symm ▸ endpoint l.first)
  have short:=K8.B18Actual.EightPath.distance F.measure V.radius_nonneg w.right.site w.cost w.left.site
    (of_decide_eq_true cost)
  let model : Realized clock w:=⟨F.measure.point w.left.site,F.measure.point w.right.site,actual w.left left,
    actual w.right right,short.trans (charge w.cost)⟩
  exact tree_sound physical w model t _ (root_fits physical w) body

theorem original (T : K9.Shell.B18Actual.NineSource.Table V hB fs) (w : Motif) (t : Tree) (pass : checked fs w t=true) : False := by
  obtain ⟨F⟩:=DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.from_table T
  exact from_frame (V:=V) F w t pass

theorem reflected (T : K9.Shell.B18Actual.NineSource.Table V hB (Caps.B18Actual.CapMirror.faces fs)) (w : Motif) (t : Tree)
    (pass : checked fs w t=true) : False := by
  obtain ⟨F⟩:=DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.reflected_table T
  exact from_frame (V:=V) F w t pass

end
end DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensDisk
