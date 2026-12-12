module

public import DiskCovering.N30.Lower.B18.Lenses.Disk
public import DiskCovering.N30.Lower.B18.Lenses.Offer

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensSearch
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensCells DiskCovering.N30.Lower.B18.Lenses.B18Actual.PairLens Pair.B18Actual.PairLens DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Exact.Root.IntegerDifferenceClosure

def direct (M : Matrix) (w : Motif) (b : Box) : Option Tree := do
  let low:=bottom M w b
  let high:=top M w b
  if high<low then return .empty
  let n:=low/2000000
  let separation:=(min (low-n*2000000) ((n+1)*2000000-high)).toNat/2000
  let l←DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensGrid.offer (b.low.toNat/1000) separation w.left.legs
  let r←DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensGrid.offer (b.bottom.toNat/1000) separation w.right.legs
  if leafQuotes M w b l.value r.value n then return .offer l r n
  none

def search (M : Matrix) (w : Motif) : Nat→Box→Option Tree
  | 0,b=>direct M w b
  | d+1,b=>match direct M w b with
    | some t=>some t
    | none=>do
      if b.high-b.low≥b.top-b.bottom then
        let k:=(b.low+b.high)/2
        if k=b.low then none else
          return .cutL k (←search M w d {b with high:=k}) (←search M w d {b with low:=k})
      else
        let k:=(b.bottom+b.top)/2
        if k=b.bottom then none else
          return .cutR k (←search M w d {b with top:=k}) (←search M w d {b with bottom:=k})

def cycle (fs : List (List Nat)) :=
  let M:=DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.closed fs
  (List.finRange 18).any (fun i=>decide (matrixGet DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.scale M i i<0))

def check (fs : List (List Nat)) (w : Motif) :=
  let M:=DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.closed fs
  let b:=root M w
  (DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensDisk.contacts fs w.left && DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensDisk.contacts fs w.right) &&
    (decide (w.left.site∈K8.B18Actual.EightPath.reaches fs w.right.site w.cost) &&
      match search M w 4 b with
      | some t=>t.check M w b
      | none=>false)

noncomputable section
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {fs : List (List Nat)}

theorem cycle_sound (F : DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.Frame V.rho fs) (bad : cycle fs=true) : False := by
  obtain ⟨i,_,paid⟩:=List.any_eq_true.mp bad
  have neg : matrixGet DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.scale (DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.closed fs) i i<0:=of_decide_eq_true paid
  have negR : (matrixGet DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.scale (DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.closed fs) i i:ℝ)<0:=by exact_mod_cast neg
  have h:=DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.frame_bounds (V:=V) F i i
  linarith only [negR,h]

theorem sound (F : DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.Frame V.rho fs) (w : Motif) (ok : check fs w=true) : False := by
  obtain ⟨rod,rest⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨cost,tree⟩:=Bool.and_eq_true_iff.mp rest
  let M:=DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.closed fs
  let b:=root M w
  cases h : search M w 4 b with
  | none=>
    have h' : search (DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.closed fs) w 4 (root (DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.closed fs) w)=none:=h
    rw [h'] at tree
    exact Bool.false_ne_true tree
  | some t=>
    have h' : search (DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.closed fs) w 4 (root (DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.closed fs) w)=some t:=h
    rw [h'] at tree
    exact DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensDisk.from_frame (V:=V) F w t (Bool.and_eq_true_iff.mpr ⟨rod,Bool.and_eq_true_iff.mpr ⟨cost,tree⟩⟩)

end
end DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensSearch
