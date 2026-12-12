module

public import DiskCovering.N30.Lower.B18.Planar.Phases.Paths
public import DiskCovering.N30.Lower.B18.K9.Shell.Balanced.Exit

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NinePhaseChart
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B17.Whole.Nine.NineAnnulus.Prices

structure Pose where
  third : Fin 3
  reverse : Bool
  deriving Inhabited, DecidableEq

def poses : List Pose := (List.finRange 3).flatMap (fun i=>[⟨i,false⟩,⟨i,true⟩])
def shell (p : Pose) := shift (Fin.ofNat 9 (3*p.third.val)) p.reverse
def widths (w : List Nat) (i : Fin 9) := w.getD i.val 0
def viewed (w : List Nat) (p : Pose) := List.ofFn (widths w ∘ shell p)
def rows (w : List Nat) := sourceFor 3 3 (neutral 0 0) (widths w)
def o (w : List Nat) (p : Pose) : Fin 18 := Fin.ofNat 18 («prefix» (widths w) (3*p.third.val+if p.reverse then 1 else 0))
def pin (w : List Nat) (p : Pose) := if p.reverse then o w p-1 else o w p

def vertex (w : List Nat) (p : Pose) (v : Nat) :=
  if v<18 then (shift (pin w p) p.reverse (Fin.ofNat 18 v)).val
  else if v<36 then own (shift (o w p) p.reverse (Fin.ofNat 18 (v-18))).val
  else if v<45 then rim (shell p (Fin.ofNat 9 (v-36)))
  else 45+(shift (if p.reverse then p.third-1 else p.third) p.reverse (Fin.ofNat 3 (v-45))).val

def image (w : List Nat) (p : Pose) (v : Nat) :=
  if v<48 then vertex w p v else
    let f:=(((rows (viewed w p))[v-48]?).getD []).map (vertex w p)
    48+((rows w).map List.toFinset).idxOf f.toFinset

def mounts (w : List Nat) (p : Pose) :=
  let src:=wireRows (rows (viewed w p))
  let dst:=wireRows (rows w)
  let names:=Array.ofFn (fun i : Fin 88=>image w p i.val)
  src.all (fun e=>decide (e.1<88 ∧ e.2<88 ∧ (names.getD e.1 99,names.getD e.2 99)∈dst))

theorem legs (w : List Nat) (p : Pose) (ok : mounts w p=true) (e : Nat×Nat)
    (edge : e∈wireRows (rows (viewed w p))) : (image w p e.1,image w p e.2)∈wireRows (rows w) := by
  obtain ⟨a,b,both⟩:=of_decide_eq_true (List.all_eq_true.mp ok e edge)
  simpa [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,a,b] using both

theorem at_pin (w : List Nat) (p : Pose) (i : Fin 18) : image w p i.val=(shift (pin w p) p.reverse i).val := by
  simp [image,vertex,show i.val<48 by omega,i.isLt,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]

noncomputable section

theorem frame {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    (w : List Nat) (p : Pose) (A : Table V hb (rows w)) (ok : mounts w p=true) :
    Nonempty (Lenses.B18Actual.LensWindows.Frame V.rho (rows (viewed w p))) := by
  let s:=A.start+pin w p
  obtain ⟨x,h,lo,hi⟩:=Planar.B18Actual.OriginalAngle.ordered_max V hb s p.reverse
  let z:=fun v=>Planar.B18Actual.OriginalAngle.mirror p.reverse (A.point (image w p v))
  have points (i : Fin 18) : z i.val=boundaryPoint (x i):=by
    dsimp only [z];rw [at_pin,A.pin_point]
    have same : A.pinIndex (shift (pin w p) p.reverse i)=(Planar.B18Actual.OriginalAngle.shift s p.reverse i).cast hb.symm:=by
      unfold NineSource.Table.pinIndex Planar.B18Actual.OriginalAngle.shift shift s
      cases p.reverse <;> simp <;> abel
    rw [same];exact h i
  refine ⟨⟨⟨z,?_,?_,?_⟩,x,points,lo,hi⟩⟩
  · intro e leg;dsimp only [z];rw [Planar.B18Actual.OriginalAngle.mirror_dist];exact A.wire_bound (image w p e.1,image w p e.2) (legs w p ok e leg)
  · intro i;rw [points];exact boundaryPoint_sqNorm _
  · dsimp only [z];simp_rw [at_pin]
    exact (K10.B18Actual.TenFaceMap.floor A).trans_eq (congrArg (fun u : ℝ=>(1/2)*u)
      (circulation (pin w p) p.reverse (fun j=>A.point j.val)).symm)

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NinePhaseChart
