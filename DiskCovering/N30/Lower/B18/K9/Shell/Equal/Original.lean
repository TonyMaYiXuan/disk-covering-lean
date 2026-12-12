module

public import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Chart

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualOriginal
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open B16.StarFaceGeometry Ears.NinePath.Ring Zero.B18Actual.NineDual Dual.B18Actual.NineDual DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualChart DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualFacePrices
open scoped BigOperators Classical

private theorem label_bounds : (∀(i : Fin 13) (j : Fin 3),
    raw (Fin.castAdd 9 i) j=Fin.ofNat 21 (Classification.EighteenFan.Dominant.Triangle.face 3 3 i j).val) ∧
    (∀(i : Fin 9),raw (Fin.natAdd 13 i) 0=Fin.ofNat 21 i.val ∧
    raw (Fin.natAdd 13 i) 1=Fin.ofNat 21 (finRotate 9 i).val ∧
    raw (Fin.natAdd 13 i) 2=Fin.ofNat 21 (12+i.val)):=by decide +kernel

noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable (T : Marking M P hk 3 3) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

def site (v : Fin 21) : Fin M.diagram.m := if h:v.val<12 then siteAt T ⟨v.val,h⟩ else support T whole (Fin.ofNat 9 (v.val-12))
def actual (r : Fin 22) : M.diagram.Face := Fin.addCases (fun i : Fin 13=>DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl i))
  (fun i : Fin 9=>outside T whole i) r
def here (r : Fin 22) (j : Fin 3):=site T whole (raw r j)
def zeros (p : Fin 4) (u : Pose) := ∀i : Fin 9,tagged p u i=true → DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=0

theorem core_site (v : Fin 12) : site T whole (Fin.ofNat 21 v.val)=siteAt T v:=by
  have small : v.val<21:=by omega
  simp [site,Fin.ofNat,Nat.mod_eq_of_lt small,v.isLt]
theorem owner_site (v : Fin 9) : site T whole (Fin.ofNat 21 (12+v.val))=support T whole v:=by
  have small : 12+v.val<21:=by omega
  simp [site,Fin.ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt v.isLt]
theorem on_central (i : Fin 13) (j : Fin 3) :
    here T whole (Fin.castAdd 9 i) j = siteAt T (Classification.EighteenFan.Dominant.Triangle.face 3 3 i j):=by
  exact (congrArg (site T whole) (label_bounds.1 i j)).trans (core_site T whole _)
theorem on_rim (i : Fin 9) :
    here T whole (Fin.natAdd 13 i) 0=sharedShell T i ∧
    here T whole (Fin.natAdd 13 i) 1=sharedShell T (finRotate 9 i) ∧
    here T whole (Fin.natAdd 13 i) 2=support T whole i:=by
  obtain ⟨a,b,c⟩:=label_bounds.2 i
  exact ⟨(congrArg (site T whole) a).trans (core_site T whole (Classification.ThreeFan.shell i)),
    (congrArg (site T whole) b).trans (core_site T whole (Classification.ThreeFan.shell _)),
    (congrArg (site T whole) c).trans (owner_site T whole i)⟩

theorem mounted (few : ears D≤1) (r : Fin 22) :
    (∀j,here T whole r j∈(actual T whole r).val) ∧ Function.Injective (here T whole r):=by
  refine Fin.addCases (m:=13) (n:=9) ?_ ?_ r
  · intro i
    simp only [actual,Fin.addCases_left,on_central]
    refine ⟨DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.central_incident T whole i, ?_⟩
    have bound : ∀i : Fin 13,Function.Injective (Classification.EighteenFan.Dominant.Triangle.face 3 3 i):=by decide +kernel
    intro u v eq
    rw [on_central,on_central] at eq
    exact bound i (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_injective T eq)
  · intro i
    have arm:=outerArm T whole few i
    obtain ⟨a,b,c⟩:=on_rim T whole i
    simp only [actual,Fin.addCases_right]
    constructor
    · intro j
      fin_cases j <;> first | exact a.symm ▸ arm.right | exact b.symm ▸ arm.left | exact c.symm ▸ arm.vertex
    · intro v w eq
      match v, w with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => exact absurd (a.symm.trans (eq.trans b)) arm.xy.symm
      | ⟨0, _⟩, ⟨2, _⟩ => exact absurd (a.symm.trans (eq.trans c)) arm.zy.symm
      | ⟨1, _⟩, ⟨0, _⟩ => exact absurd (b.symm.trans (eq.trans a)) arm.xy
      | ⟨1, _⟩, ⟨2, _⟩ => exact absurd (b.symm.trans (eq.trans c)) arm.zx.symm
      | ⟨2, _⟩, ⟨0, _⟩ => exact absurd (c.symm.trans (eq.trans a)) arm.zy
      | ⟨2, _⟩, ⟨1, _⟩ => exact absurd (c.symm.trans (eq.trans b)) arm.zx

theorem coalesces (p : Fin 4) (u : Pose) (hm : M.diagram.m=30) (hb : M.diagram.B=18) (h : zeros T whole p u) (v : Fin 21) :
    site T whole (merged p u v)=site T whole v:=by
  by_cases inner:v.val<12
  · simp [merged,inner]
  let i:=Fin.ofNat 9 (v.val-12)
  have f : Fin.ofNat 21 (12+i.val)=v:=by
    apply Fin.ext
    have sm : v.val-12<9:=by omega
    simp [i,Fin.ofNat,Nat.mod_eq_of_lt sm,show 12+(v.val-12)=v.val by omega,Nat.mod_eq_of_lt v.isLt]
  rw [merged,ite_eq_right inner]
  by_cases active : tagged p u (finRotate 9 i)=true
  · simp only [show tagged p u (finRotate 9 (Fin.ofNat 9 (v.val-12)))=true from active,ite_true]
    rw [owner_site]
    conv_rhs => rw [←f]
    rw [owner_site]
    exact zero_owner T whole hb (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb) i (h _ active)
  · rw [ite_eq_right (show ¬tagged p u (finRotate 9 (Fin.ofNat 9 (v.val-12)))=true from active)]

def squared (v w : Fin 21):=TwoEars.Fan.Zero.sideSq D (site T whole v) (site T whole w)
theorem symmetric (v w : Fin 21) : squared T whole v w=squared T whole w v:=by
  dsimp only [squared,TwoEars.Fan.Zero.sideSq]
  rw [length_vsub_swap]
theorem physical_side (p : Fin 4) (u : Pose) (hm : M.diagram.m=30) (hb : M.diagram.B=18) (h : zeros T whole p u) (r : Fin 22) (j : Fin 3) :
    squared T whole (sideKey p u r j).1 (sideKey p u r j).2=
      TwoEars.Fan.Zero.sideSq D (here T whole r (j+1)) (here T whole r (j+2)):=by
  let v:=merged p u (raw r (j+1))
  let w:=merged p u (raw r (j+2))
  change squared T whole (min v w) (max v w)=_
  have eq : squared T whole v w=TwoEars.Fan.Zero.sideSq D (here T whole r (j+1)) (here T whole r (j+2))
    := by dsimp only [squared,v,w];rw [coalesces T whole p u hm hb h,coalesces T whole p u hm hb h];rfl
  rcases le_total v w with before|after
  · simpa only [min_eq_left before,max_eq_right before] using eq
  · rw [min_eq_right after,max_eq_left after,symmetric T whole w v];exact eq

end
end DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualOriginal
