module

public import DiskCovering.N30.Lower.B18.Planar.Deep.Projection

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenAngular
open Root (radius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Lenses.B18Actual.LensCells Fans.Window.B18Actual.FanMount Exact.Root.IntegerDifferenceClosure Planar.Deep.B18Actual.DeepProjection

def coarse (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) :=
  Caps.Force.B18Actual.CapForce.closed fs (Fans.B18Actual.FanChart.hintsAt fs r 0) (Caps.Force.B18Actual.CapForce.hints fs r 0)

def four (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) (s : Fin 10) : Planar.Radial.B18Actual.RadialSite.Four :=
  let a : Int:=(Fans.B18Actual.FanChart.prefix r s.val:Int)-1
  let wide:=K8.B18Actual.EightPath.reaches fs (36+s.val) 5
  let offsets:=(List.finRange 18).filterMap fun i=>if i.val∈wide then
    some (((i.val:Int)-a+9)%18-9) else none
  let l:=offsets.foldl min 0
  let h:=offsets.foldl max 0
  Fans.B18Actual.FanChart.cone s (a+l) a (Fans.B18Actual.FanChart.prefix r (s.val+1)) (a+h)

def permitted (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) :=
  let d:=coarse fs r
  let M:=Fans.Window.B18Actual.FanClosure.out d
  let rs:=rays r
  let forbid:=fun i mode=>forbidden fs M i mode rs
  (List.finRange 18).all (fun i=>decide (0≤Fans.Window.B18Actual.FanClosure.get d i i)) &&
    !((List.finRange 10).any fun i=>Planar.Radial.B18Actual.RadialSite.checkAt fs M (four fs r i)) &&
    !forbid 46 false && !forbid 47 false && !(forbid 46 true && forbid 47 true)

noncomputable section
section
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {fs : List (List Nat)} {hb : V.B=18}

theorem actual (T : K9.Shell.B18Actual.NineSource.Table V hb fs) (r : Fans.B18Actual.FanChart.Ring)
    (one : length (T.point 46)≤(Planar.B18Actual.ProtectedPair.nearRadius:ℝ) ∨ length (T.point 47)≤(Planar.B18Actual.ProtectedPair.nearRadius:ℝ))
    (first : length (T.point 46)≤(Planar.B18Actual.ProtectedPair.farRadius:ℝ)) (last : length (T.point 47)≤(Planar.B18Actual.ProtectedPair.farRadius:ℝ)) :
    permitted fs r=true := by
  obtain ⟨F,N,points,_,phase⟩:=network_original T
  let d:=coarse fs r
  let M:=Fans.Window.B18Actual.FanClosure.out d
  have valid : Fans.Window.B18Actual.FanClosure.Valid F.phase d:=Caps.Force.B18Actual.CapForce.valid F N phase _ _
  have bounds (i j : Fin 18) : (F.phase j-F.phase i)*1000000≤(matrixGet Lenses.B18Actual.LensWindows.scale M i j:ℝ):=by
    change _≤(matrixGet Lenses.B18Actual.LensWindows.scale (Fans.Window.B18Actual.FanClosure.out d) i j:ℝ)
    rw [Fans.Window.B18Actual.FanClosure.out,matrixOfFn_get]
    have ceiling : (Fans.Window.B18Actual.FanClosure.get d i j:ℝ)/1000≤(⌈(Fans.Window.B18Actual.FanClosure.get d i j:ℚ)/1000⌉:ℝ):=by
      exact_mod_cast Int.le_ceil ((Fans.Window.B18Actual.FanClosure.get d i j:ℚ)/1000)
    linarith only [valid i j,ceiling]
  have B : Bounds M (time F.phase):=by
    intro a b
    dsimp only [time,Lenses.B18Actual.LensCells.upper]
    push_cast
    linarith only [bounds a.pin b.pin]
  have deep (i : Nat) (mode : Bool) (size : length (T.point i)≤(Planar.Deep.B18Actual.DeepAngles.cap mode:ℝ)) :
      forbidden fs M i mode (rays r)=false:=by
    apply Planar.Deep.B18Actual.DeepProjection.permits F M B
    rw [points];exact size
  have both : (forbidden fs M 46 true (rays r) && forbidden fs M 47 true (rays r))=false:=by
    rcases one with small|small
    · rw [deep 46 true small];rfl
    · simp only [deep 47 true small,Bool.and_false]
  have shells : ((List.finRange 10).any (fun i=>Planar.Radial.B18Actual.RadialSite.checkAt fs M (four fs r i)))=false:=by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨s,_,charged⟩:=List.any_eq_true.mp h
    exact Planar.Radial.B18Actual.RadialSite.excludes_at F M bounds _ charged
  have hcap := Caps.Force.B18Actual.CapForce.at_table T r
  rw [Caps.Force.B18Actual.CapForce.possible] at hcap
  rw [← coarse] at hcap
  rw [permitted]
  dsimp only
  rw [hcap,shells,deep 46 false first,deep 47 false last,both];rfl
end

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P hk whole

include whole hb in
/-- Every original competing ten-shell disk survives the combined ordinary,
triangular-cap, three- or five-leg radial, and two protected-center angular gates. -/
theorem original_with_port (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (few : ears D≤1) :
    ∃tag : Option (Nat×Nat),W=Fans.B18Actual.FanChart.word (Planar.B18Actual.MeasuredRing.measured W tag) ∧
      ((tag=none) ↔ ears D=0) ∧
      (∀i h,tag=some (i,h) → ∃t : Fin 10,∃k : Fin (((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P hk whole).width) t),
        i=t.val ∧ h=k.val ∧ Caps.B18Actual.CapRead.marked W t k.val) ∧ permitted (Planar.Mesh.B18Actual.RawMesh.rows (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M P hk whole x y))
        (Planar.B18Actual.MeasuredRing.measured W tag)=true := by
  obtain ⟨tag,read,ea,atPort⟩:=Planar.B18Actual.MeasuredRing.original M P hk whole few
  obtain ⟨T,_,_,one,first,last⟩:=Planar.B18Actual.ProtectedPair.original M P hk whole hb x y hm pair edge
  exact ⟨tag,read,ea,atPort,actual T _ one first last⟩

include whole hb in
theorem original (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (few : ears D≤1) :
    ∃tag : Option (Nat×Nat),W=Fans.B18Actual.FanChart.word (Planar.B18Actual.MeasuredRing.measured W tag) ∧
      ((tag=none) ↔ ears D=0) ∧ permitted (Planar.Mesh.B18Actual.RawMesh.rows (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M P hk whole x y))
        (Planar.B18Actual.MeasuredRing.measured W tag)=true:=by
  obtain ⟨tag,read,ea,_,ok⟩:=original_with_port M P hk whole hb x y hm pair edge few
  exact ⟨tag,read,ea,ok⟩

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenAngular
