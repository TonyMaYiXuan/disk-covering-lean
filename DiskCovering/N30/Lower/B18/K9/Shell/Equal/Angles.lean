module

public import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Original

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualOriginal
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open Classification.EighteenFan.OuterPairs B16.StarFaceGeometry B15.PositiveCells.ShellFan Zero.B18Actual.NineDual Dual.B18Actual.NineDual DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualChart
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable (T : Marking M P hk 3 3) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

theorem empty_at (few : ears D≤1) (i : Fin 9) (h : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=0) :
    IsEmpty (Fin (width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val))):=by
  let s:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val
  have hsh : s = Classification.TwoFanTours.index hk T.base i := by simp [s, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell]
  refine ⟨fun j=>?_⟩
  rw [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word, ← hsh] at h
  rw [Planar.B18Actual.RunGeometry.sum_steps] at h
  have j0:=Finset.single_le_sum (s:=Finset.univ) (fun t _=>Nat.zero_le (jump M P whole s t)) (Finset.mem_univ j)
  rcases jump_shape M P whole few s j with ⟨one,_,_⟩|⟨two,_,_⟩ <;> omega

theorem not_on_atom (p : Fin 4) (u : Pose) (h : zeros T whole p u) (few : ears D≤1) (v : Fin 12)
    (live : iffRate p u v≠0) (k : Port M P whole) : siteAt T v∉(atom M P whole k.1 k.2).val:=by
  have atOwner (j : Fin M.diagram.B) : siteAt T v≠O D j:=fun e=>
    (mem_interiorSites.mp (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_interior T v)) (e.symm ▸ M.diagram.boundary.owner_boundary j)
  intro inside
  rw [(atom_incidence M P whole k.1 k.2).1] at inside
  simp only [Finset.mem_insert,Finset.mem_singleton] at inside
  rcases inside with atShell|left|right
  · by_cases rim : v.val<9
    · let i : Fin 9:=⟨v.val,rim⟩
      have tag:=shell_ok p u i (by simpa only [i,Fin.ofNat,Nat.mod_eq_of_lt v.isLt] using live)
      have nm : siteAt T v=P.vertex (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val):=by
        simp only [siteAt,dite_eq_left rim,Classification.TwoFanTours.vertex,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell,i]
        congr 2
        exact (Fin.cast_val_eq_self ⟨v.val, rim⟩).symm
      have same:=P.vertex.injective (nm.symm.trans atShell)
      have E:=empty_at T whole few i (h _ tag)
      exact E.false (same.symm ▸ k.2)
    · let d : Fin 3:=⟨v.val-9,by omega⟩
      have deep : siteAt T v=T.site d:=dite_eq_right rim
      exact (Finset.mem_sdiff.mp (T.site_deep d)).2 ((deep.symm.trans atShell).symm ▸ (Finset.mem_inter.mp (P.vertex_mem k.1)).2)
  · exact atOwner _ left
  · exact atOwner _ right

theorem turn_full (p : Fin 4) (u : Pose) (h : zeros T whole p u) (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (v : Fin 12) (live : iffRate p u v≠0) :
    (∑r : Fin 22,angleAt (siteAt T v) (actual T whole r))=2*Real.pi:=by
  have few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  have all:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.complete_angle T whole hm hb (by decide) few v
  have noport (k : Port M P whole) :
      angleAt (siteAt T v) (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inr (.inr (.inl k))))=0:=by
    change angleAt (siteAt T v) (atom M P whole k.1 k.2)=_
    simp only [angleAt,not_on_atom T whole p u h few v live k,dite_false]
  have noear (k : ↥(Planar.B18Actual.RunGeometry.marked M P whole)) :
      angleAt (siteAt T v) (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inr (.inr (.inr k))))=0:=by
    let f:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inr (.inr (.inr k)))
    have rank:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.rank_eq T whole (by decide) few (.inr (.inr (.inr k)))
    change (f.val∩interiorSites M.diagram.center).card=0 at rank
    have absent : siteAt T v∉f.val:=fun mem=>by
      have x:=Finset.mem_inter.mpr ⟨mem,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_interior T v⟩
      rw [Finset.card_eq_zero.mp rank] at x;exact Finset.notMem_empty _ x
    change angleAt (siteAt T v) f=_
    simp [angleAt,absent]
  simp only [Fintype.sum_sum_type,noport,noear,Finset.sum_const_zero,add_zero] at all
  rw [Fin.sum_univ_add (a:=13) (b:=9)]
  simpa only [actual,Fin.addCases_left,Fin.addCases_right,outside] using all

end
end DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualOriginal
