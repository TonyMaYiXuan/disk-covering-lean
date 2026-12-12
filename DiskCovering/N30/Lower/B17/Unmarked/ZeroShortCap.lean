module

public import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPosition

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroShortCap
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B18.Planar.B18Actual Rings.RingMesh Model.ZeroCutWords
open Ears.Caps.EarCapOriginal Ears.Caps.EarCapRing
open scoped Classical

def rejected (pairs : List (Fin 11×Bool)) (w : Code 11) :=
  pairs.any fun z=>z.2 && decide (total (advance w) z.1 true=2)

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (whole:originalBlock M.root=Q M.diagram)
local notation "D"=>M.diagram

theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=17) (none:ears D=0) {fs:DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells}
    (p:Motion 11) {inside:Fin 13→Fin M.diagram.m} (N:DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside)
    {w:Code 11} (H:Synchronized M P hk p whole w) : rejected (chords fs) w=false:=by
  cases result:rejected (chords fs) w with
  | false=>rfl
  | true=>
    obtain ⟨⟨s,q⟩,mem,checked⟩:=List.any_eq_true.mp result
    obtain ⟨yes,dist⟩:=Bool.and_eq_true_iff.mp checked
    change q=true at yes;subst q
    have dist':total (advance w) s true=2:=of_decide_eq_true dist
    obtain ⟨t,tm,atS,atT⟩:=chord_mem mem
    let a:=first p s true
    let i:=beginOwner M P whole a
    let m:=total (step M P hk whole) a true
    have edge:=chord_at M P hk p N s true t tm atS atT
    have align:=rotate p s true (step M P hk whole) (advance w) H.steps
    have amt:m=2:=align.symm.trans dist'
    let layout:Layout:=⟨⟨m,by omega⟩,Option.none,3⟩
    have compatible:legal layout:=Or.inl (Or.inl ⟨rfl,amt⟩)
    have mix:=mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)
    obtain ⟨f,j,L,R⟩:=adjacent_faces M P hk whole mix a true
    have edge':VoronoiAdjacent M.diagram.center (B18.K10.B18Actual.TenCuts.vertex M P hk a 0) (B18.K10.B18Actual.TenCuts.vertex M P hk a (3:Fin 11)):=by
      simpa only [B18.K10.B18Actual.TenCuts.vertex,B18.K10.B18Actual.TenCuts.site,add_zero,width,ite_true,a,Nat.cast_ofNat] using edge
    obtain ⟨W,h,aF,pF,pG,sG,sJ,bJ,fg,fj,gj,off,hi,count⟩:=
      DiskCovering.N30.Lower.B17.Unmarked.ZeroCutFaces.original_cut M P whole (Or.inr rfl) hk hm hb a (3:Fin 11) (Or.inr rfl)
        i m (by omega) (by omega) edge' f j L R
    obtain ⟨_,many⟩:=count
    have original:=Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_no_ear D hm.le hb none (M.diagram.rho_lt.trans radius_lt_upperRadius)
    have slots:Aligned M layout hb i:=by
      refine ⟨?_,by simp [layout]⟩
      intro z _ _ _
      exact original ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact False.elim (Ears.Caps.EarCapOriginal.excluded M hm hb mix layout compatible W f h j
      aF pF pG sG sJ bJ fg fj gj off hi many slots)

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroShortCap
