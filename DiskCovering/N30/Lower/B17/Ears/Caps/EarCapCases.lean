module

public import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPosition
meta import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPosition

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.Caps.EarCapCases
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B18.Planar.B18Actual Rings.RingMesh Unmarked.Model.ZeroCutWords
open B15.PositiveCells.ShellFan (shellAt)
open Classification.EighteenFan.OuterPairs
open scoped Fin.NatCast

def clash (w:Code 11) (s:Fin 11) (q:Bool):Bool:=
  let m:=total (advance w) s q
  match w.ear with
  | none=>false
  | some (j,_)=>if j∈sites s q then decide ((q=true ∧ m=2) ∨ (q=false ∧ m=6))
    else decide (((q=true ∧ 2≤m) ∨ (q=false ∧ 7≤m)) ∧ m≤8)

def rejected (fs:Unmarked.ZeroTaxAtlas.Cells):Code 11→Bool:=
  let pairs:=chords fs
  fun w=>pairs.any fun (s,q)=>clash w s q

private theorem shell_order:∀(b s j:Fin 11) (d q:Bool),let p:Motion 11:=⟨b,d⟩
    j∈sites s q → ∃u:Fin 4,u.val≤width q ∧ p.site j=((first p s q).val+11+u.val:Nat):=by native_decide

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root)) (hk:P.size=11) (whole:originalBlock M.root=Q M.diagram)
local notation "D"=>M.diagram

theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=17) (ear:ears D=1) {fs:Unmarked.ZeroTaxAtlas.Cells} (p:Motion 11)
    {inside:Fin 13→Fin M.diagram.m} (N:Unmarked.ZeroTaxPhysical.Network M P hk p fs inside) {w:Code 11}
    (H:Synchronized M P hk p whole w):rejected fs w=false:=by
  cases found:rejected fs w with
  | false=>rfl
  | true=>
    obtain ⟨⟨s,q⟩,enter,hit⟩:=List.any_eq_true.mp found
    obtain ⟨t,tm,atS,atT⟩:=chord_mem enter
    let a:=first p s q
    have edge:=chord_at M P hk p N s q t tm atS atT
    have align:=rotate p s q (step M P hk whole) (advance w) H.steps
    have mix:=mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)
    apply False.elim
    apply DiskCovering.N30.Lower.B17.Ears.Caps.EarCapPosition.from_chord M P hk whole hm hb ear a q
      (by simpa only [B18.K10.B18Actual.TenCuts.vertex,add_zero] using edge)
    cases mark:w.ear with
    | none=>simp [clash,mark] at hit
    | some z=>
      obtain ⟨j,b⟩:=z
      by_cases localEar:j∈sites s q
      · left
        refine ⟨?_,?_⟩
        · rw [←align]
          simpa [clash,mark,localEar] using hit
        · intro W
          obtain ⟨_,port,one,site,_⟩:=H.location j b mark
          have isPort:port∈B18.Planar.B18Actual.RunGeometry.marked M P whole:=by rw [one];simp
          have two:jump M P whole port.1 port.2=2:=(Finset.mem_filter.mp isPort).2
          obtain ⟨u,le,eq⟩:=shell_order p.start s j p.back q localEar
          have shell:port.1=shellAt M P (a.val+11+u.val):=by
            rw [site,shellNumber M P hk]
            exact congrArg (Fin.cast hk.symm) eq
          obtain ⟨v,on,pure⟩:=Unmarked.ZeroMarkedCut.marked_port M P hk whole mix a q u le port shell two
          have bnd:total (step M P hk whole) a q≤M.diagram.B:=by
            have e:(q=true ∧ total (advance w) s q=2) ∨ (q=false ∧ total (advance w) s q=6):=by
              simpa [clash,mark,localEar] using hit
            rw [←align]
            rcases e with ⟨_,h⟩|⟨_,h⟩ <;> omega
          exact Unmarked.ZeroMarkedCut.ordinary M ear bnd W on pure
      · right
        have which:((q=true ∧ 2≤total (advance w) s q) ∨ (q=false ∧ 7≤total (advance w) s q)) ∧ total (advance w) s q≤8:=by
          simpa [clash,mark,localEar] using hit
        rw [align] at which
        exact ⟨which.1,which.2,Unmarked.ZeroMarkedCut.outside_pair M P hk whole mix p H s q j b mark localEar⟩

end
end DiskCovering.N30.Lower.B17.Ears.Caps.EarCapCases
