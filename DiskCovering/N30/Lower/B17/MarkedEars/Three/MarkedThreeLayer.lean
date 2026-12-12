module

public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeWindow

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer
open Caps.MarkedCapMarket DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows Unmarked.ZeroTaxAtlas Unmarked.ZeroTaxPhysical Rings.RingMesh
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B17.BareCollar DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
variable {k : Nat} [NeZero k]

def reversible (w : Code k) := decide (advance w 0=2) && twoWays w
def available (fs : Cells) (s : Motion k) (w : Code k) (r : Price):=
  fits fs s w r || (reversible w && fits fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s) w r)
def atPrice (table : List Price) (fs : Cells) (s : Motion k) (w : Code k) :=
  ((index table).getD (spelling w) []).any (fun i=>table.toArray[i]?.any (available fs s w))
def certified (tab : List Price) := tab.all fun r=>DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.check k r && DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.geometry (k:=k) r

noncomputable section
open scoped Classical BigOperators
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=k) (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb whole in
theorem forbidden (sz:k=10 ∨ k=11) (S : Classification.OriginalShape.Shape M P) (one : ears D=1)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (p q s : Motion k) (sites:∀j,q.site j=p.site (s.site j))
    {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk p fs inside) (atlas : TrueAtlas k fs)
    (w : Code k) (sync:Synchronized M P hk q whole w) (tag:w.ear=some (0,0))
    (table : List Price) (checked:certified (k:=k) table=true) :
    atPrice table fs s w=false:=by
  have certifiedPrice:table.all (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.check k)=true:=List.all_eq_true.mpr fun r mem=>
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r mem)).1
  have geometry:table.all (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.geometry (k:=k))=true:=List.all_eq_true.mpr fun r mem=>
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r mem)).2
  let cs : {a:List Price//a.all (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.check k)=true}:=⟨table,certifiedPrice⟩
  have drop (a u : Motion k) (relate : ∀j,u.site j=p.site (a.site j))
      (net : Mesh M P hk hb u w) (r : Price) (mem:r∈table) (yes:fits fs a w r=true) : False:=by
    have paid : accepted table fs a w=true:=List.any_eq_true.mpr ⟨r,mem,yes⟩
    have no:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.forbidden M P hk hm hb whole sz S one low cs geometry p a u relate N atlas w net
    change accepted table fs a w=false at no
    rw [paid] at no;contradiction
  cases paid:atPrice table fs s w with
  | false=>rfl
  | true=>
    exfalso
    obtain ⟨i,_,data⟩:=List.any_eq_true.mp paid
    cases row:table.toArray[i]? with
    | none=>simp [row] at data
    | some r=>
      have e:available fs s w r=true:=by simpa only [row,Option.any_some] using data
      have mem:=Caps.MarkedCapField.in_bank row
      rcases Bool.or_eq_true_iff.mp e with yes|other
      · exact drop s q sites (Rings.RingMesh.mesh M P hk hb q whole sync one.le) r mem yes
      obtain ⟨hrefl,yes⟩:=Bool.and_eq_true_iff.mp other
      obtain ⟨two,symm⟩:=Bool.and_eq_true_iff.mp hrefl
      have same:=Caps.MarkedCapField.refl_eq w tag symm
      have net:Mesh M P hk hb (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip q) w:=
        same ▸ (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.original M P hk hm hb whole one q w tag sync (of_decide_eq_true two)).2
      exact drop (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s) (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip q)
        (fun j=>by rw [DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.site_flip,DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.site_flip,sites]) net r mem yes

end
end DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer
