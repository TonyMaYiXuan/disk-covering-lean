module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket
open DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords Rings.RingMesh Unmarked.ZeroTaxPhysical Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.BareCollar
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Fin.NatCast
variable {k : Nat} [NeZero k]

def shellCell (s : Motion k) (j : Nat) : Cell :=
  {(s.site ((j+k-1:Nat):Fin k)).val,(s.site (j:Fin k)).val,(s.site ((j+1:Nat):Fin k)).val}

def fits (fs : Cells) (s : Motion k) (w : Code k) (r : Price) : Bool :=
  DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits w r && decide ((r.tip=0 ∨ shellCell s (r.tip-1)∈fs) ∧
    (r.baseTax:ℚ)/r.taxUnit≤debit (bare (find k fs)).val ∧ (r.collarTax:ℚ)/r.taxUnit≤joint (find k fs))

def accepted (cs : List Price) (fs : Cells) (s : Motion k) (w : Code k) := cs.any (fits fs s w)

noncomputable section
open scoped Classical BigOperators
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=k) (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

theorem tip_at (p s q : Motion k) (atSite : ∀j,q.site j=p.site (s.site j))
    {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk p fs inside)
    (r : Price) (cell : r.tip=0 ∨ shellCell s (r.tip-1)∈fs) : trueTip M P hk hb q r:=by
  intro t ht
  rcases cell with zero|cut
  · simp [MarkedEarRows.Price.tipFaces,zero] at ht
  by_cases zero:r.tip=0
  · simp [MarkedEarRows.Price.tipFaces,zero] at ht
  let j:=r.tip-1
  have listed:=List.mem_singleton.mp (show t∈[(DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k (j+k-1),DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k j,DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k (j+1))] by
    simpa only [MarkedEarRows.Price.tipFaces,ite_eq_right zero,j] using ht)
  subst t
  obtain ⟨f,fm,labels⟩:=N.original _ cut
  refine ⟨f,fm,?_⟩
  have center (v : ℕ) : Unmarked.ZeroLocal.addr M P hk hb q (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k v)=inside ((s.site (v:Fin k)).val:Fin 13):=by
    rw [N.shallow]
    change Unmarked.ZeroLocal.addr M P hk hb q (34+(v:Fin k).val)=_
    rw [Unmarked.ZeroLocal.rimName]
    exact congrArg P.vertex (congrArg (Fin.cast hk.symm) (atSite (v:Fin k)))
  simpa only [shellCell,j,Unmarked.ZeroLocal.names,Finset.image_insert,Finset.image_singleton,center] using labels

include hm whole in
theorem forbidden (sz : k=10 ∨ k=11) (S : Classification.OriginalShape.Shape M P) (one : ears D=1)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (cs : {xs : List Price // xs.all (check k)=true}) (shapes : cs.val.all (geometry (k:=k))=true)
    (p s q : Motion k) (atSite : ∀j,q.site j=p.site (s.site j)) {fs : Cells} {inside : Fin 13→Fin M.diagram.m}
    (N : Network M P hk p fs inside) (atlas : TrueAtlas k fs) (w : Code k) (mesh : Mesh M P hk hb q w) :
    accepted cs.val fs s w=false:=by
  cases yes:accepted cs.val fs s w with
  | false=>rfl
  | true=>
    obtain ⟨r,mem,on⟩:=List.any_eq_true.mp yes
    obtain ⟨sameWord,rest⟩:=Bool.and_eq_true_iff.mp on
    obtain ⟨cell,b,h⟩:=of_decide_eq_true rest
    have actual:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.same sameWord ▸ mesh
    have cut:=tip_at M P hk hb p s q atSite N r cell
    obtain ⟨geom,labels⟩:=of_decide_eq_true (List.all_eq_true.mp shapes r mem)
    have taxes:=Unmarked.ZeroTaxPhysical.pay M P hk p N atlas (by omega)
    have be:((r.baseTax:ℝ)/r.taxUnit)≤(debit (bare (find k fs)).val:ℝ):=by simpa using (Rat.cast_le (K := ℝ)).mpr b
    have he:((r.collarTax:ℝ)/r.taxUnit)≤(joint (find k fs):ℝ):=by simpa using (Rat.cast_le (K := ℝ)).mpr h
    exact (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarExit.excluded M P hk hb q r actual geom cut sz hm whole S one low labels
      (List.all_eq_true.mp cs.property r mem) (be.trans taxes.1) (he.trans taxes.2)).elim

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket
