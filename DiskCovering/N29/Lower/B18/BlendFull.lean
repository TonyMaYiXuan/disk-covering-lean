module

public import DiskCovering.N29.Lower.B18.BlendRun
public import DiskCovering.N29.Lower.B18.BlendFirstExit
meta import DiskCovering.N29.Lower.B18.BlendRun
meta import DiskCovering.N29.Lower.B18.BlendFirstExit

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Bank
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators Classical

theorem all_gram_prices_checked : allSources=true := by native_decide
theorem all_sextics_checked : allCoefficients=true := by native_decide

noncomputable section
def pricedCase {n : ℕ} (F : FaceSet n) (S : Finset (Fin n)) (x y : Fin n) (o : Fin 9→Fin n) : Prop :=
    (F.filter (fun f => f⊆S)).card=0 ∧ ((starOnly F x y).card=4 ∨ (starOnly F y x).card=4) ∧
    ∀ i,o i≠o (finRotate 9 i)

theorem exclude {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a)
    {x y : Fin n} (cut : DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.First.Cuts d (onBlock D.labels.1 Q) (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v o x y)
    (noEar : ((onBlock D.labels.1 Q).filter (fun f => f⊆DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)).card=0)
    (four : (starOnly (onBlock D.labels.1 Q) x y).card=4) (distinct : ∀ i,o i≠o (finRotate 9 i)) : False := by
  obtain ⟨j,w,z,_,_,wind,hw,lim,out,legs,ranges,stepCap,_⟩ := cut noEar four distinct
  let o' := o ∘ perm j
  have inj := (owner_injective D L W hu P G distinct).comp (perm j).injective
  have owner (i) : o' i∈positiveOwners d := P.2.2.1 _
  have nr (i) : o' i≠o' (finRotate 9 i) := inj.ne ((show ∀ i : Fin 9,i≠finRotate 9 i by native_decide) i)
  exact full_sound all_gram_prices_checked all_sextics_checked d o' nr w z wind hw lim out ranges legs
    (fun i => owner_range L hu _ (owner i)) (owner_demand L hu hb o' owner inj) stepCap

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Bank
