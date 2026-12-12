module

public import DiskCovering.N29.Lower.B18.FanTwoRun
public import DiskCovering.N29.Lower.B18.PortPaid

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.FanTwo
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost
open scoped BigOperators Classical
noncomputable section
theorem row_impossible {n : ℕ} (row : Fin 37) (ok : verified row=true) (d : Fin n→Point) (o : Fin 9→Fin n)
    (eq : role row=duplicates o) (range : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (demand : Real.pi-((9+(duplicates o).card:ℕ):ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))/
      (multiplicity (duplicates o) i:ℝ))
    (w : Fin 9→Point) (z : Node→Point) (wind : (∑ i,turn w i)=2*Real.pi) (hw : ∀ i,0<length (w i))
    (lim : ∀ i,|turn w i|≤(capAt o i:ℝ)) (tipEq : ∀ i,z (tip i)=anchor (w i))
    (rods : ∀ e : Fin 60,sqDist (z (edgesFor (labelFor 2) e).1) (z (edgesFor (labelFor 2) e).2)≤rodCap d o e)
    (stepCap : ∀ i,|turn w i|≤step (radial (d (o i)))+step (radial (d (o (finRotate 9 i))))) : False :=
  impossibleFor _ _ _ ok d o eq range demand w z wind hw lim tipEq rods stepCap

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.FanTwo
