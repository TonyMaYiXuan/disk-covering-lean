module

public import DiskCovering.N28.Lower.B17.Several.DoubleGrid.Coverage
public import DiskCovering.N28.Lower.B17.Several.DoubleGrid.Group00
public import DiskCovering.N28.Lower.B17.Several.DoubleGrid.Group01
public import DiskCovering.N28.Lower.B17.Several.DoubleGrid.Group02

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Double
open DoubleGrid.Double (Box W accepts arg box checkBoxRange checkBoxRange_sound checked_00 checked_01 checked_02 checked_03 checked_04 checked_05 checked_06 checked_07 checked_08 checked_09 checked_10 checked_11 enclosure mid right_sines)
open Root (upperRadius)
open DiskCovering.N28.Lower.B17.OneEar (Cell Angle r R S t next lowerBox upperBox legFee)
open B16.OwnerCaps.Radial.Grid (read num upperA)
open Minimality.ThreeFan (L)
open DiskCovering.N28.Lower.B17.RadialArc (edge)

private theorem allIntervals (i : Fin 12) : checkBoxRange (2048*i.val) 2048 = true := by
  fin_cases i
  · exact checked_00
  · exact checked_01
  · exact checked_02
  · exact checked_03
  · exact checked_04
  · exact checked_05
  · exact checked_06
  · exact checked_07
  · exact checked_08
  · exact checked_09
  · exact checked_10
  · exact checked_11

theorem accepted (b : Box) (a : Angle) : accepts b a := by
  have size : b.val < 22708 := b.isLt
  let i : Fin 12 := ⟨b.val / 2048, by omega⟩
  let j : Fin 2048 := ⟨b.val % 2048, by omega⟩
  have index : 2048*i.val+j.val=b.val := by dsimp [i,j]; omega
  have bound : 2048*i.val+j.val < DiskCovering.N28.Lower.B17.Several.DoubleData.size := index.symm ▸ b.isLt
  have check := checkBoxRange_sound _ _ (allIntervals i) j bound a
  have eq : (⟨2048*i.val+j.val, bound⟩ : Box) = b := Fin.ext index
  exact eq ▸ check

noncomputable section
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open DiskCovering.N28.Lower.B17.FanSpan (rotate rotate_next)
open B16.OwnerCaps.Radial (rad)
variable {d : Fin 28→Point} {C : BoundaryCycle d} (h : C.count=17) (a : Fin C.count) (hn : NormalizedCover d upperRadius)

private theorem feet (i : I) :
    double h a i≤(S (cell h a hn i):ℝ)+S (cell h a hn (i+2))+45538/100000 :=by
  let v:=cell h a hn
  have bound (j : I) : angle h a j≤(S (v j):ℝ)+S (v (j+1)):=by
    have l:=(DiskCovering.N28.Lower.B17.OneEar.cells hn (rotate h a j)).choose_spec
    have u:=(DiskCovering.N28.Lower.B17.OneEar.cells hn (rotate h a (j+1))).choose_spec
    have e:=B16.OwnerCaps.Radial.footprint_edge hn (rotate h a j)
    rw [rotate_next] at e
    exact e.trans (add_le_add l.2.2 u.2.2)
  have m : (S (v (i+1)):ℝ)≤22769/100000:=by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 (mid (v (i+1)))
  have r:=bound (i+1)
  rw [show i+1+1=i+2 by rw [add_assoc]; rfl] at r
  dsimp only [double];linarith only [bound i,r,m]

theorem crossing (k : Nat) (hl : 3≤k) (hh : k≤7) (i : I) (hm : i∈marks h a) (swap : Bool) :
    let v:=cell h a hn
    let j:=if swap then i+2 else i
    let m:=if swap then i else i+2
    (W k (v j):ℝ)≤cutCost h a hn i-(DoubleGrid.Double.slope:ℝ)*double h a i+DoubleGrid.Double.V k (v m) :=by
  let v:=cell h a hn
  obtain ⟨leg,x0,x1,_,ch,val⟩:=cut_geometry h a hn i hm
  let θ:=double h a i
  have run (j m : I) (turn : θ≤(S (v j):ℝ)+S (v m)+45538/100000)
      (chord : leg.squared=(rad C (rotate h a j)-rad C (rotate h a m))^2+
        4*(rad C (rotate h a j)*rad C (rotate h a m))*(Real.sin (θ/2))^2)
      (ev:cutCost h a hn i=rad C (rotate h a j)*rad C (rotate h a m)*Real.sin θ/2+(A-leg.area)) :
      (W k (v j):ℝ)≤cutCost h a hn i-(DoubleGrid.Double.slope:ℝ)*θ+DoubleGrid.Double.V k (v m) :=by
    let b:=box (v j) (v m)
    obtain ⟨l0,l,g,k0,u,y,cap,foot,prices⟩:=enclosure (v j) (v m)
    have rb (q:I):=(DiskCovering.N28.Lower.B17.OneEar.cells hn (rotate h a q)).choose_spec
    obtain ⟨t,lo,z,paid⟩:=edge_window leg (arg b 3) (arg b 4) (arg b 5) (arg b 6) DoubleGrid.Double.slope
      (by exact_mod_cast l0) (by exact_mod_cast k0)
      ((by exact_mod_cast l : (arg b 3:ℝ)≤r (v j)).trans (rb j).1)
      ((rb j).2.1.trans (by exact_mod_cast g)) ((by exact_mod_cast u : (arg b 5:ℝ)≤r (v m)).trans (rb m).1)
      ((rb m).2.1.trans (by exact_mod_cast y)) (by exact_mod_cast cap) x0 x1 chord
    have upper:(S (v j):ℝ)+S (v m)+45538/100000≤arg b 7:=by
      simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, b] using (Rat.cast_le (K := ℝ)).2 foot
    rcases accepted b t with no|no|yes
    · have dead:(arg b 7:ℝ)<DiskCovering.N28.Lower.B17.OneEar.t t:=by exact_mod_cast no
      linarith only [dead,turn,upper,lo]
    · have dead:(4:ℝ)<lowerBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) t:=by exact_mod_cast no
      linarith only [dead,z,leg.cap]
    · have quote:=prices ⟨k-3,by omega⟩
      simp only [Nat.sub_add_cancel hl] at quote
      have price:(W k (v j):ℝ)-DoubleGrid.Double.V k (v m)≤arg b 8:=by exact_mod_cast quote
      have threshold:=mul_le_mul_of_nonneg_left (right_sines t) (mul_nonneg l0 k0)
      have increased : arg b 8≤arg b 3*arg b 5*L (next t)/2+
          legFee (lowerBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) t)
          (upperBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) t)-DoubleGrid.Double.slope*next t:=by linarith only [yes,threshold]
      have line:(arg b 8:ℝ)≤((arg b 3*arg b 5*L (next t)/2+
          legFee (lowerBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) t)
          (upperBox (arg b 3) (arg b 4) (arg b 5) (arg b 6) t)-DoubleGrid.Double.slope*next t:ℚ):ℝ):=by exact_mod_cast increased
      push_cast at line
      rw [ev]
      dsimp only [θ] at *
      linarith only [price,line,paid]
  have span:=feet h a hn i
  cases swap
  · exact run i (i+2) span ch val
  · exact run (i+2) i (by linarith only [span]) (by rw [ch];ring)
      (by simpa only [mul_comm (rad C (rotate h a i)) (rad C (rotate h a (i+2)))] using val)
end
end DiskCovering.N28.Lower.B17.Several.Double
