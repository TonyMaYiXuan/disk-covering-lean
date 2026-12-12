module

public import DiskCovering.N30.Lower.B17.Base16.Geometry195
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs.Chain
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B18.Terminal Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
variable (T : Three M R rev)
local notation "Z" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb
local notation "v" => fun j : ℕ=>R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev
local notation "r₀" => optimalRadius M.count
def tail (u : Site) : Point:=if u.val<70 then DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.interiorPoints M R K u else
  if u.val<73 then originalCenter M (T.tip ⟨(u.val-70)%3,Nat.mod_lt _ (by decide)⟩)
  else originalWitness M (T.face ⟨(u.val-73)%3,Nat.mod_lt _ (by decide)⟩)
def place := circleChart M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (tail M R K T)
theorem within (u : Site) (small : u.val<70) : place M R K hb T u=Z u:=by simp only [place,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points,circleChart,tail,ite_eq_left small]

theorem new_faces :
    (∀u∈newRods,valuation (place M R K hb T) (formRod u)≤8*r₀^2) ∧
    (core.map (fun t=>valuation (place M R K hb T) (triangle t))).sum=
      ((List.ofFn T.face).map (fun e=>8*B15.PositiveCells.OriginalRows.originalArea M e)).sum:=by
  let z := place M R K hb T
  have size:=R.size
  have coord (j : ℕ) (small : j<8) : z (node (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellNode j))=placed M rev (v j):=by
    refine (within M R K hb T _ ?_).trans (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shells M R K hb j (by omega))
    have room : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellNode j<70:=by dsimp [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellNode];split_ifs <;> omega
    change (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellNode j)%96<70;rw [Nat.mod_eq_of_lt (by omega)];exact room
  have A : z (node 32)=placed M rev (v 4):=coord 4 (by decide)
  have B : z (node 36)=placed M rev (v 5):=coord 5 (by decide)
  have C' : z (node 46)=placed M rev (v 6):=coord 6 (by decide)
  have D' : z (node 47)=placed M rev (v 7):=coord 7 (by decide)
  have f1 : CapBill M (z:=place M R K hb T) 73 (32,36,70) (T.face 0):=cap_bill M (T.mark 0) A B rfl rfl
  have f2 : CapBill M (z:=place M R K hb T) 74 (36,46,71) (T.face 1):=cap_bill M (T.mark 1) B C' rfl rfl
  have f3 : CapBill M (z:=place M R K hb T) 75 (46,47,72) (T.face 2):=cap_bill M (T.mark 2) C' D' rfl rfl
  have cost {q t e} (a : CapBill M (z:=place M R K hb T) q t e) {u : Vec} (mem : u∈faceRods q t) :
      valuation (place M R K hb T) (formRod u)≤8*r₀^2:=by
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp mem
    rw [distVec,distance];exact mul_le_mul_of_nonneg_left (a.rods j hj) (by norm_num)
  have mirror : valuation z (formRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.mirrorRight 70))≤8*r₀^2:=by
    obtain ⟨m,_,r⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.names_at_roots M R K hb
    have mid : v 4=sixSite (Classification.MinimumStress.original M).val P rev 4:=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shell_name M R (rev:=rev) hb 4).symm.trans m
    have next : v 5=K.right.extra:=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shell_name M R (rev:=rev) hb 5).symm.trans r
    have mark : Mark (Classification.MinimumStress.original M).val rev (T.face 0) (v 4) (v 5) (T.tip 0):=T.mark 0
    dsimp only at mid next mark
    rw [mid,next] at mark
    have paid:=mirror_edges M K.right (mark_directions M K.right.mark).2 mark
    have exactVal : valuation z (formRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.mirrorRight 70))=
        8*sqDist (z (node 70)) (SixRing.Bank.other (z (node 36)) (z (node 32)) (z (node 34))):=by
      dsimp only [valuation]
      rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.mirrorRight,formRod,incidence_value]
      simp only [DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear,SixRing.Bank.other,sqDist,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,Int.cast_neg];ring
    dsimp only at A B
    rw [exactVal,A,B,mid,next]
    exact mul_le_mul_of_nonneg_left paid (by norm_num)
  constructor
  · intro u mem
    rcases List.mem_append.mp mem with prev|last
    · rcases List.mem_append.mp prev with prev|second
      · rcases List.mem_append.mp prev with special|first
        · exact (List.mem_singleton.mp special).symm ▸ mirror
        · exact cost f1 first
      · exact cost f2 second
    · exact cost f3 last
  · have bill1:=(triangle_value z 32 36 70).trans f1.area
    have bill2:=(triangle_value z 36 46 71).trans f2.area
    have bill3:=(triangle_value z 46 47 72).trans f3.area
    dsimp only [z] at bill1 bill2 bill3
    have list : List.ofFn T.face=[T.face 0,T.face 1,T.face 2]:=by
      apply List.ext_getElem (by simp)
      intro i hi _
      have room : i<3:=by simpa using hi
      interval_cases i <;> simp
    simp only [core,list,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bill1,bill2,bill3]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Pairs.Chain
end
