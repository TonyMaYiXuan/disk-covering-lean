module

public import DiskCovering.N30.Lower.B17.Base16.Geometry185
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B18.Terminal Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
variable (T : Sides M R rev)
local notation "v" => fun j : ℕ=>R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)
local notation "same" => ear M R T
local notation "r₀" => optimalRadius M.count

theorem actual_faces_at (j : ℕ) (yr : points M R K hb T (node j)=placed M rev T.z) :
    (∀u∈freshAt j same,valuation (points M R K hb T) (formRod u)≤8*r₀^2) ∧
    ((atomsAt j same).map (fun t=>valuation (points M R K hb T) (triangle t.2))).sum=8*∑f∈retained M R T,B15.PositiveCells.OriginalRows.originalArea M f:=by
  let z := points M R K hb T
  have room:=R.size
  have sl : z (node 35)=placed M rev (v 3):=named_shell M R K hb T 3 (by omega)
  have sm : z (node 32)=placed M rev (v 4):=named_shell M R K hb T 4 (by omega)
  have sr : z (node 36)=placed M rev (v 5):=named_shell M R K hb T 5 (by omega)
  have capRows {q t e} (c : CapBill M (z:=z) q t e) {u : Vec} (mem : u∈faceRods q t) :
      valuation z (formRod u)≤8*r₀^2:=by
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp mem
    rw [distVec,distance];exact mul_le_mul_of_nonneg_left (c.rods j hj) (by norm_num)
  cases mode : same with
  | false=>
    have ne : T.left≠T.right:=of_decide_eq_false mode
    have yl : z (node 70)=placed M rev T.y:=rfl
    have wl : z (node 72)=witness M rev T.left:=by dsimp only [z];simp [points,node,mode]
    have wr : z (node 73)=witness M rev T.right:=rfl
    have l:=cap_bill M T.leftMark sl sm yl wl
    have r:=cap_bill M T.rightMark sm sr yr wr
    have mirrors:=mirrored M R K hb T 70 j yl yr
    constructor
    · intro u mem
      change u∈(faceRods 72 (35,32,70)++[mirrorLeft 70])++(faceRods 73 (32,36,j)++[mirrorRight j]) at mem
      rcases List.mem_append.mp mem with p|p
      · rcases List.mem_append.mp p with l'|m
        · exact capRows l l'
        · exact (List.mem_singleton.mp m).symm ▸ mirrors.1
      · rcases List.mem_append.mp p with r'|m
        · exact capRows r r'
        · exact (List.mem_singleton.mp m).symm ▸ mirrors.2
    · have a:=(triangle_value z 35 32 70).trans l.area
      have b:=(triangle_value z 32 36 j).trans r.area
      dsimp only [z] at a b
      simp only [atomsAt,Bool.false_eq_true,ite_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,retained,
        Finset.sum_insert (by simpa using ne : T.left∉({T.right}:Finset _)),Finset.sum_singleton,a,b,mul_add]
  | true=>
    have eq : T.left=T.right:=of_decide_eq_true mode
    obtain ⟨y,z'⟩:=shared M R T mode
    have yl : z (node 36)=placed M rev T.y:=y.symm ▸ sr
    have yr : z (node 35)=placed M rev T.z:=z'.symm ▸ sl
    have wr : z (node 72)=witness M rev T.right:=by dsimp only [z];simp [points,node,mode]
    have r:=cap_bill M T.rightMark sm sr yr wr
    have mirrors:=mirrored M R K hb T 36 35 yl yr
    constructor
    · intro u mem
      change u∈faceRods 72 (32,36,35)++[mirrorLeft 36,mirrorRight 35] at mem
      rcases List.mem_append.mp mem with h'|m
      · exact capRows r h'
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl <;> first | exact mirrors.1 | exact mirrors.2
    · have a:=(triangle_value z 32 36 35).trans r.area
      dsimp only [z] at a
      simp only [atomsAt,ite_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,retained,
        eq,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.sum_singleton,a]

theorem actual_faces :
    (∀u∈fresh same,valuation (points M R K hb T) (formRod u)≤8*r₀^2) ∧
    ((atoms same).map (fun t=>valuation (points M R K hb T) (triangle t.2))).sum=8*∑f∈retained M R T,B15.PositiveCells.OriginalRows.originalArea M f:=
  actual_faces_at M R K hb T 71 rfl

theorem paid_cut (hn : (((Classification.MinimumStress.original M).val).m)=30) : Fits (points M R K hb T) r₀ (coreCut R.K same):=by
  have tally:=(actual_faces M R K hb T).2
  have area:=remaining_price M R T hn hb
  have size : (atoms same).length=(coreFaces M R T).length:=by cases h : same <;> simp [atoms,atomsAt,coreFaces,h]
  simp only [Fits,coreCut,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
  change value _ (Energy.Graph.Physical.coords (points M R K hb T)) ≤ _
  rw [value_append,neg,value_scale,Int.cast_neg,Int.cast_one]
  change valuation (points M R K hb T) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellForm R.K) + -1 * valuation (points M R K hb T) ((atoms same).flatMap (fun p=>triangle p.2)) ≤ _
  rw [sum_value,shell_value,tally,size]
  push_cast
  nlinarith only [area]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside
end
