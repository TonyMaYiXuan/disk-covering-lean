module

public import DiskCovering.N29.Lower.B17.K11.UnpaidContract
public import DiskCovering.N29.Lower.B17.K11.ContractProbe
meta import DiskCovering.N29.Lower.B17.K11.ContractProbe
meta import DiskCovering.N29.Lower.B17.K11.UnpaidContract

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Unpaid
def savedFace : FaceBox:=⟨⟨153760859988/68719476736,203669410760/68719476736⟩,⟨241291262689/68719476736,272388887496/68719476736⟩,⟨272388887496/68719476736,303486512304/68719476736⟩,⟨-20856361190/68719476736,-10428180595/68719476736⟩,⟨20856361189/68719476736,31284541784/68719476736⟩⟩
def sourceAddress : List Nat:=[6, 9, 0, 7, 9, 1, 6, 8, 2, 5]
def centerWitness : Vector ℤ 5:=#v[178715135374,256840075092,287937699900,-10688885110,21117065704]
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Unpaid

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Unpaid
open DiskCovering.N29.Lower.Classification (empty_circle_identity)
open Geometry.Basic (PerturbationCurve circumcenter)
open Geometry.Rod (orient)
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open scoped Classical

def sampleBox := physicalBox (centerWitness.map (fun i=>(i,i)))
noncomputable def sample : Vars :=
  let v (i : Fin 5) : ℝ:=(centerWitness.get i:ℝ)/(dyadic:ℝ)
  ⟨v 0,v 1,v 2,v 3,v 4⟩

theorem address_check :
    (boxes (physicalBox (sourceAddress.foldl cut (integerBox (root .jump false false))))).toList=(boxes savedFace).toList ∧
    insideBox sampleBox savedFace=true ∧ (∀ i : Fin 5,0<lower ((forms sampleBox).get i)) ∧
    empty (contracted savedFace)=false ∧
    lower (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.netForm .jump false false savedFace (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.support savedFace.old))+tol 2< -47/100 ∧
    empty (region .jump false false savedFace)=true := by native_decide

attribute [local irreducible] region savedFace

theorem representative {t : Vars} {l y : ℝ} (h : Inside savedFace t) (g : Edges t) (extra : Extra .jump false false t) :
    -(tol 2:ℝ)≤fee .jump false false t l y := by
  change -(tol (tag .jump):ℝ)≤_
  exact empty_paid h g extra address_check.2.2.2.2.2

theorem sample_exists : Inside savedFace sample ∧ Edges sample ∧ Extra .jump false false sample := by
  have h : Inside sampleBox sample := by
    unfold Inside
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals
      simp only [sampleBox,sample,physicalBox,Contains,Rat.cast_div,Rat.cast_intCast]
      with_unfolding_all exact ⟨le_rfl,le_rfl⟩
  have pos (i : Fin 5) : 0<(rows sample).get i := by
    have b:=(abs_le.mp (reach (normalizes h).1 (enclose h i))).1
    have p : (0:ℝ)<((forms sampleBox).get i).center-rad ((forms sampleBox).get i) := by exact_mod_cast address_check.2.2.1 i
    linarith only [b,p]
  let A:=axial sample;let B:=oldPoint sample;let C:=newPoint sample
  have up : 0<orient A B C:=pos 3
  have radius : 0<4*(orient A B C)^2-sqDist A B*sqDist A C*sqDist B C:=pos 4
  obtain ⟨ab,ac⟩:=Geometry.Basic.PerturbationCurve.circum_equidistant A B C up.ne'
  have id:=empty_circle_identity ab ac
  change 4*(orient A B C)^2*sqDist (circumcenter A B C) A=_ at id
  have circ : sqDist (circumcenter A B C) A≤1:=by
    by_contra! large
    have cost:=mul_lt_mul_of_pos_left large (show 0<4*(orient A B C)^2 by positivity)
    linarith only [radius,id,cost]
  have betaPos (r : ℝ) : 0≤beta B18.Classification.Eighteen.Chord.q r:=mul_nonneg (Geometry.Circle.CircleDiskCapacity.width_mem (B18.Classification.Eighteen.Chord.q:ℝ) 1 r).1 Real.pi_pos.le
  have dir : 0≤sample.v-sample.u ∧ sample.v-sample.u≤58/100 := by norm_num [sample,centerWitness,dyadic,Vector.get,Fin.val_cast]
  refine ⟨subset_sound h address_check.2.1,⟨up.le,circumcenter A B C,ab,ac,circ⟩,?_,?_,?_⟩
  · simp
  · simp
  · intro _;refine ⟨dir.1,?_⟩;simp only [ite_true];linarith only [dir.2,betaPos sample.a,betaPos sample.b]

def savedPrice (k : Kind) (p q : Bool) (B : FaceBox) :=
  decide (k=.jump ∧ p=false ∧ q=false) && insideBox B savedFace

theorem saved_price_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ} (h : Inside B t)
    (g : Edges t) (extra : Extra k p q t) (ok : savedPrice k p q B=true) : -(tol (tag k):ℝ)≤fee k p q t l y := by
  obtain ⟨mode,here⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨rfl,rfl,rfl⟩:=of_decide_eq_true mode
  exact representative (subset_sound h here) g extra

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Unpaid
