module

public import DiskCovering.N29.Lower.B15.DeepNegativeData
public import DiskCovering.N29.Lower.B15.DeepPairCap
public import DiskCovering.N29.Lower.B15.MarkedStarBudget
public import DiskCovering.N29.Lower.B15.Four.HighStar
meta import DiskCovering.N29.Lower.B15.DeepNegativeData
meta import DiskCovering.N29.Lower.B15.DeepPairCap
meta import DiskCovering.N29.Lower.B15.MarkedStarBudget
meta import DiskCovering.N29.Lower.B15.Four.HighStar

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.Negative
open K12.Classification.OwnerAnnulus.Fifteen.TwelveStar (one_slot single)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea Geometry.Wheel.WheelTriangleGeometry
open Exact.Interval Geometry.Circle.HarmonicCapTree Exact.Interval.ScalarTrigInterval Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open scoped BigOperators

def leaf (T : Bounds):Bool:=decide (0≤T.lo ∧ T.hi≤11/7 ∧ 2*sineTop T 1+sineTop T 2-(101/50)*T.lo≤89/100)
def search (T : Bounds):ℕ→Bool
  | 0=>leaf T
  | n+1=>leaf T || (search (leftHalf T) n && search (rightHalf T) n)

theorem scalar {T : Bounds} {φ : ℝ} (n : ℕ) (test : search T n=true) (mem : Contains T φ) :
    2*g φ-(101/50)*φ≤89/100:=by
  have stop {B : Bounds} (check : leaf B=true) (inB : Contains B φ) : 2*g φ-(101/50)*φ≤89/100:=by
    obtain ⟨lo,hi,paid⟩:=of_decide_eq_true check
    have a:=sine_le inB lo hi (k:=1) (by norm_num) (by norm_num)
    have b:=sine_le inB lo hi (k:=2) (by norm_num) (by norm_num)
    norm_num only [Rat.cast_one,one_mul,Rat.cast_ofNat] at a b
    have bound := (Rat.cast_le (K:=ℝ)).2 paid
    push_cast at bound
    unfold g;linarith only [a,b,bound,inB.1]
  induction n generalizing T with
  | zero=>exact stop test mem
  | succ n ih=>
    rcases Bool.or_eq_true_iff.mp test with yes|branch
    · exact stop yes mem
    · obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp branch
      exact (midpoint_cases mem).elim (fun h=>ih a h) (fun h=>ih b h)

theorem sample_passes : leaf sample=true:=by native_decide
theorem checked : search ⟨0,11/7⟩ depth=true:=by native_decide

theorem endpoints (φ : ℝ) (lo : 0≤φ) (hi : φ≤Real.pi/2) :
    2*g φ+((-5/4:ℝ)-77/100)*φ≤89/100 ∧
    2*Real.sin φ+(-5/4)*Real.pi-((-5/4)+77/100)*φ≤89/100:=by
  have first:=scalar depth checked (φ:=φ) (show Contains ⟨0,11/7⟩ φ from ⟨by simpa using lo,by push_cast;linarith only [hi,Real.pi_lt_d6]⟩)
  exact ⟨by linarith only [first],by linarith only [Real.sin_le_one φ,hi,Real.pi_gt_d6]⟩

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem invoice (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : AnnularPrice.Cluster.Frame P.size)
    {x : Fin n} (deep : x∈Q\shell Q (positiveOwners d) D.labels.1) {f : Finset (Fin n)}
    (fm : f∈onBlock D.labels.1 Q) :
    pay T f+(∑ i∈slots P f,pay T (outerFace P i))+
      (if x∈f then (-5/4)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x else 0)≤
      13/10+((slots P f).card:ℝ)*clusterUnit-(if x∈f then 19/20 else 0) := by
  by_cases xf : x∈f
  · simp only [ite_eq_left xf]
    have zero : Disjoint f (positiveOwners d):=Finset.disjoint_left.mpr
      fun z hz=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp fm).2 hz)
    have eq : pay T f=DiskCovering.N29.Lower.Classification.OriginalArea.area T d f:=by simp [pay,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp zero]
    rw [eq]
    have N:=one_slot P cycle (Finset.mem_filter.mp fm).1 deep xf
    by_cases empty : (slots P f).card=0
    · have qp : 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ):=by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
      have unit : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)*r≤1:=by norm_num [Root.cap] at cap;norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q];linarith only [cap]
      have bare:=Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.HighStar.single qp unit M T pos (Finset.mem_filter.mp fm).1 xf
      rw [Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.original_area T (Finset.mem_filter.mp fm).1] at bare
      rw [Finset.card_eq_zero.mp empty];norm_num;linarith only [bare]
    · obtain ⟨i,side⟩:=Finset.card_eq_one.mp (show (slots P f).card=1 by omega)
      have src:=(Finset.mem_filter.mp (show i∈slots P f by rw [side];simp)).2
      have away (j) : x≠P.vertices j := by
        intro e
        apply (Finset.mem_sdiff.mp deep).2
        rw [e]
        change P.vertices j∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
        rw [←P.vertex_set]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have bound:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.PairCap.actual endpoints P A M cap T pos cycle i (src.symm ▸ xf) (away _) (away _)
      rw [src] at bound
      rw [side];norm_num [clusterUnit];linarith only [bound]
  · simpa only [ite_eq_right xf,add_zero,sub_zero] using cluster_cost P A M cap T pos cycle f fm

end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.Negative
