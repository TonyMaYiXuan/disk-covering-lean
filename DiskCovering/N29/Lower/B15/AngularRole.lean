module

public import DiskCovering.N29.Lower.B15.AngularRoleData
public import DiskCovering.N29.Lower.B15.JoinedPairFaces
public import DiskCovering.N29.Lower.B15.Four.MaskBill

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)

open AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open scoped BigOperators Classical

def field (j : Role) (c : Nat) := roles.getD (7*j.val+c) 0
def weightA (j : Role) := field j 0
def weightB (j : Role) := field j 1
def weightC (j : Role) := field j 2
def boundary (j : Role) := (field j 3).toNat
def deepCount (j : Role) := (field j 4).toNat
def grid (j : Role) := field j 5
def fee (j : Role) := field j 6
def clipped (j : Role) := min 77 (max (-77) (weightC j))
def extra (j : Role) : ℚ := ((max 0 (weightC j - clipped j) : ℤ) : ℚ)*(3141592653589793239/10^18)/100
def paired (j : Role) : ℚ := (fee j:ℚ)/1000+extra j
def roof (j : Role) : ℚ :=
  if deepCount j=0 then 13/10+(boundary j:ℚ)*(2743/5000)
  else if boundary j=0 then (grid j:ℚ)/10^9 else max ((grid j:ℚ)/10^9) (paired j)

def valid (j : Role) : Bool :=
  if deepCount j=0 then decide (weightA j=0 ∧ weightB j=0 ∧ weightC j=0)
  else Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts (weightA j) (weightB j) (weightC j) (grid j) &&
    (decide (boundary j=0) || (decide (boundary j=1 ∧ deepCount j=1 ∧ weightA j=0 ∧ weightB j=0) &&
       TwelvePair.First.edgeRun (clipped j) (fee j) ⟨0,11/7⟩ 24))

noncomputable section

private theorem rate_change (j : Role) (x : ℝ) (lo : 0≤x) (hi : x≤Real.pi) :
    ((weightC j:ℝ)-(clipped j:ℝ))*x/100 ≤ (extra j:ℝ) := by
  have p : Real.pi ≤ ((3141592653589793239:ℚ)/10^18:ℝ) := by norm_num; linarith only [Real.pi_lt_d20]
  have h := mul_le_mul (le_max_right (0:ℝ) ((weightC j:ℝ)-(clipped j:ℝ))) (hi.trans p) lo (le_max_left _ _)
  unfold extra
  push_cast
  linarith only [h]

private theorem endpoints (j : Role) (ok : TwelvePair.First.edgeRun (clipped j) (fee j) ⟨0,11/7⟩ 24=true)
    (φ : ℝ) (lo : 0≤φ) (hi : φ≤Real.pi/2) :
    2*g φ+((weightC j:ℝ)/100-77/100)*φ ≤ (paired j:ℝ) ∧
    2*Real.sin φ+(weightC j:ℝ)/100*Real.pi-((weightC j:ℝ)/100+77/100)*φ ≤ (paired j:ℝ) := by
  have eq := TwelvePair.First.curve ok φ lo hi
  have high : φ≤Real.pi := by linarith only [hi,Real.pi_pos]
  have a := rate_change j φ lo high
  have b := rate_change j (Real.pi-φ) (sub_nonneg.mpr high) (by linarith only [lo])
  unfold TwelvePair.First.Endpoints at eq
  unfold paired
  push_cast
  constructor <;> nlinarith only [eq.1,eq.2,a,b]

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)}

theorem face (j : Role) (ok : valid j=true) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : AnnularPrice.Cluster.Frame P.size)
    {f : Finset (Fin n)} (fm : f∈onBlock D.labels.1 Q) {a b c : Fin n}
    (ha : a∈f) (hb : b∈f) (hc : c∈f) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (span : (slots P f).card≤boundary j)
    (deep : 0<deepCount j → 0<boundary j → c∈Q\shell Q (positiveOwners d) D.labels.1) :
    pay T f+(∑ i∈slots P f,pay T (outerFace P i))+
      (weightA j:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f a/100+
      (weightB j:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f b/100+
      (weightC j:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f c/100≤(roof j:ℝ) := by
  by_cases pure : deepCount j=0
  · obtain ⟨aa,bb,cc⟩ := (of_decide_eq_true (by simpa only [valid,ite_eq_left pure] using ok) :
        weightA j=0 ∧ weightB j=0 ∧ weightC j=0)
    have h := cluster_cost P A M cap T pos cycle f fm
    have n : ((slots P f).card:ℝ)≤(boundary j:ℝ) := by exact_mod_cast span
    norm_num [DiskCovering.N29.Lower.Classification.AnnularPrice.clusterUnit] at h
    simp only [roof,ite_eq_left pure,aa,bb,cc,Int.cast_zero,zero_mul,zero_div,add_zero]
    push_cast
    linarith only [n,h]
  have h := Bool.and_eq_true_iff.mp (by simpa only [valid,ite_eq_right pure] using ok)
  have mem := (Finset.mem_filter.mp fm).1
  have qp : 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) := by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
  have unit : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)*r≤1 := by norm_num [Root.cap] at cap; norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]; linarith only [cap]
  have core := Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical h.1 qp unit M T pos mem ha hb hc ab ac bc
  rw [Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.original_area T mem] at core
  have dis : Disjoint f (positiveOwners d) := Finset.disjoint_left.mpr (fun x hx => fun k =>
    Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp fm).2 hx) k)
  have eqpay : pay T f=DiskCovering.N29.Lower.Classification.OriginalArea.area T d f := by simp [pay,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp dis]
  by_cases blank : (slots P f).card=0
  · rw [Finset.card_eq_zero.mp blank,Finset.sum_empty,add_zero,eqpay]
    by_cases z : boundary j=0
    · simpa [roof,pure,z] using core
    · exact core.trans (by simp only [roof,ite_eq_right pure,ite_eq_right z,Rat.cast_max,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]; exact le_max_left _ _)
  have nz : boundary j≠0 := by omega
  have h' := Bool.or_eq_true_iff.mp h.2
  rcases h' with bad|paid
  · exact (nz (of_decide_eq_true bad)).elim
  obtain ⟨tags,checked⟩ := Bool.and_eq_true_iff.mp paid
  obtain ⟨one,_,ua,ub⟩ := (of_decide_eq_true tags : boundary j=1 ∧ deepCount j=1 ∧ weightA j=0 ∧ weightB j=0)
  obtain ⟨i,side⟩ := Finset.card_eq_one.mp (show (slots P f).card=1 by omega)
  have named := (Finset.mem_filter.mp (side.symm ▸ Finset.mem_singleton_self i : i∈slots P f)).2
  have elsewhere (u : Fin P.size) : c≠P.vertices u := by
    intro e
    apply (Finset.mem_sdiff.mp (deep (by omega) (by omega))).2
    change c∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [e,←P.vertex_set]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have upper := TwelveStar.PairCap.actual (endpoints j checked) P A M cap T pos cycle i (named.symm ▸ hc) (elsewhere _) (elsewhere _)
  rw [named] at upper
  simp only [side,Finset.sum_singleton,eqpay,ua,ub,Int.cast_zero,zero_mul,zero_div,add_zero,roof,ite_eq_right pure,
    ite_eq_right nz,Rat.cast_max]
  apply le_trans _ (le_max_right _ _)
  linarith only [upper]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular
