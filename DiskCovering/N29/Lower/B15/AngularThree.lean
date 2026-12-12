module

public import DiskCovering.N29.Lower.B15.K11.CensusOriginal
public import DiskCovering.N29.Lower.B15.AngularRoleGate
public import DiskCovering.N29.Lower.B15.K12.SharpOriginal
public import DiskCovering.N29.Lower.B15.Four.DiskSource

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Three
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)

open Four.Classification.OwnerAnnulus.Fifteen.Ten Four.Classification.OwnerAnnulus.Fifteen.Ten.Census Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical

abbrev Id := K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id
abbrev Slice := Fin 15
def deepId (k : Fin 3) : Fin 14 := ⟨11+k.val,by omega⟩
def triple (i : Id) (j : Slice) : Fin 14 × Fin 14 × Fin 14 :=
  let t := K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.token i j
  (Fin.ofNat 14 t,Fin.ofNat 14 (t/14),Fin.ofNat 14 (t/196))
def triangle (i : Id) (j : Slice) := let t:=triple i j;({t.1,t.2.1,t.2.2} : Finset (Fin 14))
def cells (i : Id) := Finset.univ.image (triangle i)
def weight (i : Id) (k : Fin 3) : Int := K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.censusRates.getD (3*i.val+k.val) 0
def role (i : Id) (j : Slice) : Role := Fin.ofNat _ (role11.getD (15*i.val+j.val) (-1)).toNat
def rate (i : Id) (x : Fin 14) : Int :=
  if h : 11≤x.val then weight i ⟨x.val-11,by omega⟩ else 0
def summed (i : Id) : Int := ∑ x : Fin 3,weight i x
def directedPi (i : Id) : ℚ := (if 0 ≤ summed i then 3141592653589793238 else 3141592653589793239)/10^18
def ceiling (i : Id) : ℚ := (∑ j,roof (role i j))-(summed i:ℚ)*directedPi i/50

def correct (i : Id) : Bool := decide (
  cells i=K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.source i ∧ Function.Injective (triangle i) ∧ ∀ j : Slice, let t := triple i j; let k := role i j
   t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ weightA k=rate i t.1 ∧ weightB k=rate i t.2.1 ∧ weightC k=rate i t.2.2 ∧
   (Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.boundarySides (cells i) (triangle i j)).card=boundary k ∧
   (0<deepCount k → 0<boundary k → 11≤t.2.2.val))

theorem lower_pi (i : Id) : (summed i:ℝ)*(directedPi i:ℝ)≤(summed i:ℝ)*Real.pi := by
  by_cases h : 0 ≤ summed i
  · apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast h)
    norm_num [directedPi,h];linarith only [Real.pi_gt_d20]
  · apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast (le_of_not_ge h))
    norm_num [directedPi,h];linarith only [Real.pi_lt_d20]

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r} {Q : Finset (Fin n)}

private theorem in_triangle (i : Id) (j : Slice) : triangle i j∈cells i :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

private theorem star_sum {G : FaceSet 14} (site : Fin 14↪Fin n)
    (present : G.image (fun f=>f.image site)=onBlock D.labels.1 Q) (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (all : Q∪positiveOwners d=Finset.univ) {z : Fin 14} (deep : site z∈Q \ shell Q (positiveOwners d) D.labels.1) :
    (∑ f∈G,if z∈f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f.image site) (site z) else 0)=2*Real.pi:=by
  have no : site z∉positiveOwners d:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  have block : (onBlock D.labels.1 Q).filter (fun f=>site z∈f)=D.labels.1.filter (fun f=>site z∈f):=by
    apply Finset.eq_of_subset_of_card_le
    · intro f m;obtain ⟨fm,zm⟩:=Finset.mem_filter.mp m;exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp fm).1,zm⟩
    · rw [(original_degree D no).2,(block_degree D A all deep).2]
  have iff (f : Finset (Fin 14)) : site z∈f.image site ↔ z∈f:=by
    constructor
    · intro h;obtain ⟨x,xm,e⟩:=Finset.mem_image.mp h;exact site.injective e ▸ xm
    · exact Finset.mem_image_of_mem _
  have h:=DiskCovering.N29.Lower.Classification.OriginalAngles.star D M (site z) no
  rw [←block,Finset.sum_filter,←present,Finset.sum_image (Finset.image_injective site.injective).injOn] at h
  simpa only [iff] using h

attribute [local irreducible] weight role rate roof K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.source pay in
set_option maxHeartbeats 450000 in
theorem upper (i : Id) (check : correct i=true)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) {size : P.size=11} (B : K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Placement D Q P size)
    (atIndex : B.index=i) (A : Autonomous d m r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (all : Q∪positiveOwners d=Finset.univ)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : AnnularPrice.Cluster.Frame P.size) :
    (∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ j,pay T (outerFace P j))≤(ceiling i:ℝ) := by
  obtain ⟨same,distinct,checks⟩ := of_decide_eq_true check
  have physical : (cells i).image (fun f=>f.image B.label)=onBlock D.labels.1 Q := by
    rw [same,←atIndex]
    simpa only [Finset.map_eq_image] using B.faces
  let F := fun j : Slice => (triangle i j).image B.label
  let bill := fun j : Slice => pay T (F j)+(∑ k∈slots P (F j),pay T (outerFace P k))
  let ang := fun (f : Finset (Fin 14)) (z : Fin 14) => DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f.image B.label) (B.label z)
  have each (j : Slice) : bill j + ∑ z∈triangle i j,(rate i z:ℝ)*ang (triangle i j) z/100 ≤ (roof (role i j):ℝ) := by
    let t := triple i j
    have h := checks j
    obtain ⟨ab,bc,ua,ub,uc,bd,deep⟩ := h
    have ij : t.1≠t.2.1 := ne_of_lt ab
    have ik : t.1≠t.2.2 := ne_of_lt (lt_trans ab bc)
    have jk : t.2.1≠t.2.2 := ne_of_lt bc
    have m1 : B.label t.1∈F j := Finset.mem_image_of_mem _ (by simp [triangle,t])
    have m2 : B.label t.2.1∈F j := Finset.mem_image_of_mem _ (by simp [triangle,t])
    have m3 : B.label t.2.2∈F j := Finset.mem_image_of_mem _ (by simp [triangle,t])
    have src := DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.face (role i j) (every _) P A M cap T pos cycle (physical ▸ Finset.mem_image_of_mem _ (in_triangle i j))
      m1 m2 m3 (B.label.injective.ne ij) (B.label.injective.ne ik) (B.label.injective.ne jk)
      ((Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.slot_bound P cycle B.label physical (triangle i j)).trans_eq bd) (by
        intro n1 b1
        have hr := deep n1 b1
        exact B.deep _ hr)
    rw [ua,ub,uc] at src
    change bill j + (∑ z∈({t.1,t.2.1,t.2.2}:Finset (Fin 14)),
      (rate i z:ℝ)*ang (triangle i j) z/100) ≤ (roof (role i j):ℝ)
    have absent : t.1∉({t.2.1,t.2.2}:Finset (Fin 14)) := by simp [ij,ik]
    rw [Finset.sum_insert absent,Finset.sum_pair jk]
    dsimp only [bill,ang,t,F] at src ⊢
    linarith only [src]
  have core : Finset.univ.image F=onBlock D.labels.1 Q := by
    simpa only [cells,Finset.image_image,Function.comp_def,F] using physical
  have inj : Function.Injective F := (Finset.image_injective B.label.injective).comp distinct
  have fibers : (∑ j, bill j)=(∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ k,pay T (outerFace P k)) := by
    simp only [bill,Finset.sum_add_distrib]
    let outerBill (f : Finset (Fin n)) := ∑ k∈slots P f,pay T (outerFace P k)
    change (∑ j,pay T (F j)) + (∑ j,outerBill (F j)) = _
    rw [←Finset.sum_image (f:=pay T) inj.injOn,←Finset.sum_image (f:=outerBill) inj.injOn,core]
    have fees : (∑ f∈onBlock D.labels.1 Q,outerBill f) = ∑ k,pay T (outerFace P k) :=
      Finset.sum_fiberwise_of_maps_to (fun k (_ : k∈(Finset.univ : Finset (Fin P.size)))=>P.inside_mem k)
        (fun k=>pay T (outerFace P k))
    rw [fees]
  have rate_as (f : Finset (Fin 14)) :
      (∑ z∈f,(rate i z:ℝ)*ang f z/100) =
      ∑ k : Fin 3,(weight i k:ℝ)/100*(if deepId k∈f then ang f (deepId k) else 0) := by
    have label : Function.Injective (deepId : Fin 3→Fin 14) := by intro a b eq;apply Fin.ext;have := congrArg Fin.val eq;dsimp [deepId] at this;omega
    have allr : ∀ z : Fin 14, rate i z = ∑ k : Fin 3, if deepId k=z then weight i k else 0 := by
      intro z
      by_cases hz : 11≤z.val
      · let k : Fin 3 := ⟨z.val-11,by omega⟩
        have eq : z=deepId k := Fin.ext (by dsimp [deepId,k];omega)
        rw [eq]
        have value : rate i (deepId k)=weight i k := by
          unfold rate
          have ge : 11≤(deepId k).val := by simp [deepId]
          rw [dite_eq_left ge]
          exact congrArg (weight i) (Fin.ext (by simp [deepId]))
        rw [value]
        simp only [label.eq_iff,Finset.sum_ite_eq_of_mem' _ _ _ (Finset.mem_univ _)]
      · have no (k : Fin 3) : deepId k≠z := by intro h;have :=congrArg Fin.val h;dsimp [deepId] at this;omega
        simp [rate,hz,no]
    simp_rw [allr]
    push_cast
    simp only [Finset.sum_mul,Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hz : deepId k∈f
    · simp [hz,ite_mul,ite_div,eq_comm]; ring
    · simp [hz,ite_mul,ite_div,eq_comm]
  have star (k : Fin 3) : (∑ j : Slice,if deepId k∈triangle i j then ang (triangle i j) (deepId k) else 0)=2*Real.pi := by
    let angle (f : Finset (Fin 14)) := if deepId k∈f then ang f (deepId k) else 0
    change (∑ j,angle (triangle i j)) = _
    rw [←Finset.sum_image (f:=angle) distinct.injOn]
    exact star_sum B.label physical A M all (B.deep (deepId k) (by dsimp [deepId];omega))
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>each j)
  simp only [Finset.sum_add_distrib,fibers,rate_as] at total
  rw [Finset.sum_comm (f:=fun (j : Slice) (k : Fin 3) => (weight i k:ℝ)/100*(if deepId k∈triangle i j then ang (triangle i j) (deepId k) else 0))] at total
  simp only [←Finset.mul_sum,star,←Finset.sum_mul,←Finset.sum_div] at total
  have rat : ((summed i:ℤ):ℝ) = ∑ k : Fin 3,(weight i k:ℝ) := by simp [summed]
  unfold ceiling
  push_cast
  rw [←rat] at total
  nlinarith only [total,lower_pi i]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Three
