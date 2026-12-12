module

public import DiskCovering.N29.Lower.B15.AngularRoleGate
public import DiskCovering.N29.Lower.B15.K12.SharpOriginal
public import DiskCovering.N29.Lower.B15.Four.DiskSource

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)

open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical Fin.NatCast

abbrev Id := DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.Entry
abbrev Slice := Fin 16
def triple (i : Id) (j : Slice) : Fin 14 × Fin 14 × Fin 14 :=
  if h : i.val<6188 then DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.triple ⟨i.val,h⟩ j else
    let t:=(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Supplement.values.getD (16*(i.val-6188)+j.val) 0).toNat
    (((t/196:ℕ):Fin 14),((t/14:ℕ):Fin 14),(t:Fin 14))
def triangle (i : Id) (j : Slice) := let t := triple i j; ({t.1,t.2.1,t.2.2} : Finset (Fin 14))
def cells (i : Id) := Finset.univ.image (triangle i)
def weight (i : Id) (k : Fin 4) : Int := if h : i.val<6188 then DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.weight ⟨i.val,h⟩ k else
  extraWeights.getD (4*(i.val-6188)+k.val) 0
def role (i : Id) (j : Slice) : Role := ((role10.getD (16*i.val+j.val) (-1)).toNat:Role)
def rate (i : Id) (x : Fin 14) : Int :=
  if h : 10≤x.val then weight i ⟨x.val-10,by omega⟩ else 0
def summed (i : Id) : Int := ∑ x : Fin 4,weight i x
def directedPi (i : Id) : ℚ := (if 0 ≤ summed i then 3141592653589793238 else 3141592653589793239)/10^18
def ceiling (i : Id) : ℚ := (∑ j,roof (role i j))-(summed i:ℚ)*directedPi i/50

def correct (i : Id) : Bool := decide (
  cells i=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.graph i ∧ Function.Injective (triangle i) ∧ ∀ j : Slice, let t := triple i j; let k := role i j
   t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ weightA k=rate i t.1 ∧ weightB k=rate i t.2.1 ∧ weightC k=rate i t.2.2 ∧
   (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.boundarySides (cells i) (triangle i j)).card=boundary k ∧
   (0<deepCount k → 0<boundary k → 10≤t.2.2.val))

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

theorem upper (i : Id) (check : correct i=true) (B : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Embedded D Q (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.graph i))
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d m r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (all : Q∪positiveOwners d=Finset.univ)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : AnnularPrice.Cluster.Frame P.size) :
    (∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ j,pay T (outerFace P j))≤(ceiling i:ℝ) := by
  obtain ⟨same,distinct,checks⟩ := of_decide_eq_true check
  let X : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Embedded D Q (cells i) := ⟨B.site,B.deep,by rw [same];exact B.faces⟩
  let F := fun j : Slice => (triangle i j).image B.site
  let bill := fun j : Slice => pay T (F j)+(∑ k∈slots P (F j),pay T (outerFace P k))
  let ang := fun (f : Finset (Fin 14)) (z : Fin 14) => DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f.image B.site) (B.site z)
  have each (j : Slice) : bill j + ∑ z∈triangle i j,(rate i z:ℝ)*ang (triangle i j) z/100 ≤ (roof (role i j):ℝ) := by
    let t := triple i j
    have h := checks j
    obtain ⟨ab,bc,ua,ub,uc,bd,deep⟩ := h
    have ij : t.1≠t.2.1 := ne_of_lt ab
    have ik : t.1≠t.2.2 := ne_of_lt (lt_trans ab bc)
    have jk : t.2.1≠t.2.2 := ne_of_lt bc
    have m1 : B.site t.1∈F j := Finset.mem_image_of_mem _ (by simp [triangle,t])
    have m2 : B.site t.2.1∈F j := Finset.mem_image_of_mem _ (by simp [triangle,t])
    have m3 : B.site t.2.2∈F j := Finset.mem_image_of_mem _ (by simp [triangle,t])
    have src := DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.face (role i j) (every _) P A M cap T pos cycle (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.member X (in_triangle i j))
      m1 m2 m3 (B.site.injective.ne ij) (B.site.injective.ne ik) (B.site.injective.ne jk)
      ((DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.slot_bound P cycle X.site X.faces (triangle i j)).trans_eq bd) (by
        intro n1 b1
        have lo : 10≤t.2.2.val := deep n1 b1
        let v : Fin 4 := ⟨t.2.2.val-10,by omega⟩
        have e : deepId v=t.2.2 := Fin.ext (by change 10+(t.2.2.val-10)=t.2.2.val;omega)
        have site := B.deep v
        rw [e] at site
        exact site)
    rw [ua,ub,uc] at src
    let vertices : Finset (Fin 14) := {t.1,t.2.1,t.2.2}
    have list : triangle i j=vertices := rfl
    let priceAt (z : Fin 14) := (rate i z:ℝ)*ang vertices z/100
    change bill j+priceAt t.1+priceAt t.2.1+priceAt t.2.2≤(roof (role i j):ℝ) at src
    rw [list]
    change bill j+(∑ z∈vertices,priceAt z)≤_
    unfold vertices
    rw [Finset.sum_insert (show t.1∉({t.2.1,t.2.2}:Finset _) by simp [ij,ik]),
      Finset.sum_insert (show t.2.1∉({t.2.2}:Finset _) by simp [jk]),Finset.sum_singleton]
    linarith only [src]
  have core : Finset.univ.image F=onBlock D.labels.1 Q := by
    simpa only [cells,Finset.image_image,Function.comp_def,F,X] using X.faces
  have inj : Function.Injective F := (Finset.image_injective B.site.injective).comp distinct
  have fibers : (∑ j, bill j)=(∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ k,pay T (outerFace P k)) := by
    let cost (f : Finset (Fin n)) := pay T f+(∑ k∈slots P f,pay T (outerFace P k))
    have slot_mem (k : Fin P.size) (_ : k∈(Finset.univ : Finset (Fin P.size))) :
        P.inside k∈onBlock D.labels.1 Q := P.inside_mem k
    have named : (∑ f∈onBlock D.labels.1 Q,∑ k∈slots P f,pay T (outerFace P k))=∑ k,pay T (outerFace P k) :=
      Finset.sum_fiberwise_of_maps_to slot_mem _
    change (∑ j : Slice,cost (F j))=_
    calc
      _ = ∑ f∈Finset.univ.image F,cost f := (Finset.sum_image (f:=cost) inj.injOn).symm
      _ = _ := by rw [core];simp only [cost,Finset.sum_add_distrib,named]
  have rate_as (f : Finset (Fin 14)) :
      (∑ z∈f,(rate i z:ℝ)*ang f z/100) =
      ∑ k : Fin 4,(weight i k:ℝ)/100*(if deepId k∈f then ang f (deepId k) else 0) := by
    have label : Function.Injective (deepId : Fin 4→Fin 14) := by intro a b eq;apply Fin.ext;have := congrArg Fin.val eq;dsimp [deepId] at this;omega
    have allr : ∀ z : Fin 14, rate i z = ∑ k : Fin 4, if deepId k=z then weight i k else 0 := by
      intro z
      by_cases hz : 10≤z.val
      · let k : Fin 4 := ⟨z.val-10,by omega⟩
        have eq : z=deepId k := Fin.ext (by dsimp [deepId,k];omega)
        have w : rate i z=weight i k := by rw [rate,dite_eq_left hz]
        rw [w]
        simp only [eq,label.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      · have no (k : Fin 4) : deepId k≠z := by intro h;have :=congrArg Fin.val h;dsimp [deepId] at this;omega
        simp [rate,hz,no]
    simp_rw [allr]
    push_cast
    simp only [Finset.sum_mul,Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hz : deepId k∈f <;> simp [hz,ite_mul,ite_div,eq_comm]
    ring
  have star (k : Fin 4) : (∑ j : Slice,if deepId k∈triangle i j then ang (triangle i j) (deepId k) else 0)=2*Real.pi := by
    let term (f : Finset (Fin 14)) := if deepId k∈f then ang f (deepId k) else 0
    change (∑ j : Slice,term (triangle i j))=_
    calc
      _ = ∑ f∈cells i,term f := (Finset.sum_image (f:=term) distinct.injOn).symm
      _ = _ := DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.full_angle X A M all (B.deep k)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>each j)
  simp only [Finset.sum_add_distrib,fibers,rate_as] at total
  rw [Finset.sum_comm (f:=fun (j : Slice) (k : Fin 4) => (weight i k:ℝ)/100*(if deepId k∈triangle i j then ang (triangle i j) (deepId k) else 0))] at total
  simp only [←Finset.mul_sum,star,←Finset.sum_mul,←Finset.sum_div] at total
  have rat : ((summed i:ℤ):ℝ) = ∑ k : Fin 4,(weight i k:ℝ) := by simp [summed]
  rw [←rat] at total
  unfold ceiling
  push_cast
  nlinarith only [total,lower_pi i]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four
