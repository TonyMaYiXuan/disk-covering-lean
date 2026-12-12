module

public import DiskCovering.N29.Lower.B16.Sole.RimMeasure
public import DiskCovering.N29.Lower.B16.WideProviders
meta import DiskCovering.N29.Lower.B16.Sole.RimMeasure
meta import DiskCovering.N29.Lower.B16.WideProviders

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget
open scoped BigOperators
variable {m : ℕ} [NeZero m]

def zeroes (p : Profile) := p.2.1+2*p.2.2.1+3*p.2.2.2
def layer (k three : ℕ) (p : Profile) : Key :=
  let z:=zeroes p
  let two:=4+z-2*three
  ⟨k,#v[z,12-z-two-three,two,three],#v[p.1,p.2.1,p.2.2.1,p.2.2.2]⟩

private theorem bank : ∀ (i : Fin (rows 12).length) (k : Fin 4) (a : Fin 6),
    let p:=(rows 12).get i;let R:=layer (5+k.val) a.val p
    R.advances.get 0+R.advances.get 1+R.advances.get 2+R.advances.get 3=12 →
    R.advances.get 1+2*R.advances.get 2+3*R.advances.get 3=16 →
    ∃ j : Fin 248,(keys.get j).1=R := by native_decide

theorem zeroes_eq (g : Fin m→ℕ) (sum : (∑ j,g j)=16) (cap : ∀ i,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count g i≤4) :
    zeroes (profile (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count g))=level g 0 := by
  let f:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count g
  have each (i) : (if f i=2 then 1 else 0)+2*(if f i=3 then 1 else 0)+
      3*(if f i=4 then 1 else 0)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount g i := by
    rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zero_fiber g sum]
    have hi : f i≤4:=cap i
    change (_:ℕ)=f i-1
    split_ifs <;> omega
  calc
    _ = ∑ i,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount g i := by
      simp only [zeroes,profile,level,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => each i)
    _ = _ := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeros_total g

omit [NeZero m] in
theorem hist_eq (g : Fin m→ℕ) (cap : ∀ j,g j≤3) (sum : (∑ j,g j)=16) (size : m=12) :
    level g 0+level g 1+level g 2+level g 3=12 ∧ level g 1+2*level g 2+3*level g 3=16 := by
  have one (j) : (if g j=0 then 1 else 0)+(if g j=1 then 1 else 0)+(if g j=2 then 1 else 0)+
      (if g j=3 then 1 else 0)=(1:ℕ) := by have :=cap j;split_ifs <;> omega
  have term (j) : (if g j=1 then 1 else 0)+2*(if g j=2 then 1 else 0)+3*(if g j=3 then 1 else 0)=g j := by
    have :=cap j;split_ifs <;> omega
  constructor
  · have sumOne : (∑ _ : Fin m,(1:ℕ))=12:=by simp [size]
    rw [←sumOne]
    simp only [level,Finset.card_filter,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => one j)
  · rw [←sum]
    simp only [level,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => term j)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=16} {v o : Fin m→Fin n}

def «matches» (k : Key) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) : Prop :=
  (DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 x).card=k.degree ∧
  (∀ j : Fin 4,level W.g j.val=k.advances.get j) ∧
  ∀ j : Fin 4,level (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g) (j.val+1)=k.providers.get j

theorem address (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) (size : m=12) (five : 5≤(DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 x).card)
    (le8 : (DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 x).card≤8) (cap : ∀ j,W.g j≤3) : ∃ i : Fin 248,«matches» (keys.get i).1 W x := by
  let k:=(DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 x).card
  change k≤8 at le8
  have known:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.provider_counts W
  let p:=profile (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g)
  have mem : p∈rows 12:=by rw [←size];exact known.2
  obtain ⟨i,eq⟩:=List.mem_iff_get.mp mem
  have z : zeroes p=level W.g 0:=zeroes_eq W.g W.sum known.1
  let a : Fin 4:=⟨k-5,by change 5≤k at five;omega⟩
  obtain ⟨cnt,steps⟩:=hist_eq W.g cap W.sum size
  let b : Fin 6:=⟨level W.g 3,by omega⟩
  have ka : 5+a.val=k := by dsimp [a];change 5≤k at five;omega
  have n2 : 4+zeroes p-2*b.val=level W.g 2:=by dsimp [b];omega
  have n1 : 12-zeroes p-(4+zeroes p-2*b.val)-b.val=level W.g 1:=by dsimp [b] at n2 ⊢;omega
  have read (j : Fin 4) : (layer (5+a.val) b.val p).advances.get j=level W.g j.val := by
    fin_cases j
    · exact z
    · exact n1
    · exact n2
    · rfl
  have count' : (layer (5+a.val) b.val p).advances.get 0+(layer (5+a.val) b.val p).advances.get 1+
      (layer (5+a.val) b.val p).advances.get 2+(layer (5+a.val) b.val p).advances.get 3=12 := by
    rw [read 0,read 1,read 2,read 3]
    exact cnt
  have steps' : (layer (5+a.val) b.val p).advances.get 1+2*(layer (5+a.val) b.val p).advances.get 2+
      3*(layer (5+a.val) b.val p).advances.get 3=16 := by
    rw [read 1,read 2,read 3]
    exact steps
  have get:=bank i a b
  rw [eq] at get
  obtain ⟨j,which⟩:=get count' steps'
  refine ⟨j,?_⟩
  rw [which]
  exact ⟨ka.symm,fun j => (read j).symm,fun j => by fin_cases j <;> rfl⟩
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff
