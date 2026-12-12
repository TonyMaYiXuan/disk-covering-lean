module

public import DiskCovering.N29.Lower.B16.Sole.InvoiceAllocation

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim diskEdges ownerShell positiveOwners)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget
open scoped BigOperators Classical
noncomputable section
variable {m : ℕ} [NeZero m]

def readFee (rates : Vector ℤ 4) (offset k : ℕ) : ℝ :=
  ∑ i : Fin 4,if k=i.val+offset then (price (rates.get i):ℝ) else 0

theorem read_eq (rates : Vector ℤ 4) (b : ℕ) (i : Fin 4) :
    readFee rates b (i.val+b)=(price (rates.get i):ℝ) := by
  simp [readFee,Fin.val_inj]

theorem sum_reads {α : Type*} [Fintype α] (f : α→ℕ) (rates : Vector ℤ 4) (offset : ℕ) :
    (∑ j,readFee rates offset (f j))=∑ i : Fin 4,(level f (i.val+offset):ℝ)*(price (rates.get i):ℝ) := by
  unfold readFee;rw [Finset.sum_comm];apply Finset.sum_congr rfl
  intro i _;rw [←Finset.sum_filter];simp [level]

theorem sum_zero (g : Fin m→ℕ) (f : O→ℝ) :
    (∑ j,if g j=0 then f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j) else 0)=∑ i,(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount g i:ℝ)*f i := by
  let S:=Finset.univ.filter (fun j=>g j=0)
  have all:=Finset.sum_fiberwise_of_maps_to' (s:=S) (t:=Finset.univ) (g:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g)
    (fun i _=>Finset.mem_univ _) f
  rw [←Finset.sum_filter]
  change (∑ j∈S,f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt g j))=_
  rw [←all]
  apply Finset.sum_congr rfl;intro i _
  simp only [S,Finset.filter_filter,Finset.sum_const,nsmul_eq_mul,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount,and_comm]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}
def tag (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) (p : Price) (j : Fin m) : ℝ :=
  if label W j∈neighbors D.labels.1 x then (price p.tag:ℝ) else 0

theorem tags (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n} (C : Circle D Q x) (p : Price) :
    (∑ j,tag W x p j)=((neighbors D.labels.1 x).card:ℝ)*(price p.tag:ℝ) := by
  let J:=Finset.univ.filter (fun j=>label W j∈neighbors D.labels.1 x)
  have inj : Function.Injective (label W):=A.labels.1.comp W.perm.injective
  have image : J.image (label W)=neighbors D.labels.1 x:=by
    ext y;constructor
    · rintro mem;obtain ⟨j,jm,rfl⟩:=Finset.mem_image.mp mem;exact (Finset.mem_filter.mp jm).2
    · intro edge
      have seen : y ∈ ownerShell Q (positiveOwners d) (diskEdges D.labels.1) := C.marked edge
      rw [←A.labels.2.1] at seen
      obtain ⟨j,_,h⟩:=Finset.mem_image.mp seen
      have id : label W (W.perm.symm j)=y:=by simp [label,h]
      exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,id.symm ▸ edge⟩,id⟩
  have count:=Finset.card_image_of_injective J inj
  rw [image] at count
  unfold tag;rw [←Finset.sum_filter];change (∑ _j∈J,(price p.tag:ℝ))=_
  simp [←count]

def shellCredit (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (p : Price) (j : Fin m) :=
  transfer p (length (unitCenter d r (label W j)))
def carry (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (p : Price) (b : O) :=
  (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount W.g b:ℝ)*transfer p (length (unitCenter d r (provider W b))-2)
def shellMass (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) (p : Price) (j : Fin m) :=
  share W x (price p.mass:ℝ) (receiving p W) j*radialMass (unitCenter d r x) (unitCenter d r (label W j)) 1
def portMass (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) (p : Price) (b : O) :=
  receiving p W b*radialMass (unitCenter d r x) (unitCenter d r (provider W b)) 3
def receipt (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) (p : Price) (b : O) :=
  carry W p b+portMass W x p b-readFee p.receiver 1 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g b)
def allowance (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (p : Price) (b : O) :=
  readFee p.zero 1 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g b)

theorem unused (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) (i : Fin 5) (b : O)
    (h : ¬used W.g b) : receipt W x (prices.get i) b=0 := by
  have nz : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g b=0:=by unfold used at h;omega
  have z : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount W.g b=0:=by rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zero_fiber W.g W.sum,nz]
  have empty : (prices.get i).proxy.get 0=0:=(by decide : ∀ t : Fin 5,(prices.get t).proxy.get 0=0) i
  have none : receiving (prices.get i) W b=0:=by
    simp [receiving,proxyAt,nz,empty,DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price]
  simp [receipt,carry,z,portMass,none,readFee,nz]

theorem weightedZero (g : Fin m→ℕ) (sum : (∑ j,g j)=16) (rates : Vector ℤ 4) :
    (∑ b,(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount g b:ℝ)*readFee rates 1 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count g b))=
      ∑ i : Fin 4,(level (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count g) (i.val+1):ℝ)*(i.val:ℝ)*(price (rates.get i):ℝ) := by
  simp only [readFee,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  rw [←Finset.sum_filter]
  let U:=Finset.univ.filter (fun b=>DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count g b=i.val+1)
  have id (b : O) (h : b∈U) : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount g b=i.val:=by rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zero_fiber g sum,(Finset.mem_filter.mp h).2];omega
  change (∑ b∈U,(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount g b:ℝ)*(price (rates.get i):ℝ))=_
  rw [Finset.sum_congr rfl (fun b h=>congrArg (fun n : ℕ=>(n:ℝ)*(price (rates.get i):ℝ)) (id b h))]
  simp [U,level,mul_assoc]

theorem tariff_total (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {x : Fin n} (C : Circle D Q x)
    (k : Key) (p : Price) (address : «matches» k W x) :
    (∑ j,tag W x p j)+(∑ j,readFee p.positive 0 (W.g j))+(∑ b,readFee p.receiver 1 (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.count W.g b))+
      (∑ b,(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.zeroCount W.g b:ℝ)*allowance W p b)=(cost k p:ℝ) := by
  have unfoldCost : (cost k p:ℝ)=(k.degree:ℝ)*(price p.tag:ℝ)+∑ i : Fin 4,
      ((k.advances.get i:ℝ)*(price (p.positive.get i):ℝ)+(k.providers.get i:ℝ)*(price (p.receiver.get i):ℝ)+
        (k.providers.get i:ℝ)*(i.val:ℝ)*(price (p.zero.get i):ℝ)):=by
    unfold cost DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.price DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff.scale
    push_cast
    rw [add_div,Finset.sum_div]
    congr 1
    · ring
    · apply Finset.sum_congr rfl;intro i _;ring
  rw [unfoldCost,Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only [allowance,tags A W C,sum_reads,weightedZero W.g W.sum,Nat.add_zero,address.1,address.2.1,address.2.2]
  ring

end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
