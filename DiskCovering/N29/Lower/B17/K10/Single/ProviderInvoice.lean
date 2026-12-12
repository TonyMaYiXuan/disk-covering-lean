module

public import DiskCovering.N29.Lower.B17.K10.Single.ProviderVariance
meta import DiskCovering.N29.Lower.B17.K10.Single.ProviderVariance

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments
open B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
def phase : Fin 5→ℚ:=![(0/1),(1/20),(1/10),(3/20),(19291/100000)]
structure Price where
  u : Fin 3
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  floor : ℚ
def price : Nat→Nat→Price
  | 7,0 => ⟨0,(1/1),(140894407/156250000),(6234898019/10000000000),(207959259509000027/3200000000000000)⟩
  | 7,1 => ⟨0,(9510565163/10000000000),(4955911809/5000000000),(4172866269/5000000000),(20591278138212869/640000000000000)⟩
  | 7,2 => ⟨0,(1011271243/1250000000),(4918083417/5000000000),(9639628607/10000000000),(65112958716161039/3200000000000000)⟩
  | 7,3 => ⟨0,(5877852523/10000000000),(4398838753/5000000000),(4994965333/5000000000),(98133342259666889/3200000000000000)⟩
  | 7,4 => ⟨0,(3510638707/10000000000),(450849101/625000000),(9509538359/10000000000),(90351196885215523/1600000000000000)⟩
  | 8,0 => ⟨0,(1/1),(140894407/156250000),(1767766953/2500000000),(5777670944925607/100000000000000)⟩
  | 8,1 => ⟨0,(9510565163/10000000000),(4955911809/5000000000),(4455032621/5000000000),(38262314279040989/1600000000000000)⟩
  | 8,2 => ⟨0,(1011271243/1250000000),(4918083417/5000000000),(4938441703/5000000000),(1184704647066487/100000000000000)⟩
  | 8,3 => ⟨0,(5877852523/10000000000),(4398838753/5000000000),(4938441703/5000000000),(36411522929433293/1600000000000000)⟩
  | 8,4 => ⟨0,(3510638707/10000000000),(450849101/625000000),(9103401491/10000000000),(79502555984123249/1600000000000000)⟩
  | 9,0 => ⟨1,(1/1),(140894407/156250000),(7454968809/10000000000),(4210164875094947/80000000000000)⟩
  | 9,1 => ⟨1,(9510565163/10000000000),(4955911809/5000000000),(91497231/100000000),(58230380142417539/3200000000000000)⟩
  | 9,2 => ⟨1,(1011271243/1250000000),(4918083417/5000000000),(9948838743/10000000000),(9795847831973359/1600000000000000)⟩
  | 9,3 => ⟨1,(5877852523/10000000000),(4398838753/5000000000),(9774092733/10000000000),(56272765125449467/3200000000000000)⟩
  | 9,4 => ⟨1,(3510638707/10000000000),(450849101/625000000),(2768137/3125000),(145275342199867437/3200000000000000)⟩
  | 10,0 => ⟨2,(1/1),(140894407/156250000),(7609612323/10000000000),(31058491735916639/640000000000000)⟩
  | 10,1 => ⟨2,(9510565163/10000000000),(4955911809/5000000000),(462103273/500000000),(21975269405127703/1600000000000000)⟩
  | 10,2 => ⟨2,(1011271243/1250000000),(4918083417/5000000000),(4984920419/5000000000),(43312183700289/25000000000000)⟩
  | 10,3 => ⟨2,(5877852523/10000000000),(4398838753/5000000000),(972169873/1000000000),(10958056141703733/800000000000000)⟩
  | 10,4 => ⟨2,(3510638707/10000000000),(450849101/625000000),(8746483781/10000000000),(27038874125943097/640000000000000)⟩
  | _,_=>⟨0,0,0,0,0⟩
def within (t v:ℚ):=DiskCovering.Exact.Interval.RationalTrig50.checkCosPi t ⟨-2,v⟩
def valid (m:Nat) (i:Fin 5):=
  let a:=price m i.val;let h:=phase i;let s:=singleCount m
  within (2*(0-h)) a.c0 && within (2*(ownerStepCap-h)) a.c1 && within (2*(mean m-h)) a.c2 &&
    decide (0≤h ∧ h≤ownerCap ∧ a.floor≤2*(q-1)^2*((10-(m:ℚ))*(1-a.c0)+s*(1-a.c1)+((m:ℚ)-s)*(1-a.c2)) ∧
       (i.val=2→698/5≤normFloor m 10 a.u+a.floor/2))
theorem receipts : ∀ m:Fin 11,7≤m.val → ∀ i:Fin 5,valid m.val i=true:=by native_decide
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (sqNorm)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource
open scoped BigOperators Classical
noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r} {C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv}

private theorem height {x p c:ℚ} (h:within (2*(x-p)) c=true):1-(c:ℝ)≤penalty (p:ℝ) (x:ℝ):=by
  have fee:=(DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound h).2
  change Real.cos (Real.pi*((2*(x-p):ℚ):ℝ))≤(c:ℝ) at fee
  push_cast at fee
  rw [show Real.pi*(2*((x:ℝ)-p))=2*Real.pi*((x:ℝ)-p) by ring] at fee
  dsimp only [penalty];linarith only [fee]

theorem physical_price (W:Drawn C) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels Q)
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3)
    (hn:n=29) (full:Q=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (i:Fin 5):
    ((price (population C) i.val).floor:ℝ)≤variation (owners W) (phase i:ℝ):=by
  let k:=population C
  have bounds:=sizes C M A E hn full coarse cap
  have v:=receipts (⟨k,by omega⟩:Fin 11) bounds.1 i
  change valid k i=true at v
  simp only [valid,Bool.and_eq_true] at v
  obtain ⟨⟨⟨f0,f1⟩,f2⟩,rest⟩:=v
  obtain ⟨lo,hi,cost,_⟩:=of_decide_eq_true rest
  have k0:(0:ℝ)≤10-k:=sub_nonneg.mpr (by exact_mod_cast bounds.2)
  have ss:singleCount k≤k:=by dsimp [singleCount];omega
  have sp:0≤(k:ℝ)-(singleCount k:ℝ):=sub_nonneg.mpr (by exact_mod_cast ss)
  have sm:0≤(singleCount k:ℝ):=Nat.cast_nonneg _
  have t:((price k i.val).floor:ℝ)≤theoretical k (phase i:ℝ):=by
    have checkedPrice:((price k i.val).floor:ℝ)≤2*((q:ℝ)-1)^2*((10-(k:ℝ))*(1-((price k i.val).c0:ℝ))+
      (singleCount k:ℝ)*(1-((price k i.val).c1:ℝ))+((k:ℝ)-(singleCount k:ℝ))*(1-((price k i.val).c2:ℝ))):=by exact_mod_cast cost
    have z:=mul_le_mul_of_nonneg_left (height f0) k0
    have a:=mul_le_mul_of_nonneg_left (height f1) sm
    have b:=mul_le_mul_of_nonneg_left (height f2) sp
    apply checkedPrice.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Rat.cast_zero] using add_le_add (add_le_add z a) b
  exact t.trans (variance W M A E short hn full coarse cap _ ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩)

theorem joint (W:Drawn C) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels Q)
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3)
    (hn:n=29) (full:Q=Finset.univ\positiveOwners d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) :
    (698/5:ℝ)≤(∑ j:Slot10,sqNorm (owners W j))+(1/2)*variation (owners W) (1/10):=by
  let k:=population C;let p:=price k 2
  have bounds:=sizes C M A E hn full coarse cap
  have v:=receipts (⟨k,by omega⟩:Fin 11) bounds.1 (2:Fin 5)
  change valid k 2=true at v
  obtain ⟨_,last⟩:=Bool.and_eq_true_iff.mp v
  have paid : (698/5:ℚ)≤normFloor k 10 p.u+p.floor/2 :=
    (of_decide_eq_true last).2.2.2 rfl
  have cost:(698/5:ℝ)≤(normFloor k 10 p.u:ℝ)+(p.floor:ℝ)/2:=by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr paid
  have norms:=squared W M cap E Finset.univ rfl p.u
  simp only [Finset.card_univ,Fintype.card_fin] at norms
  have rotation:=physical_price W M A E short hn full coarse cap (2:Fin 5)
  change (p.floor:ℝ)≤variation (owners W) ((1/10:ℚ):ℝ) at rotation
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at rotation
  change (normFloor k 10 p.u:ℝ)≤∑ j:Slot10,sqNorm (owners W j) at norms
  linarith only [norms,rotation,cost]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments
