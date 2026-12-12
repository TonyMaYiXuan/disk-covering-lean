module

public import DiskCovering.N29.Lower.B16.NetFloor
public import DiskCovering.N29.Lower.B17.K10.HighArea
public import DiskCovering.N29.Lower.B17.K10.OuterFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingStar
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim cycleNext positiveOwners tripleArea)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B17.K10.Classification.SeventeenTen B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot (q)
open scoped BigOperators Classical
noncomputable section
variable {n k : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin k→Fin n}

def kept (A : Full D Q v o) := D.labels.1 \ Finset.univ.image (side D A.third)

theorem account (A : Full D Q v o) (_M : CappedMinimum 29 n r d) (T : Orientation D.labels)
    (hb : (positiveOwners d).card=16) (hn : n=29) :
    (kept A).card=24 ∧ innerRows D⊆kept A ∧
    (∑ f∈kept A,area T d f)=(q:ℝ)^2*OwnerAnnulus.Sixteen.Wide.Shift.rawNet A := by
  let C:=Finset.univ.image (side D A.third)
  have sub : C⊆D.labels.1 := by
    rintro f h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h;exact A.rimFaces i
  have c : C.card=16 := by
    simp only [C,Finset.card_image_of_injective _ A.distinctRim,Finset.card_univ,Fintype.card_fin,hb]
  have own (i : Index d) : D.owner i∈positiveOwners d:=D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have distinct (i : Index d) : D.owner i≠D.owner (cycleNext i):=D.listed.1.ne (DiskCovering.N29.Lower.Classification.AnnularPrice.next_ne (by omega) i)
  have two (i : Index d) : 2≤((side D A.third i)∩positiveOwners d).card := by
    let edge:=({D.owner i,D.owner (cycleNext i)}:Finset (Fin n))
    have ed : edge⊆side D A.third i∩positiveOwners d := by
      intro z hz
      rcases (show z=D.owner i ∨ z=D.owner (cycleNext i) by simpa [edge] using hz) with rfl|rfl
      · exact Finset.mem_inter.mpr ⟨by simp [side],own _⟩
      · exact Finset.mem_inter.mpr ⟨by simp [side],own _⟩
    exact (show 2=edge.card by simp [edge,distinct i]).trans_le (Finset.card_le_card ed)
  have pay (i : Index d) : raw T d (side D A.third i)=Geometry.Rod.orient
      (d (D.owner i)) (d (D.owner (cycleNext i))) (d (A.third i))/2 := by
    let a:=D.owner i;let b:=D.owner (cycleNext i);let x:=A.third i
    have ab : a≠b:=distinct i
    have f : ({a,b,x}:Finset (Fin n))=side D A.third i := by ext z;simp [side,a,b,x,or_left_comm,or_comm]
    have card : ({a,b,x}:Finset (Fin n)).card=3:=f.symm ▸ (D.incidences.faces _ (A.rimFaces i)).1
    have ax : a≠x := by rintro eq;rw [←eq] at card;simp [ab,ab.symm] at card
    have bx : b≠x := by rintro eq;rw [←eq] at card;simp [ab] at card
    have rim : (a,b)∈D.labels.2 := D.listed.2.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [←f]
    exact rim_raw T ab ax bx rim (f.symm ▸ A.rimFaces i)
  have removed : (∑ f∈C,raw T d f)=∑ i,Geometry.Rod.orient (d (D.owner i))
      (d (D.owner (cycleNext i))) (d (A.third i))/2 := by
    dsimp only [C]
    rw [Finset.sum_image A.distinctRim.injOn]
    exact Finset.sum_congr rfl (fun i _ => pay i)
  have split:=Finset.sum_sdiff (f:=raw T d) sub
  rw [removed,raw_stokes] at split
  refine ⟨?_,?_,?_⟩
  · have sizes:=D.incidences.face_count
    change (D.labels.1 \ C).card=24
    rw [Finset.card_sdiff_of_subset sub];omega
  · intro f h
    have u : f∈D.labels.1 ∧ (f∩positiveOwners d).card≤1 := by
      rcases Finset.mem_union.mp h with h|h <;> obtain ⟨a,b⟩:=Finset.mem_filter.mp h <;> exact ⟨a,by omega⟩
    apply Finset.mem_sdiff.mpr;refine ⟨u.1,?_⟩
    rintro mem;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem;have :=two i;omega
  · have scale (f) (hf : f∈kept A) : area T d f=(q:ℝ)^2*raw T d f := by
      have real:=(Finset.mem_sdiff.mp hf).1
      rw [area,raw,dite_eq_left real,dite_eq_left real]
      simp only [tripleArea,p,scaled_orient];ring
    calc
      _ = ∑ f∈kept A,(q:ℝ)^2*raw T d f := Finset.sum_congr rfl scale
      _ = _ := by
        rw [←Finset.mul_sum]
        congr 1
        change (∑ f∈D.labels.1 \ C,raw T d f)=_ - _
        linarith only [split]

theorem degree (A : Full D Q v o) (Y : Measured A) (M : CappedMinimum 29 n r d)
    (B : Autonomous d mark r D.labels Q) (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=16)
    (hn : n=29) {x : Fin n} (deep : x∈Q\shell Q (positiveOwners d) D.labels.1) :
    (neighbors D.labels.1 x).card≤9 := by
  obtain ⟨S⟩:=paired_star M B deep
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  let U:=StarSet D x∪Finset.univ.image S.opposite
  let F:=kept A
  let a:=area T d
  let k:=(neighbors D.labels.1 x).card
  obtain ⟨size,subset,identity⟩:=account A M T hb hn
  have inside : U⊆F:=S.inside.trans subset
  have cnt : U.card=2*k:=S.card_union
  have rem:=Finset.card_sdiff_add_card_eq_card inside
  have nc : (F\U).card+2*k=24 := by simpa only [cnt,show F.card=24 from size] using rem
  have nr : ((F\U).card:ℝ)+2*(k:ℝ)=24 := by exact_mod_cast nc
  have ceil:=Finset.sum_le_sum (s:=F\U) (fun f h=>absolute_cap T pos M cap
    (Finset.mem_sdiff.mp (show f∈kept A from (Finset.mem_sdiff.mp h).1)).1)
  simp only [Finset.sum_const,nsmul_eq_mul] at ceil
  have both:=S.high_area 0 M cap T pos
  have allowance : (B17.K10.Classification.SeventeenTen.HighPair.allowance.get 0:ℝ)=3/4 := by
    rw [show B17.K10.Classification.SeventeenTen.HighPair.allowance.get 0=(3/4:ℚ) from rfl]
    norm_num
  have rate : (B17.K10.Classification.SeventeenTen.HighPair.angleRate.get 0:ℝ)=9/4 := by
    rw [show B17.K10.Classification.SeventeenTen.HighPair.angleRate.get 0=(9/4:ℚ) from rfl]
    norm_num
  rw [allowance,rate] at both
  change (∑ f∈U,a f)≤(k:ℝ)*(3/4)+(9/4)*(2*Real.pi) at both
  have plus:=Finset.sum_sdiff (f:=a) inside
  have floor:=mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.B16.Classification.SixteenNet.original A Y M cap hb) (sq_nonneg (q:ℝ))
  rw [←identity] at floor
  have constant : (27:ℝ)<(q:ℝ)^2*((DiskCovering.N29.Lower.B16.Classification.SixteenNet.target:ℝ)*(Root.cap:ℝ)^2) := by norm_num [q,DiskCovering.N29.Lower.B16.Classification.SixteenNet.target,Root.cap]
  by_contra! high
  have k10 : (10:ℝ)≤k := by exact_mod_cast (show 10≤k by omega)
  change (∑ f∈F\U,a f)≤((F\U).card:ℝ)*(13/10) at ceil
  change (q:ℝ)^2*((DiskCovering.N29.Lower.B16.Classification.SixteenNet.target:ℝ)*(Root.cap:ℝ)^2)≤∑ f∈F,a f at floor
  linarith only [constant,floor,ceil,both,plus,nr,k10,Real.pi_lt_d4]

end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingStar
