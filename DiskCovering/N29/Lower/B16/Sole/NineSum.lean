module

public import DiskCovering.N29.Lower.B16.Sole.NineFaces
public import DiskCovering.N29.Lower.Classification.AnnularRimSum

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.AnnularPrice B15.Classification.AnnularPrice B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open scoped Classical BigOperators
def bill (j : Fin 4) : ℚ :=
  let (a,b,c,h):=nineCounts.get j
  9*ordinary j+h*(joined j-ordinary j)+a*(13/10)+b*(195737/100000)+c*(2*1321/1000)

theorem bill_gap : ∀ j : Fin 4,bill j+2*mu j*(3141593/1000000)+1/20<20*(3141592/1000000)-16*(633/250) :=
  by decide +kernel

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} (P : ShellPatch (positiveOwners d) Q D.labels.1)

theorem partition (A : Autonomous d mark r D.labels Q) (size : P.size=12) (nQ : Q.card=13)
    (hn : n=29) (hb : (positiveOwners d).card=16)
    {S : FaceSet n} (rows : S⊆row D 2) (sc : S.card=(positiveOwners d).card) :
    F D Q∪Finset.univ.image (outerFace P)=D.labels.1\S := by
  let G:=F D Q
  let U:=Finset.univ.image (outerFace P)
  have pc:=P.face_count
  have fc:=D.incidences.face_count
  have central : G.card=12:=by change (onBlock D.labels.1 Q).card=12;omega
  have total : D.labels.1.card=40:=by omega
  have cycle : Frame P.size:=size.symm ▸ frame12
  have inj:=outer_injective P A cycle
  have us : U.card=12:=by
    change (Finset.univ.image (outerFace P)).card=12
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,size]
  have cz {f : Finset (Fin n)} (h : f∈G) : f∩positiveOwners d=∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr (fun _ m=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp h).2 m)))
  have u1 {f : Finset (Fin n)} (h : f∈U) : f∈row D 1:=by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h;exact row_one P A i
  have dis : Disjoint G U:=Finset.disjoint_left.mpr (fun f g u=>by
    have h:=(Finset.mem_filter.mp (u1 u)).2;rw [cz g,Finset.card_empty] at h;omega)
  have subS : S⊆D.labels.1:=fun _ m=>(Finset.mem_filter.mp (rows m)).1
  have part : G∪U=D.labels.1\S:=by
    apply Finset.eq_of_subset_of_card_le
    · intro f h
      rcases Finset.mem_union.mp h with g|u
      · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp g).1,fun m=>?_⟩
        have v:=(Finset.mem_filter.mp (rows m)).2;rw [cz g,Finset.card_empty] at v;omega
      · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (u1 u)).1,fun m=>?_⟩
        have v:=(Finset.mem_filter.mp (rows m)).2;have w:=(Finset.mem_filter.mp (u1 u)).2;omega
    · rw [Finset.card_union_of_disjoint dis,central,us,Finset.card_sdiff_of_subset subS,total,sc,hb]
  exact part

theorem remaining (A : Autonomous d mark r D.labels Q) (size : P.size=12) (nQ : Q.card=13)
    (hn : n=29) (hb : (positiveOwners d).card=16) (t : Orientation D.labels) (rate : ℚ)
    {S : FaceSet n} (rows : S⊆row D 2) (sc : S.card=(positiveOwners d).card) :
    (∑ f∈D.labels.1\S,charged rate t f)=(∑ f∈F D Q,area t d f)+∑ i,charged rate t (outerFace P i) := by
  let G:=F D Q
  let U:=Finset.univ.image (outerFace P)
  have inj:=outer_injective P A (size.symm ▸ frame12)
  have cz {f : Finset (Fin n)} (h : f∈G) : f∩positiveOwners d=∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr (fun _ m=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp h).2 m)))
  have dis : Disjoint G U:=Finset.disjoint_left.mpr (fun f g u=>by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp u
    have h:=(Finset.mem_filter.mp (row_one P A i)).2
    rw [cz g,Finset.card_empty] at h;omega)
  have part : G∪U=D.labels.1\S:=partition P A size nQ hn hb rows sc
  have pay : (∑ f∈G,charged rate t f)=∑ f∈G,area t d f:=by
    apply Finset.sum_congr rfl;intro f h;simp [charged,ownerAngle,cz h]
  have edges : (∑ f∈U,charged rate t f)=∑ i,charged rate t (outerFace P i):=Finset.sum_image inj.injOn
  rw [←part,Finset.sum_union dis,pay,edges]

theorem required (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (coarse : 10/49≤r) (size : P.size=12) (nQ : Q.card=13) (hn : n=29) (hb : (positiveOwners d).card=16)
    (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (t : Orientation D.labels)
    (pa : ∀ f,0<tripleArea d (t.val f)) :
    20*Real.pi-16*(633/250)≤∑ f∈F D Q,charge P t f := by
  let G:=F D Q
  obtain ⟨S,rows,sc,lower⟩:=rim_required outer 32 (by norm_num [outer]) outer_checked M coarse hu (by omega) none t pa
  have part:=remaining P A size nQ hn hb t outer.rate rows sc
  have byFace : (∑ f∈G,∑ i∈slots P f,charged outer.rate t (outerFace P i))=
      ∑ i,charged outer.rate t (outerFace P i):=Finset.sum_fiberwise_of_maps_to
        (fun i (_ : i∈(Finset.univ : Finset (Fin P.size)))=> P.inside_mem i) _
  change 2*Real.pi*((outer.slope:ℝ)+outer.rate)+((positiveOwners d).card:ℝ)*outer.intercept≤
    ∑ f∈D.labels.1\S,charged outer.rate t f at lower
  rw [hb,part,←byFace,←Finset.sum_add_distrib] at lower
  change 20*Real.pi-16*(633/250)≤∑ f∈G,charge P t f
  convert lower using 1 <;> first | rfl | (norm_num [outer]; ring)

theorem upper (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (t : Orientation D.labels) (pa : ∀ f,0<tripleArea d (t.val f)) (size : P.size=12)
    {x : Fin n} (C : Circle D Q x) (degree : (neighbors D.labels.1 x).card=9)
    (j : Fin 4) (whereAt : nineCounts.get j=(cells P (pure D Q x) 0,cells P (pure D Q x) 1,
      cells P (pure D Q x) 2,cells P (stars D Q x) 1)) :
    (∑ f∈F D Q,charge P t f)≤(bill j:ℝ)+2*(mu j:ℝ)*Real.pi := by
  let S:=pure D Q x
  let G:=stars D Q x
  let k:=arity P
  have pick (H : FaceSet n) (i : ℕ) (z : ℝ) :
      (∑ f∈H,if k f=i then z else 0)=(cells P H i:ℝ)*z:=by
    rw [←Finset.sum_filter];simp [cells,k]
  have separate (f) (mem : f∈S) : k f≤2:=(counts P size x
    (Finset.mem_sdiff.mp (C.sole.symm ▸ Finset.mem_singleton_self x)).2 (Finset.mem_filter.mp mem).1).1
  have purePrice : (∑ f∈S,(priceAt j false (k f):ℝ))=
      (cells P S 0:ℝ)*(13/10)+(cells P S 1:ℝ)*(195737/100000)+(cells P S 2:ℝ)*(2*1321/1000):=by
    rw [←pick,←pick,←pick,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f mem
    have lim:=separate f mem
    rcases (show k f=0 ∨ k f=1 ∨ k f=2 by omega) with e|e|e <;> simp [e,priceAt]
  have starPrice : (∑ f∈G,(priceAt j true (k f):ℝ))=9*(ordinary j:ℝ)+(cells P G 1:ℝ)*((joined j:ℝ)-ordinary j):=by
    have num : G.card=9:=C.star.2.1.trans degree
    have start : 9*(ordinary j:ℝ)=(∑ _f∈G,(ordinary j:ℝ)):=by simp [num]
    rw [start,←pick,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    by_cases e : k f=1 <;> simp [priceAt,e]
  have starsPay:=Finset.sum_le_sum (s:=G) (f:=fun f=>charge P t f-(mu j:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)
    (g:=fun f=>(priceAt j true (k f):ℝ)) (fun f h=>by
      simpa only [(Finset.mem_filter.mp h).2,ite_true,decide_true] using face P A M hu t pa size C j (Finset.mem_filter.mp h).1)
  have purePay:=Finset.sum_le_sum (s:=S) (f:=charge P t) (g:=fun f=>(priceAt j false (k f):ℝ)) (fun f h=>by
    simpa only [(Finset.mem_filter.mp h).2,ite_false,decide_false,sub_zero] using face P A M hu t pa size C j (Finset.mem_filter.mp h).1)
  have sumAngles : (∑ f∈G,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)=2*Real.pi:=C.star.2.2
  rw [starPrice,Finset.sum_sub_distrib,←Finset.mul_sum,sumAngles] at starsPay
  rw [purePrice] at purePay
  have all:=Finset.sum_filter_add_sum_filter_not (F D Q) (fun f=>x∈f) (charge P t)
  change (∑ f∈G,charge P t f)+(∑ f∈S,charge P t f)=_ at all
  unfold bill;rw [whereAt];push_cast
  nlinarith only [starsPay,purePay,all]

/-- Exclusion on the physical 29-site, 16-owner complex. The counted
nine-star selects the tariff, the boundary budget and all charges use one
orientation of the same retained faces. -/
theorem exclude (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (hu : r≤(Root.cap:ℝ)) (size : P.size=12) (nQ : Q.card=13) (hn : n=29)
    (hb : (positiveOwners d).card=16) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    {x : Fin n} (C : Circle D Q x) (degree : (neighbors D.labels.1 x).card=9) : False := by
  obtain ⟨j,addr⟩:=identified _ (nine P A (by omega) C size nQ degree)
  obtain ⟨t,pos⟩:=D.incidences.recurs.original_orientation M
  have l:=required P A M hu coarse size nQ hn hb none t pos
  have h:=upper P A M hu t pos size C degree j addr
  have gap := (Rat.cast_lt (K:=ℝ)).mpr (bill_gap j)
  push_cast at gap
  have mm : (0:ℝ)≤mu j:=by exact_mod_cast (gaps j).1
  have u:=mul_le_mul_of_nonneg_left Real.pi_lt_d6.le (mul_nonneg (by norm_num : 0≤(2:ℝ)) mm)
  linarith only [gap,l,h,u,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice
