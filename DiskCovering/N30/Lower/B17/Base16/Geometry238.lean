module

public import DiskCovering.N30.Lower.B17.Base16.Geometry232
public import DiskCovering.N30.Lower.B17.Base16.Geometry237
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourBill
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.TwoFiveStars
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r) (m : Mdl)

structure Frame (table : R→Finset V) where
  v : V→Fin D.m
  F : R→D.Face
  tags : ∀i,(F i).val=(table i).image v
  injective : Function.Injective F
  deep : ∀b:Bool,v (center b)∈deepSites D.center
  unique : ∀(b:Bool)(j:V),v j=v (center b) ↔ j=center b
  central : Finset.univ.image (fun j:Fin 15=>F (core j))=layer D (Q D) 3
  collar : Finset.univ.image (fun j:I=>F (rim j))=layer D (Q D) 2
  owner : ∀j:I,sector D (Finset.univ\Q D) (F (rim j))=angleAt (v (owner j)) (F (rim j))

variable (T : Frame D (fset m))

theorem labels (i : R) :
    (T.F i).val={T.v (corners m i).1,T.v (corners m i).2.1,T.v (corners m i).2.2} := by
  simp only [T.tags,fset,Finset.image_insert,Finset.image_singleton]

theorem neq {α : Type*} [DecidableEq α] {a b c : α} (card : ({a,b,c}:Finset α).card=3) :
    a≠b ∧ a≠c ∧ b≠c := by
  constructor
  · rintro h;subst b
    have l:=(Finset.card_le_two : ({a,c}:Finset α).card≤2)
    simp at card;omega
  constructor
  · rintro h;subst c
    have l:=(Finset.card_le_two : ({a,b}:Finset α).card≤2)
    have e : ({a,b,a}:Finset α)={a,b} := by ext t;simp [or_comm]
    rw [e] at card;omega
  · rintro h;subst c
    have l:=(Finset.card_le_two : ({a,b}:Finset α).card≤2)
    simp at card;omega

private theorem distinct (i : R) :
    let t:=corners m i
    T.v t.1≠T.v t.2.1 ∧ T.v t.1≠T.v t.2.2 ∧ T.v t.2.1≠T.v t.2.2 :=
  neq ((labels D m T i) ▸ (T.F i).card)

def distance (u : Edge) := DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (T.v u.1) (T.v u.2)
private theorem edge_sq (a b : V) : distance D m T (edge a b)=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (T.v a) (T.v b) := by
  by_cases h : a≤b
  · simp [distance,edge,min_eq_left h,max_eq_right h]
  · have b' : b≤a := le_of_not_ge h
    simpa [distance,edge,min_eq_right b',max_eq_left b'] using DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.comm D (T.v b) (T.v a)

private theorem star_set (b:Bool) : Finset.univ.image (fun i:Fin 4=>T.F (head (part b i)))=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center (T.v (center b)) := by
  ext f
  constructor
  · intro inp
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp inp
    rw [mem_star,labels,(verified m).1 b j];simp
  · intro hf
    have mem:=(mem_star _ _).mp hf
    have on:=at_deep D (T.deep b) mem
    rw [←T.central] at on
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp on
    rw [T.tags] at mem
    obtain ⟨u,hu,eq⟩:=Finset.mem_image.mp mem
    have index:=((verified m).2.1 b (core j)).mp (((T.unique b u).mp eq) ▸ hu)
    obtain ⟨i,ident⟩:=index
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg T.F ident.symm⟩

private theorem four (b:Bool) :
    (∑j:Fin 4,area (T.F (head (part b j))) upperRadius)≤
      (1/4:ℝ)*∑j:Fin 4,distance D m T (side m (part b j)) := by
  have raw : ∀(t:Bool)(i j:Fin 4),head (part t i)=head (part t j) → i=j:=by decide
  have inj : Function.Injective (fun j:Fin 4=>T.F (head (part b j))) := T.injective.comp (fun i j=>raw b i j)
  have interior:=mem_interiorSites.mp (Finset.mem_sdiff.mp (T.deep b)).1
  have degree : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center (T.v (center b))).card=4 := by
    rw [←star_card D.normalizedCover interior,←star_set D m T,Finset.card_image_of_injective _ inj];simp
  have e:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.physical D interior degree
  rw [←star_set D m T,Finset.sum_image inj.injOn,Finset.sum_image inj.injOn] at e
  have support (j:Fin 4) : DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.rod D (T.v (center b)) (T.F (head (part b j)))=distance D m T (side m (part b j)) := by
    have n:=distinct D m T (head (part b j))
    dsimp only at n
    have ids:=labels D m T (head (part b j))
    rw [(verified m).1 b j] at ids n
    rw [side,edge_sq]
    exact DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D ids n.1 n.2.1 n.2.2
  simpa only [support] using e

private theorem common_side (hU:D.rho<upperRadius) (j:Fin 8) : distance D m T (side m j)≤4 := by
  let t:=corners m (head j)
  let f:=T.F (head j)
  have ids:=labels D m T (head j)
  have n:=distinct D m T (head j)
  obtain ⟨r,r0,r1,_,_,sq,_,_⟩:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.circle_data D hU f (s:=T.v t.1) (C:=T.v t.2.1) (B:=T.v t.2.2)
    (by rw [show f.val=_ from ids];simp [t]) (by rw [show f.val=_ from ids];simp [t])
    (by rw [show f.val=_ from ids];simp [t]) n.1 n.2.1 n.2.2
  change distance D m T (edge t.2.1 t.2.2)≤4
  rw [edge_sq,DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.comm D (T.v t.2.1) (T.v t.2.2),sq]
  have rad : r^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
  have sin : (Real.sin (angleAt (T.v t.1) f))^2≤1:=by nlinarith only [Real.sin_sq_add_cos_sq (angleAt (T.v t.1) f),sq_nonneg (Real.cos (angleAt (T.v t.1) f))]
  nlinarith only [rad,sin,mul_nonneg (sub_nonneg.mpr sin) (sq_nonneg r)]

theorem two (hU:D.rho<upperRadius) :
    (∑j:Fin 8,area (T.F (head j)) upperRadius)≤
    (∑j:Fin 8,(weight m j:ℝ)*distance D m T (side m j))+(∑j:Fin 8,(1-4*(weight m j:ℝ))) := by
  let d:=fun j:Fin 8=>distance D m T (side m j)
  let a:=fun j:Fin 8=>area (T.F (head j)) upperRadius
  have split (u:Fin 8→ℝ) : (∑j:Fin 8,u j)=(∑j:Fin 4,u (part false j))+(∑j:Fin 4,u (part true j)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    unfold part
    norm_num; ring
  have both : (∑j:Fin 8,a j)≤(1/4:ℝ)*∑j:Fin 8,d j:=by
    rw [split a,split d,mul_add]
    exact add_le_add (four D m T false) (four D m T true)
  have each (j:Fin 8) : (1/4:ℝ)*d j≤(weight m j:ℝ)*d j+(1-4*(weight m j:ℝ)) := by
    unfold weight
    split
    · norm_num
    · have bound:=common_side D m T hU j
      norm_num only [Rat.cast_zero,zero_mul,zero_add,mul_zero,sub_zero]
      dsimp only [d]
      linarith only [bound]
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at all
  exact both.trans all

private theorem individual (hU : D.rho<upperRadius) (i : Fin 18) :
    area (T.F (tail i)) upperRadius + ((charge m i).a:ℝ)*angleAt (T.v (corners m (tail i)).1) (T.F (tail i))+
      product m i (distance D m T)≤((charge m i).cap:ℝ) := by
  let t:=corners m (tail i)
  let f:=T.F (tail i)
  have ids:=labels D m T (tail i)
  have n:=distinct D m T (tail i)
  have prices:=(verified m).2.2.2.1 i
  have sign : (charge m i).a≤0 := by rw [prices.1];split <;> norm_num
  have paid:=DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast.physicalFast D hU (charge m i) sign (by rw [prices.2.1]) prices.2.2
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.scalar m i) f (x:=T.v t.1) (y:=T.v t.2.1) (z:=T.v t.2.2)
    (by rw [show f.val=_ from ids];simp [t]) (by rw [show f.val=_ from ids];simp [t])
    (by rw [show f.val=_ from ids];simp [t]) n.1 n.2.1 n.2.2
  rw [prices.2.1] at paid
  simp only [product,edge_sq]
  dsimp only [t,f] at paid
  norm_num only [Rat.cast_zero,zero_mul,add_zero] at paid
  linarith only [paid]

private theorem splitRows (cost : R→ℝ) :
    (∑i:Fin 8,cost (head i))+(∑i:Fin 18,cost (tail i))=
    (∑i:Fin 15,cost (core i))+(∑i:I,cost (rim i)) := by
  have hi : Function.Injective head := fun _ _ h=>Fin.ext (by simpa only [head,Fin.val_castAdd] using congrArg Fin.val h)
  have ti : Function.Injective tail := fun _ _ h=>Fin.ext (by have v:=congrArg Fin.val h;simp [tail] at v;omega)
  have ci : Function.Injective core := fun _ _ h=>Fin.ext (by simpa only [core,Fin.val_castAdd] using congrArg Fin.val h)
  have ri : Function.Injective rim := fun _ _ h=>Fin.ext (by have v:=congrArg Fin.val h;simp [rim] at v;omega)
  rw [←Finset.sum_image hi.injOn,←Finset.sum_image ti.injOn,←Finset.sum_union (by decide),
    show Finset.univ.image head ∪ Finset.univ.image tail=Finset.univ by decide,
    ←Finset.sum_image ci.injOn,←Finset.sum_image ri.injOn,←Finset.sum_union (by decide),
    show Finset.univ.image core ∪ Finset.univ.image rim=Finset.univ by decide]

private theorem owner_sum : (∑i:Fin 18,((charge m i).a:ℝ)*angleAt (T.v (corners m (tail i)).1) (T.F (tail i)))=
    -0.64*∑f∈layer D (Q D) 2,sector D (Finset.univ\Q D) f := by
  have point (i : Fin 18) : ((charge m i).a:ℝ)*angleAt (T.v (corners m (tail i)).1) (T.F (tail i))=
      if h : 15≤(tail i).val then -0.64*sector D (Finset.univ\Q D) (T.F (tail i)) else 0 := by
    rw [((verified m).2.2.2.1 i).1]
    by_cases h : 15≤(tail i).val
    · let j:I:=⟨(tail i).val-15,by have := (tail i).isLt;omega⟩
      have e : tail i=rim j:=Fin.ext (by change (tail i).val=15+((tail i).val-15);omega)
      rw [ite_eq_left h,dite_eq_left h,e,((verified m).2.2.1 j).1,T.owner]
      norm_num
    · simp [h]
  have injRim : Function.Injective (fun j:I=>T.F (rim j)) :=
    fun i j e=>Fin.ext (by have v:=congrArg Fin.val (T.injective e);change 15+i.val=15+j.val at v;omega)
  rw [Finset.sum_congr rfl (fun i _=>point i),←T.collar,Finset.sum_image injRim.injOn]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.reduceSucc]
  norm_num [tail,rim]; ring

include T in
theorem ceiling (hU : D.rho<upperRadius) : (∑f∈layer D (Q D) 3,area f upperRadius)+
    ∑f∈layer D (Q D) 2,(area f upperRadius-0.64*sector D (Finset.univ\Q D) f)<24.53 := by
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>individual D m T hU i)
  simp only [Finset.sum_add_distrib,cancel,owner_sum D m T] at sum
  have capQ:=(verified m).2.2.2.2
  have capR : (∑i:Fin 18,((charge m i).cap:ℝ))+(∑j:Fin 8,(1-4*(weight m j:ℝ)))<24.53 := by
    have h:=(Rat.cast_lt (K:=ℝ)).mpr capQ;push_cast at h;linarith only [h]
  have totals:=splitRows (fun i=>area (T.F i) upperRadius)
  have ci : Function.Injective (fun j:Fin 15=>T.F (core j)) := T.injective.comp (fun _ _ e=>Fin.ext (by simpa only [core,Fin.val_castAdd] using congrArg Fin.val e))
  have oi : Function.Injective (fun j:I=>T.F (rim j)) := T.injective.comp (fun i j e=>Fin.ext (by
    have v:=congrArg Fin.val e;change 15+i.val=15+j.val at v;omega))
  rw [←T.central,←T.collar,Finset.sum_image ci.injOn,Finset.sum_sub_distrib,Finset.sum_image oi.injOn,
    ←Finset.mul_sum,Finset.sum_image oi.injOn]
  rw [←T.collar,Finset.sum_image oi.injOn] at sum
  linarith only [sum,capR,two D m T hU,totals]

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourBill
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralBarrier
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {rev : Bool}
local notation "r₀" => optimalRadius M.count

/-- The four equality charts eliminate every non-ear case in the five
six-rod words. Both matrix cuts are paid on the same seven actual faces
and on the same original deep five-star. -/
theorem no_nonEar (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (H : FullReadings M C h) (hk : H.rim.K=11)
    (word : LongCells.SixPlain.Strips.Whole.digits H.rim rev ∈ LongCells.SixPlain.Strips.Inside.finalWords) (T : LongCells.SixPlain.Strips.Inside.Sides M H.rim rev) : T.left=T.right := by
  by_contra ne
  let R := H.rim
  have b : (((Classification.MinimumStress.original M).val).B)=16 := M.trace_initial.symm ▸ hb
  have hm : (((Classification.MinimumStress.original M).val).m)=30 := M.trace_initial.symm ▸ hn
  have only := only_euler_word M hn hb S A two H hk word T ne
  obtain ⟨_,_,_,_,u,hu,du,whereAt⟩ := (adjacent_census M hn hb S A two H hk word T).2 ne
  let side := deepSide M R T
  have use : ∃ plus : Bool, side plus∈deepSites (((Classification.MinimumStress.original M).val).center) ∧ (neighbors (((Classification.MinimumStress.original M).val).center) (side plus)).card=5 := by
    rcases whereAt with rfl | rfl
    · exact ⟨false,hu,du⟩
    · exact ⟨true,hu,du⟩
  obtain ⟨plus,deep,degree⟩ := use
  obtain ⟨L,U,mid,_,_,_,_,core,star,ml,mr⟩ := euler_fans M hn hb S A two H hk word T ne
  have inner : mid∉collarSet R := by
    have hmid : mid∈LongCells.SixPlain.Strips.Eleven.innerStar R R.mark := by rw [star]; simp
    exact (Finset.mem_sdiff.mp hmid).2
  have yz := (LongCells.SixPlain.Strips.Eleven.Deep.original M hn hb S A two H word T).1
  let t := touch M R b T L U plus
  obtain ⟨i,rowMatch⟩ := euler_row plus t
  obtain ⟨mw,_,_,mk⟩ := rowMatch
  have rd : (chartAt i.val).word=LongCells.SixPlain.Strips.Whole.digits R rev := mw.trans only.symm
  obtain ⟨raw,bills,realL,realR⟩ := LongCells.SixPlain.Strips.Eleven.Supplement.Equality.read i plus t mk
  rw [rd] at raw realL realR
  obtain ⟨K,_⟩ := H.roots rev
  let z := eulerPoints M R K b T L U mid plus t
  have collar (u : Site) (low : u.val<70) : z u=LongCells.SixPlain.Strips.Whole.points M R K b u := ite_eq_left low
  have caps := euler_legs M R K b T L U mid plus t rfl core
  have amounts := euler_payments M R K b T L U mid hm hk plus t rfl deep degree yz core ne ml mr inner
  have mirrors := core_mirrors M R K b T z collar 70 71 rfl rfl
  apply impossible M R K b hn hb S A two H.filling H.legs i z rd collar
  intro bill seen
  rcases List.mem_append.mp seen with rod | amt
  · obtain ⟨v,hit,rfl⟩ := List.mem_map.mp rod
    rw [raw] at hit
    rcases List.mem_append.mp hit with roots | rest
    · rcases List.mem_append.mp roots with left | right
      · rcases List.mem_append.mp left with leg | mirror
        · exact cap_edges M (caps 0) leg
        · rw [List.mem_singleton] at mirror; exact mirror ▸ mirrors.1
      · rcases List.mem_append.mp right with leg | mirror
        · exact cap_edges M (caps 1) leg
        · rw [List.mem_singleton] at mirror; exact mirror ▸ mirrors.2
    rcases List.mem_append.mp rest with old | fresh
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at old
      rcases old with rfl | rfl
      · exact LongCells.SixPlain.Strips.Eleven.Supplement.Short.old_rod M R K b z collar false realL
      · exact LongCells.SixPlain.Strips.Eleven.Supplement.Short.old_rod M R K b z collar true realR
    obtain ⟨k,_,leg⟩ := List.mem_flatMap.mp fresh
    exact cap_edges M (caps k) leg
  · obtain ⟨q,hit,rfl⟩ := List.mem_map.mp amt
    rw [bills] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact amounts.1
    · exact amounts.2

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenBinding
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Separator.SmallSide
open scoped Classical
abbrev I := Fin 10
abbrev Z := Fin 14
def shell (i:I) : Z:=Fin.castAdd 4 i
def deep (i:Fin 4) : Z:=Fin.natAdd 10 i
def num : DiskCovering.N30.Lower.B17.Base16.B16.TenForm.Label→Z:=Sum.elim shell deep
def faces (m:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl) := (DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.original m).image (Finset.image num)
def slot (s:I) (n:ℕ) (i:I) := s+(if n%2=1 then -i else i)

def move (s:I) (a:ℕ) (p:Fin 4→Fin 4) (z:Z) : DiskCovering.N30.Lower.B17.Base16.B16.TenForm.Label :=
  if h:z.val<10 then Sum.inl (slot s a ⟨z.val,h⟩) else Sum.inr (p ⟨z.val-10,by omega⟩)
theorem shell_move (s:I) (a:ℕ) (p:Fin 4→Fin 4) (i:I) : move s a p (shell i)=Sum.inl (slot s a i):=dite_eq_left i.isLt
theorem deep_move (s:I) (a:ℕ) (p:Fin 4→Fin 4) (i:Fin 4) : move s a p (deep i)=Sum.inr (p i):=by fin_cases i <;> rfl

theorem move_injective (s:I) (a:ℕ) (p:Fin 4→Fin 4) (pi:Function.Injective p) : Function.Injective (move s a p) := by
  have bij:∀z:Z,(∃i:I,z=shell i) ∨ ∃i:Fin 4,z=deep i:=by decide
  have sh:Function.Injective (slot s a):=by
    intro i j eq
    unfold slot at eq
    split at eq
    · exact neg_injective (add_left_cancel eq)
    · exact add_left_cancel eq
  intro i j eq
  rcases bij i with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases bij j with ⟨w,rfl⟩|⟨w,rfl⟩
  · rw [shell_move,shell_move] at eq;exact congrArg shell (sh (Sum.inl.inj eq))
  · rw [shell_move,deep_move] at eq;contradiction
  · rw [deep_move,shell_move] at eq;contradiction
  · rw [deep_move,deep_move] at eq;exact congrArg deep (pi (Sum.inr.inj eq))

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P:Data M.diagram.center (originalBlock M.root)) (hk:P.size=10)

structure Placement (k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl) where
  point : Z ↪ Fin M.diagram.m
  start : I
  action : ℕ
  rim_order : ∀j:I,point (shell j)=site M P hk (slot start action j)
  inside : ∀i:Fin 4,point (deep i)∈deepSites M.diagram.center
  originalFaces : (faces k).image (Finset.image point)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q

theorem mount {F:DiskCovering.N30.Lower.B17.Base16.B16.TenForm.Form} {v:Fin 4 ↪ Fin M.diagram.m} (G:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Physical M F.kind v)
    (actual:(DiskCovering.N30.Lower.B17.Base16.B16.TenForm.code F).image (Finset.image (DiskCovering.N30.Lower.B17.Base16.B16.TenGeometry.point M P hk v))=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q)
    (k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl) (s:I) (a:ℕ) (p:Fin 4→Fin 4) (pi:Function.Injective p)
    (same:(faces k).image (Finset.image (move s a p))=DiskCovering.N30.Lower.B17.Base16.B16.TenForm.code F) : Nonempty (Placement M P hk k) := by
  let w:=DiskCovering.N30.Lower.B17.Base16.B16.TenGeometry.point M P hk v
  let z:Z ↪ Fin M.diagram.m:=⟨w ∘ move s a p,(DiskCovering.N30.Lower.B17.Base16.B16.TenGeometry.injective M P hk v G.labels).comp (move_injective s a p pi)⟩
  refine ⟨⟨z,s,a,?_,?_,?_⟩⟩
  · intro i;change w (move s a p (shell i))=_;rw [shell_move];rfl
  · intro i;change w (move s a p (deep i))∈_;rw [deep_move]
    exact G.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (p i))
  · have comp : (Finset.image w) ∘ (Finset.image (move s a p))=Finset.image z := by
      funext f
      rw [Function.comp_apply,Finset.image_image]
      rfl
    rw [←same,Finset.image_image,comp] at actual
    exact actual

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenBinding
end
