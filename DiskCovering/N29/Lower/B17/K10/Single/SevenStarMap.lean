module

public import DiskCovering.N29.Lower.B17.K10.Single.SevenStars
public import DiskCovering.N29.Lower.B17.K10.Single.PairSurface
meta import DiskCovering.N29.Lower.B17.K10.Single.SevenStars
meta import DiskCovering.N29.Lower.B17.K10.Single.PairSurface

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Stars
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner PairedStar StarSet inner paired_star)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.Energy.Schur.Exact.HermitianSchur DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open scoped Classical BigOperators Fin.NatCast

def enumerate (k : Cell) (i : Node) (j : Fin 7) : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Face := (star k i false).getD j.val 0

theorem traces : ∀ k : Cell,∀ i : Node,i=20 ∨ i=21 → Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree k (if i=20 then 10 else 11)=7 →
    List.ofFn (enumerate k i)=star k i false ∧
    List.ofFn (enumerate k i)++List.ofFn (fun j=>beside k i (enumerate k i j))=star k i true ∧
    Function.Injective (fun j=>((enumerate k i j).val:Core)) ∧
    ∀ j,(enumerate k i j).val<12 ∧ i∈verts (named k (enumerate k i j)) ∧
      (verts (named k (enumerate k i j))).erase i⊆verts (named k (beside k i (enumerate k i j))) := by native_decide

noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem mapped_seven (W:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S)
    (inner:Inner D S) (cap:r≤(Root.cap:ℝ)) (i:Node) (actual:i=20∨i=21) (deg7:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key (if i=20 then 10 else 11)=7) (b:Bool) :
    eval W.V ((star C.key i b).flatMap (fun j=>det (named C.key j)))≤
      (if b then 17781/1000 else 889/100:ℝ) := by
  obtain ⟨lo,hi,inj,table⟩:=traces C.key i actual deg7
  let u:Core:=if i=20 then 10 else 11
  have ui:i=coreNode u:=by rcases actual with h|h <;> simp [u,h,coreNode]
  have big:10≤u.val:=by rcases actual with h|h <;> simp [u,h]
  have seven:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key u=7:=deg7
  let x:=label C i
  have ident:x=sites C u:=by dsimp only [x];rw [ui,(original_sites C).2]
  obtain ⟨deep,deg⟩:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner u big
  change sites C u∈S \ shell S (positiveOwners d) D.labels.1 at deep
  change Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key u=(DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 (sites C u)).card at deg
  rw [←ident] at deep deg
  let P:PairedStar D x := (paired_star M A deep).some
  let f:=fun j:Fin 7=>(originalFace C (enumerate C.key i j)).val
  let g:=fun j:Fin 7=>(originalFace C (beside C.key i (enumerate C.key i j))).val
  have incid (j:Fin 7):x∈f j:=by
    change label C i∈(originalFace C _).val
    rw [←face_at];apply Finset.mem_image_of_mem;exact (table j).2.1
  have inject:Function.Injective f:=by
    intro j k eq
    change (originalFace C _).val=(originalFace C _).val at eq
    simp only [originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,ite_eq_left (table j).1,ite_eq_left (table k).1,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.coreFace] at eq
    exact inj ((DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.distinct C A).1 eq)
  have allfaces:Finset.univ.image f=StarSet D x:=by
    apply Finset.eq_of_subset_of_card_le
    · intro h mem;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem
      exact Finset.mem_filter.mpr ⟨(originalFace C _).property,incid j⟩
    · rw [P.degree,←deg,seven,Finset.card_image_of_injective _ inject];decide
  have angles:(∑j,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f j) x)=2*Real.pi:=by
    have a:=P.angles;rw [←allfaces,Finset.sum_image inject.injOn] at a;exact a
  have each (j:Fin 7):
      area W.T d (f j)≤9098/10000+(401/1000:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f j) x ∧
      area W.T d (f j)+area W.T d (g j)≤18198/10000+(802/1000:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f j) x:=by
    have hf:f j∈D.labels.1:=(originalFace C _).property
    have hg:g j∈D.labels.1:=(originalFace C _).property
    have shared:(f j).erase x⊆g j:=by
      intro t ht;obtain ⟨neq,tmem⟩:=Finset.mem_erase.mp ht
      change t∈(originalFace C (enumerate C.key i j)).val at tmem
      change t∈(originalFace C (beside C.key i (enumerate C.key i j))).val
      rw [←face_at] at tmem ⊢
      obtain ⟨v,vhit,rfl⟩:=Finset.mem_image.mp tmem
      apply Finset.mem_image_of_mem
      exact (table j).2.2 (Finset.mem_erase.mpr ⟨fun eq=>neq (congrArg (label C) eq),vhit⟩)
    have two:((f j).erase x).card=2:=by rw [Finset.card_erase_of_mem (incid j),(D.incidences.faces _ hf).1]
    obtain ⟨a,c,ac,edge⟩:=Finset.card_eq_two.mp two
    have ea:a∈(f j).erase x:=edge.symm ▸ (by simp)
    have ec:c∈(f j).erase x:=edge.symm ▸ (by simp)
    obtain ⟨ax,af⟩:=Finset.mem_erase.mp ea
    obtain ⟨cx,cf⟩:=Finset.mem_erase.mp ec
    have extra:¬g j⊆{a,c}:=by
      intro sub;have ct:=Finset.card_le_card sub
      rw [(D.incidences.faces _ hg).1,Finset.card_pair ac] at ct;omega
    obtain ⟨y,yg,other⟩:=Finset.not_subset.mp extra
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at other
    have one:=fee M cap W.T W.positive 0 hf (incid j) af cf ax.symm cx.symm ac
    refine ⟨?_,pair M cap W.T W.positive hf hg (incid j) af cf yg (shared ea) (shared ec)
      ax.symm cx.symm other.1 other.2 ac⟩
    norm_num [weight,rate,roof] at one;linarith only [one]
  have p:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(each j).1)
  have q':=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(each j).2)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,angles] at p q'
  have amount (j:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Face):eval W.V (det (named C.key j))=area W.T d (originalFace C j).val:=by rw [det_value,W.area]
  rw [eval_list]
  cases b with
  | false =>
    rw [show star C.key i false=List.ofFn (enumerate C.key i) from lo.symm,List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,amount,ite_false,Bool.false_eq_true]
    change (∑ j,area W.T d (f j))≤889/100
    linarith only [p,Real.pi_lt_d4]
  | true =>
    rw [show star C.key i true=_ from hi.symm,List.map_append,List.sum_append]
    simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,amount,ite_true]
    change (∑ j,area W.T d (f j))+(∑ j,area W.T d (g j))≤17781/1000
    linarith only [q',Real.pi_lt_d4]
theorem mapped (W:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S)
    (inner:Inner D S) (cap:r≤(Root.cap:ℝ)) (key:C.key=470) (i:Node) (actual:i=20∨i=21) (b:Bool) :
    eval W.V ((star C.key i b).flatMap (fun j=>det (named C.key j)))≤
      (if b then 17781/1000 else 889/100:ℝ) := by
  refine mapped_seven W M A inner cap i actual ?_ b
  rw [key];rcases actual with h|h <;> rw [h] <;> native_decide
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Stars
