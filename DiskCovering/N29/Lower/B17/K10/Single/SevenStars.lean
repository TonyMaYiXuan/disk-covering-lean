module

public import DiskCovering.N29.Lower.B17.K10.Single.Triangle
public import DiskCovering.N29.Lower.B17.K10.HighArea
meta import DiskCovering.N29.Lower.B17.K10.Single.Triangle
meta import DiskCovering.N29.Lower.B17.K10.HighArea

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Stars
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (PairedStar StarSet)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim tripleArea)
open DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped Classical BigOperators

abbrev Mode := Fin 3
def weight : Mode → ℚ := ![0,103/1000,-103/1000]
def rate : Mode → ℚ := ![401/1000,802/1000,0]
def roof : Mode → ℚ := ![9098/10000,8018/10000,1018/1000]
def atApex (q : ℚ) : Fin 3 → ℚ := ![q,0,0]

theorem checked : ∀ i : Mode,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.checked (atApex (weight i)) (atApex (rate i)) (roof i)=true:=by native_decide

noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}

theorem fee (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (T:Orientation D.labels)
    (pos:∀ f,0<tripleArea d (T.val f)) (i:Mode) {f : Finset (Fin n)} (actual:f∈D.labels.1)
    {x a b:Fin n} (hx:x∈f) (ha:a∈f) (hb:b∈f) (xa:x≠a) (xb:x≠b) (ab:a≠b) :
    area T d f+(weight i:ℝ)*sqDist (p d a) (p d b)-(rate i:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x≤(roof i:ℝ):=by
  let v:Fin 3→Fin n:=![x,a,b]
  have inj:Function.Injective v:=by
    intro s t h;fin_cases s <;> fin_cases t <;> simp_all [v]
  have hit:Finset.univ.image v=f:=by
    have eq:=B15.Classification.AnnularPrice.Cluster.pos_three actual hx ha hb xa xb ab
    rw [←eq]
    ext j
    simp [v,Fin.exists_fin_succ,eq_comm]
  have bill:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.triangle_fee M cap T pos v inj (hit.symm ▸ actual) (atApex (weight i)) (atApex (rate i)) (roof i) (checked i)
  simpa [hit,Fin.sum_univ_three,v,atApex] using bill

/-- One ordered pair uses its real shared rod with opposite prices in the two triangles. -/
theorem pair (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (T:Orientation D.labels)
    (pos:∀ f,0<tripleArea d (T.val f)) {f g : Finset (Fin n)} (hf:f∈D.labels.1) (hg:g∈D.labels.1)
    {x y a b:Fin n} (xf:x∈f) (af:a∈f) (bf:b∈f) (yg:y∈g) (ag:a∈g) (bg:b∈g)
    (xa:x≠a) (xb:x≠b) (ya:y≠a) (yb:y≠b) (ab:a≠b) :
    area T d f+area T d g≤18198/10000+(802/1000:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x:=by
  have h:=fee M cap T pos 1 hf xf af bf xa xb ab
  have k:=fee M cap T pos 2 hg yg ag bg ya yb ab
  norm_num [roof,rate,weight] at h k
  linarith only [h,k]

theorem actual (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (T:Orientation D.labels)
    (pos:∀ f,0<tripleArea d (T.val f)) {x:Fin n} (S:PairedStar D x) (seven:(neighbors D.labels.1 x).card=7) :
    (∑ f∈StarSet D x,area T d f)≤889/100 ∧
    (∑ f∈StarSet D x ∪ Finset.univ.image S.opposite,area T d f)≤17781/1000:=by
  have each (f:↥(StarSet D x)) :
      area T d f.val≤9098/10000+(401/1000:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f.val x ∧
      area T d f.val+area T d (S.opposite f)≤18198/10000+(802/1000:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f.val x:=by
    obtain ⟨real,member⟩:=Finset.mem_filter.mp f.property
    have two:(f.val.erase x).card=2:=by rw [Finset.card_erase_of_mem member,(D.incidences.faces _ real).1]
    obtain ⟨a,b,ab,edge⟩:=Finset.card_eq_two.mp two
    have ea:a∈f.val.erase x:=edge.symm ▸ (by simp)
    have eb:b∈f.val.erase x:=edge.symm ▸ (by simp)
    obtain ⟨ax,af⟩:=Finset.mem_erase.mp ea
    obtain ⟨bx,bf⟩:=Finset.mem_erase.mp eb
    have first:=fee M cap T pos 0 real member af bf ax.symm bx.symm ab
    have hg:=S.actual f
    have extra:¬S.opposite f⊆{a,b}:=by
      intro sub;have count:=Finset.card_le_card sub
      rw [(D.incidences.faces _ hg).1,Finset.card_pair ab] at count;omega
    obtain ⟨y,yg,others⟩:=Finset.not_subset.mp extra
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at others
    refine ⟨?_,pair M cap T pos real hg member af bf yg (S.shared f ea) (S.shared f eb) ax.symm bx.symm others.1 others.2 ab⟩
    norm_num [roof,rate,weight] at first;linarith only [first]
  have p:=Finset.sum_le_sum (s:=Finset.univ) (fun f _=>(each f).1)
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun f _=>(each f).2)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    Finset.sum_coe_sort,S.degree,seven,Nat.cast_ofNat] at p q
  rw [Finset.sum_coe_sort (StarSet D x) (fun f => DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x),S.angles] at p q
  rw [Finset.sum_union S.disjoint,Finset.sum_image S.opposite.injective.injOn]
  constructor <;> linarith only [p,q,Real.pi_lt_d4]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Stars
