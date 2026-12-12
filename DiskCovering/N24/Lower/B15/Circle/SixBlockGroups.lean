module

public import DiskCovering.N24.Lower.B15.Circle.SixBlock

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SixBlock
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.GuardRuns DiskCovering.N24.Lower.B15.ZeroFans Radial.SevenGapData DiskCovering.N24.Lower.B15.Circle.SixBlockData
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
variable (V : Cut D C)
abbrev rot := finRotate 8
def groups := (zeros D C V)ᶜ
def doubles := (groups D C V).filter (fun i=>rot i∈zeros D C V)
def twice (i : Fin 8) := decide (i∈doubles D C V)
def finish (i : Fin 8) := if twice D C V i then rot (rot i) else rot i
def mass (i : Fin 8) := amount D C (V.site i) (twice D C V i)
def arc (i : Fin 8) := (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (value D C V i)
def point (i : Fin 8) := DiskCovering.N24.Lower.B15.Radial.shell D C.rim (V.site i)

structure Groups : Prop where
  six : (groups D C V).card=6
  two : (doubles D C V).card=2
  anchors : ∀ i∈groups D C V,Nonempty (Anchor D C (V.site i) (twice D C V i))
  sites : ∀ i,V.site (finish D C V i)=last C (V.site i) (twice D C V i)
  into : ∀ i∈groups D C V,finish D C V i∈groups D C V
  arrive : ∀ i∈groups D C V,∃ j∈groups D C V,j≠i ∧ finish D C V j=i
  wind : ∑ i∈groups D C V,mass D C V i=1
  resource : ∀ T⊆groups D C V,1-(15-(T.card:ℝ))*(cap:ℝ)≤∑ i∈T,arc D C V i

theorem groups_actual (H : ActualLayer D C) (hr : R≤comparisonRadius) (hb : D.B=15)
    (six : (B14.SupportCircle.used D C.rim).card=6) : Groups D C V := by
  let Z:=zeros D C V
  let S:=groups D C V
  let T:=doubles D C V
  have zg : Z.card = 2 := by
    have count := zero_count D C H V
    rw [six] at count
    change Z.card + 6 = 8 at count
    omega
  have sz : S.card = 6 := by
    change Zᶜ.card = 6
    rw [Finset.card_compl, Fintype.card_fin, zg]
  have mem {i} : i∈S ↔ i∉Z := Finset.mem_compl
  have sep (i) (m : i∈Z) : rot i∉Z := separated D C H hr hb six V i m
  have prev (i) (m : i∈Z) : rot.symm i∈S := mem.mpr (fun h=>
    sep _ h (by simpa only [Equiv.apply_symm_apply] using m))
  have twice_iff (i) : twice D C V i=true ↔ i∈S ∧ rot i∈Z := by
    simp only [twice,decide_eq_true_eq,doubles,Finset.mem_filter];rfl
  have turns : T.image rot=Z := by
    ext i
    constructor
    · rintro h
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hj).2
    · intro h
      refine Finset.mem_image.mpr ⟨rot.symm i,Finset.mem_filter.mpr ⟨prev i h,?_⟩,rot.apply_symm_apply i⟩
      simpa only [Equiv.apply_symm_apply] using h
  have two : T.card=2 := by
    have eq:=congrArg Finset.card turns
    rw [Finset.card_image_of_injective _ rot.injective] at eq
    omega
  have equal (i) (m : rot i∈Z) : value D C V i=value D C V (rot i) := by
    simpa only [Equiv.symm_apply_apply] using (Finset.mem_filter.mp m).2
  have img : S.image (value D C V)=B14.SupportCircle.used D C.rim := by
    ext y
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (V.site i))
    · intro h
      obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨i,rfl⟩:=V.site.surjective v
      by_cases m : i∈Z
      · refine Finset.mem_image.mpr ⟨rot.symm i,prev i m,?_⟩
        exact (Finset.mem_filter.mp m).2
      · exact Finset.mem_image_of_mem _ (mem.mpr m)
  have inj : Set.InjOn (value D C V) (↑S : Set (Fin 8)) := Finset.card_image_iff.mp (by rw [img,six,sz])
  have apart (i : Fin 8) : rot.symm i≠i ∧ rot.symm (rot.symm i)≠i := by
    fin_cases i <;> decide +kernel
  refine ⟨sz,two,?_,?_,?_,?_,?_,?_⟩
  · intro i _
    apply original D C (D.rho_lt.le.trans hr)
    intro e
    have eq:=equal i ((twice_iff i).mp e).2
    change guard D C (V.site i)=guard D C (V.site (rot i)) at eq
    rwa [V.next] at eq
  · intro i
    by_cases yes : twice D C V i = true
    · rw [finish, last, ite_eq_left yes, ite_eq_left yes]
      exact (V.next (rot i)).trans (congrArg (finRotate C.rim.size) (V.next i))
    · rw [finish, last, ite_eq_right yes, ite_eq_right yes]
      exact V.next i
  · intro i hi
    by_cases m : rot i∈Z
    · have yes:=(twice_iff i).mpr ⟨hi,m⟩
      simpa only [finish,yes,ite_true] using mem.mpr (sep _ m)
    · have no : twice D C V i=false := by
        apply Bool.eq_false_iff.mpr
        exact fun e => m ((twice_iff i).mp e).2
      simpa only [finish,no,Bool.false_eq_true,ite_false] using mem.mpr m
  · intro i hi
    let j:=rot.symm i
    have ji : rot j=i := rot.apply_symm_apply _
    by_cases z : j∈Z
    · let k:=rot.symm j
      have kj : rot k=j := rot.apply_symm_apply _
      have m:=prev j z
      have yes:=(twice_iff k).mpr ⟨m,kj.symm ▸ z⟩
      exact ⟨k,m,(apart i).2,by simp only [finish,yes,ite_true,kj,ji]⟩
    · have no : twice D C V j=false := by
        cases e : twice D C V j
        · rfl
        · exact False.elim ((mem.mp hi) (ji ▸ ((twice_iff _).mp e).2))
      exact ⟨j,mem.mpr z,(apart i).1,by simp only [finish,no,Bool.false_eq_true,ite_false,ji]⟩
  · let f:=fun i=>edge D C (V.site i)
    have each (i) : mass D C V i=f i+(if i∈T then f (rot i) else 0) := by
      unfold mass amount f
      rw [←V.next i]
      by_cases hit : i ∈ T
      · have test : twice D C V i = true := decide_eq_true hit
        rw [ite_eq_left test, ite_eq_left hit]
      · have test : twice D C V i ≠ true := fun h => hit (of_decide_eq_true h)
        rw [ite_eq_right test, ite_eq_right hit]
    have filt : S.filter (·∈T)=T := by
      ext i
      exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩
    have add : (∑ i∈T,f (rot i))=∑ i∈Z,f i := by
      rw [←turns,Finset.sum_image (fun _ _ _ _ e=>rot.injective e)]
    change (∑ i∈S,mass D C V i)=1
    simp_rw [each]
    rw [Finset.sum_add_distrib,←Finset.sum_filter,filt,add]
    have comp : Disjoint S Z := Finset.disjoint_left.mpr (fun _ hs hz=>mem.mp hs hz)
    rw [←Finset.sum_union comp,show S∪Z=Finset.univ by simp [S,groups,Z],
      V.site.sum_comp (fun i=>edge D C i)]
    exact C.winding (D.rho_lt.le.trans hr)
  · intro P sub
    let W:=P.image (value D C V)
    have card : W.card=P.card:=Finset.card_image_of_injOn (fun _ i _ j eq=>inj (sub i) (sub j) eq)
    have a:=(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) W (fun i _=>(DiskCovering.N24.Lower.B15.Radial.arc_domain D (D.rho_lt.le.trans hr) i).2.trans DiskCovering.N24.Lower.B15.Radial.arc_cap)
    change 1-((D.B:ℝ)-(W.card:ℝ))*(cap:ℝ)≤_ at a
    have n : (D.B : ℝ) = 15 := by exact_mod_cast hb
    rw [n, card] at a
    change _≤∑ i∈P.image (value D C V),(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i at a
    rw [Finset.sum_image (fun _ i _ j eq=>inj (sub i) (sub j) eq)] at a
    exact a

private theorem radius_budget :
    (lineF 3).price=67/100 ∧
    557/2500-(lineG 3).intercept≤1721/10000-(lineF 3).intercept ∧
    4*(lineF 3).intercept+2*(lineG 3).intercept+2*(1721/10000-(lineF 3).intercept)-
      (67/100)*(1-9*cap)<1 := by decide +kernel

/-- Both incident blocks at a positive fan have the same physical short endpoint.
Their charges replace two of the six ordinary block charges. -/
theorem positive_radius (hu : D.rho≤comparisonRadius) (U : Groups D C V)
    (i : Fin 8) (live : i∈groups D C V) : (8/5)*comparisonRadius<length (point D C V i) := by
  by_contra! sh
  let S:=groups D C V
  let B:=doubles D C V
  obtain ⟨j,jm,ne,arr⟩:=U.arrive i live
  let pair : Finset (Fin 8):={i,j}
  let f : ℝ:=(lineF 3).intercept
  let g : ℝ:=(lineG 3).intercept
  let δ : ℝ:=1721/10000-f
  have p : ((lineF 3).price : ℝ) = 67/100 := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) radius_budget.1
    norm_num at h ⊢
    exact h
  have discount : (557/2500 : ℝ) - g ≤ δ := by
    have h := (Rat.cast_le (K := ℝ)).mpr radius_budget.2.1
    push_cast at h
    norm_num at h
    dsimp [g, δ, f]
    linarith only [h]
  have pointwise (k) (hk : k∈S) :
      mass D C V k+(67/100)*arc D C V k ≤ f+(if k∈B then g-f else 0)+(if k∈pair then δ else 0) := by
    obtain ⟨A⟩:=U.anchors k hk
    have pay:=price D C hu (V.site k) (twice D C V k) A 3
    rw [p] at pay
    change mass D C V k+67/100*arc D C V k≤_ at pay
    by_cases both : k∈pair
    · have which : k=i ∨ k=j := by simpa only [pair,Finset.mem_insert,Finset.mem_singleton] using both
      have short : length (DiskCovering.N24.Lower.B15.Radial.shell D C.rim (V.site k))≤(8/5)*comparisonRadius ∨
          length (DiskCovering.N24.Lower.B15.Radial.shell D C.rim (last C (V.site k) (twice D C V k)))≤(8/5)*comparisonRadius := by
        rcases which with rfl|rfl
        · exact Or.inl sh
        · right
          rw [←U.sites,arr]
          exact sh
      have price2:=short_price D C hu (V.site k) (twice D C V k) A short
      change mass D C V k+(67/100)*arc D C V k≤(shortCap (twice D C V k):ℝ) at price2
      by_cases hit : k∈B <;> simp [twice,B,shortCap,hit,both] at price2 ⊢ <;> dsimp only [δ,f,g] at * <;> linarith
    · by_cases hit : k∈B <;> simpa [twice,B,hit,both,f,g] using pay
  have sums:=Finset.sum_le_sum (s:=S) pointwise
  have sel {T : Finset (Fin 8)} (sub : T⊆S) : S.filter (·∈T)=T := by
    ext k
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨sub h,h⟩⟩
  have subs : pair⊆S := by
    intro k hk
    rcases (show k=i ∨ k=j by simpa only [pair,Finset.mem_insert,Finset.mem_singleton] using hk) with rfl|rfl
    · exact live
    · exact jm
  have paircard : pair.card=2 := by simp [pair,ne.symm]
  have bsub : B⊆S := Finset.filter_subset _ _
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,
    sel bsub, sel subs, Finset.sum_const, nsmul_eq_mul, paircard, Nat.cast_ofNat] at sums
  have sc : S.card = 6 := U.six
  have bc : B.card = 2 := U.two
  rw [sc, bc] at sums
  have res := U.resource S (fun _ h => h)
  rw [sc] at res
  have impossible : 4*f+2*g+2*δ-(67/100)*(1-9*(cap:ℝ))<1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr radius_budget.2.2
    push_cast at h
    norm_num [cap, f, g, δ] at h ⊢
    exact h
  have wind:=U.wind
  change (∑ i∈S,mass D C V i)=1 at wind
  norm_num at sums res
  linarith only [sums, res, impossible, wind]

end
end DiskCovering.N24.Lower.B15.Circle.SixBlock

