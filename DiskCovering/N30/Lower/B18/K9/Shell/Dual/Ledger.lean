module

public import DiskCovering.N30.Lower.B18.K9.Shell.InnerPrice
public import DiskCovering.N30.Lower.B18.K9.Shell.Annulus

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Dual.B18Actual.NineDual
open Root (upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {hk : P.size=9} {a b : ℕ} (T : Marking M P hk a b)
variable (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

def depthCharge (p : Fin 3→ℝ) (f : M.diagram.Face):=∑j,p j*angleAt (T.site j) f
def deepBill (p : Fin 3→ℝ) (f : M.diagram.Face):=area f upperRadius+depthCharge T p f
def rimBill (f : M.diagram.Face):=area f upperRadius-(1/2)*sector D (Finset.univ\Q D) f
def coeffAt (p : Fin 3→ℝ) (v : Fin 12):=∑j,if v=Classification.ThreeFan.deep j then p j else 0

theorem shell_coeff (p : Fin 3→ℝ) (i : Fin 9) : coeffAt p (Classification.ThreeFan.shell i)=0:=by
  apply Finset.sum_eq_zero
  intro j _
  have apart : Classification.ThreeFan.shell i≠Classification.ThreeFan.deep j:=by
    intro h;have eq:=congrArg Fin.val h;have hi:=i.isLt;dsimp [Classification.ThreeFan.shell,Classification.ThreeFan.deep] at eq;omega
  simp [apart]

theorem deep_coeff (p : Fin 3→ℝ) (i : Fin 3) : coeffAt p (Classification.ThreeFan.deep i)=p i:=by
  have inj : Function.Injective Classification.ThreeFan.deep:=by
    intro u v h;apply Fin.ext;have eq:=congrArg Fin.val h;dsimp [Classification.ThreeFan.deep] at eq;omega
  simp [coeffAt,inj.eq_iff]

theorem paid_angles (p : Fin 3→ℝ) :
    (∑f∈layer D (Q D) 3,depthCharge T p f)=(∑i,p i)*(2*Real.pi):=by
  have turn (j : Fin 3) : (∑f∈layer D (Q D) 3,angleAt (T.site j) f)=2*Real.pi:=
    all_angles M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp (T.site_deep j)).1)
      (fun f hf=>at_deep D (T.site_deep j) ((mem_star _ _).mp hf))
  unfold depthCharge
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,turn,Finset.sum_mul]

theorem listed_charge (shape : (a,b)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat))) (i : Fin 13)
    (p : Fin 3→ℝ) :
    depthCharge T p (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl i))=
      ∑k,coeffAt p (Classification.EighteenFan.Dominant.Triangle.face a b i k)*angleAt (siteAt T (Classification.EighteenFan.Dominant.Triangle.face a b i k))
        (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl i)):=by
  let f:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl i)
  let rows:=Classification.EighteenFan.Dominant.Triangle.face a b i
  have inj0 : ∀t∈([(2,3),(2,4),(3,3)]:List (Nat×Nat)),∀i : Fin 13,Function.Injective (Classification.EighteenFan.Dominant.Triangle.face t.1 t.2 i):=by
    intro t fit;simp at fit;rcases fit with rfl|rfl|rfl <;> decide +kernel
  have inj : Function.Injective rows:=inj0 (a,b) shape i
  simp only [coeffAt,Finset.sum_mul,depthCharge]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (k j:Fin 3)=>
    (if Classification.EighteenFan.Dominant.Triangle.face a b i k=Classification.ThreeFan.deep j then p j else 0)*angleAt (siteAt T (Classification.EighteenFan.Dominant.Triangle.face a b i k)) f)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases present : ∃k,rows k=Classification.ThreeFan.deep j
  · obtain ⟨k,same⟩:=present
    have value : siteAt T (rows k)=T.site j:=by rw [same,deepAt]
    symm
    rw [Finset.sum_eq_single k]
    · change (if rows k=Classification.ThreeFan.deep j then p j else 0)*angleAt (siteAt T (rows k)) f = _
      rw [ite_eq_left same,value]
    · intro u _ diff
      have no : rows u≠Classification.ThreeFan.deep j:=fun eq=>diff (inj (eq.trans same.symm))
      simp [show Classification.EighteenFan.Dominant.Triangle.face a b i u≠Classification.ThreeFan.deep j from no]
    · simp
  · have no (k : Fin 3) : Classification.EighteenFan.Dominant.Triangle.face a b i k≠Classification.ThreeFan.deep j:=fun h=>present ⟨k,h⟩
    have absent : T.site j∉f.val:=by
      rw [show T.site j=siteAt T (Classification.ThreeFan.deep j) from (deepAt T j).symm]
      change siteAt T (Classification.ThreeFan.deep j)∉(DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl i)).val
      rw [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.central_set T whole shape]
      intro h
      obtain ⟨v,hv,e⟩:=Finset.mem_image.mp h
      obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hv
      exact no k (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_injective T e)
    have price : angleAt (T.site j) f=0:=by simp [angleAt,absent]
    simp [no,show angleAt (T.site j) (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl i))=0 from price]

theorem inside_charge (shape : (a,b)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat))) (p : Fin 3→ℝ) (i : Fin 9) :
    depthCharge T p (inside T whole i)=p (paint a b i)*angleAt (T.site (paint a b i)) (inside T whole i):=by
  rw [inside,listed_charge T whole shape]
  simp [Classification.EighteenFan.Dominant.Triangle.face,i.isLt,Fin.sum_univ_succ,shell_coeff,deep_coeff,deepAt]

theorem outside_sector (few : ears D≤1) (i : Fin 9) :
    sector D (Finset.univ\Q D) (outside T whole i)=angleAt (support T whole i) (outside T whole i):=by
  let s:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val
  let t:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T (i.val+1)
  let o:=support T whole i
  have sQ (k : Fin P.size) : P.vertex k∈Q D:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem k)).1
  have oQ : o∉Q D:=out D _
  have row : (outside T whole i).val={P.vertex s,P.vertex t,o}:=by
    have hsh : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val = Classification.TwoFanTours.index hk T.base i := by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell]
    rw [outside, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace, ← hsh]
    exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.rim_face T whole few i.val
  rw [sector_on,row]
  have keep : ({P.vertex s,P.vertex t,o}:Finset _)∩(Finset.univ\Q D)={o}:=by
    ext v
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,Finset.mem_sdiff,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h,n⟩
      rcases h with rfl|rfl|rfl
      · exact False.elim (n (sQ s))
      · exact False.elim (n (sQ t))
      · rfl
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),oQ⟩
  rw [keep,Finset.sum_singleton]

def centralEquiv (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (shape : (a,b)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat))) (few : ears D≤1) :
    Fin 13 ≃ ↑(layer D (Q D) 3) := by
  let f := fun i : Fin 13=>DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl i)
  have rank (i : Fin 13) : f i∈layer D (Q D) 3:=Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.rank_eq T whole shape few (.inl i)⟩
  apply Equiv.ofBijective (fun i=>⟨f i,rank i⟩)
  constructor
  · intro i j eq
    have heq : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl i) = DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl j) :=
      congrArg Subtype.val eq
    exact Sum.inl.inj ((DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.face_bijective T whole hm hb shape few).1 heq)
  · intro v
    obtain ⟨u,eq⟩:=(DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.face_bijective T whole hm hb shape few).2 v.val
    have num:=(Finset.mem_filter.mp v.property).2
    rw [←eq,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.rank_eq T whole shape few] at num
    rcases u with i|(i|(k|c))
    · exact ⟨i,Subtype.ext eq⟩
    all_goals simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.rank] at num

def rimEquiv (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (shape : (a,b)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat))) (few : ears D≤1) :
    Fin 9 ≃ ↑(layer D (Q D) 2) := by
  have rank (i : Fin 9) : outside T whole i∈layer D (Q D) 2:=Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.rank_eq T whole shape few (.inr (.inl i))⟩
  apply Equiv.ofBijective (fun i=>⟨outside T whole i,rank i⟩)
  constructor
  · intro i j eq
    have heq : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inr (.inl i)) = DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inr (.inl j)) :=
      congrArg Subtype.val eq
    exact Sum.inl.inj (Sum.inr.inj ((DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.face_bijective T whole hm hb shape few).1 heq))
  · intro v
    obtain ⟨u,eq⟩:=(DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.face_bijective T whole hm hb shape few).2 v.val
    have num:=(Finset.mem_filter.mp v.property).2
    rw [←eq,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.rank_eq T whole shape few] at num
    rcases u with i|(i|(k|c))
    · simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.rank] at num
    · exact ⟨i,Subtype.ext eq⟩
    all_goals simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.rank] at num

end
end DiskCovering.N30.Lower.B18.K9.Shell.Dual.B18Actual.NineDual
