module

public import DiskCovering.N30.Lower.B18.K10.Bare.Demand

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17.OneDeep B17.OneDeep.Eleven DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareCircles Circles.B18Actual.TenBareCircleBounds DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareDemand
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.interpret M T.P T.ten hb T.x T.y

def shell (v : Fin 10):=length (scaledSite D (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site M T.P T.ten v))
def x:=length (scaledSite D T.x)
def y:=length (scaledSite D T.y)
def near:=min (x M T) (y M T)
def far:=max (x M T) (y M T)
def active : Option (Fin 10)→Finset (Fin 10)
  | none=>.univ
  | some v=>Finset.univ.erase v

include hb in
theorem radii (hm : M.diagram.m=30) : 0≤near M T ∧ near M T≤1 ∧ near M T≤far M T ∧ far M T≤5:=by
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  obtain ⟨_,_,distance⟩:=DiskCovering.N30.Lower.B18.OneDeep.two_physical M hm hb T.pair
  obtain ⟨one,l,r⟩:=Planar.B18Actual.ProtectedPair.bounds D T.pair hU distance
  have nearBound {j : Fin M.diagram.m} (h:length (M.diagram.center j)≤(Planar.B18Actual.ProtectedPair.nearRadius:ℝ)) :
      length (scaledSite D j)≤1:=by
    rw [scaled_length,div_le_iff₀ u_pos,one_mul]
    exact h.trans (by norm_num [upperRadius,upperRadiusQ,Planar.B18Actual.ProtectedPair.nearRadius])
  have farBound {j : Fin M.diagram.m} (h:length (M.diagram.center j)≤(Planar.B18Actual.ProtectedPair.farRadius:ℝ)) :
      length (scaledSite D j)≤5:=by
    rw [scaled_length,div_le_iff₀ u_pos]
    exact h.trans (by norm_num [upperRadius,upperRadiusQ,Planar.B18Actual.ProtectedPair.farRadius,Planar.B18Actual.ProtectedPair.nearRadius])
  exact ⟨le_min (length_nonneg _) (length_nonneg _),one.elim (fun h=>(min_le_left _ _).trans (nearBound h))
    (fun h=>(min_le_right _ _).trans (nearBound h)),(min_le_left _ _).trans (le_max_left _ _),max_le (farBound l) (farBound r)⟩

include hb in
theorem charge (j : Option (Fin 10)) {q : Nat} (pos : 0<q) (tiny : q≤1125) (hm : M.diagram.m=30) :
    contribution (near M T) (far M T) (j.map (shell M T)) q ≤
      ∑i∈active j,arc (unit q) (shell M T i):=by
  have lo:0<(unit q:ℝ):=by dsimp [unit];push_cast;positivity
  have hi:(unit q:ℝ)≤9/8:=by
    dsimp [unit];push_cast
    have t:(q:ℝ)≤1125:=by exact_mod_cast tiny
    linarith only [t]
  have paid:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareCircles.actual M T hb lo hi hm
  change Real.pi≤(∑i,arc (unit q) (shell M T i))+arc (unit q) (x M T)+arc (unit q) (y M T) at paid
  have add:arc (unit q) (x M T)+arc (unit q) (y M T)=arc (unit q) (near M T)+arc (unit q) (far M T):=by
    unfold near far;rcases le_total (x M T) (y M T) with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,add_comm]
  rw [add_assoc,add] at paid
  apply max_le (Finset.sum_nonneg (fun i _=>nonnegative _ _))
  cases j with
  | none=>simpa only [active,Option.map_none,Option.elim_none,sub_zero] using (by linarith only [paid] :
      Real.pi-arc (unit q) (near M T)-arc (unit q) (far M T)≤∑i,arc (unit q) (shell M T i))
  | some j=>
    have gate:=Finset.sum_erase_add (s:=Finset.univ) (fun i=>arc (unit q) (shell M T i)) (Finset.mem_univ j)
    simp only [active,Option.map_some,Option.elim_some]
    linarith only [paid,gate]

def supplied (r : Fin 23) (j : Option (Fin 10)) :=
  ((profile (Circles.B18Actual.TenBareCircleData.rows r)).map (fun (q,w)=>(w:ℝ)/1000000*∑i∈active j,arc (unit q) (shell M T i))).sum

include hb in
theorem actual (r : Fin 23) (j : Option (Fin 10)) (hm : M.diagram.m=30)
    (separation:(unit (Circles.B18Actual.TenBareCircleData.rows r).2.1:ℝ)≤near M T+far M T)
    (slot : ((Circles.B18Actual.TenBareCircleData.rows r).2.2.1=0 ∧ j=none) ∨ ∃i,(Circles.B18Actual.TenBareCircleData.rows r).2.2.1≠0 ∧ j=some i ∧
      (unit (Circles.B18Actual.TenBareCircleData.rows r).2.2.1:ℝ)≤shell M T i ∧ shell M T i≤5) :
    (unit (Circles.B18Actual.TenBareCircleData.rows r).2.2.2:ℝ)<supplied M T r j:=by
  obtain ⟨pos,nearby,ord,lim⟩:=radii M T hb hm
  have cash:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareDemand.price r pos nearby ord lim separation (f:=j.map (shell M T)) (by
    rcases slot with ⟨t,rfl⟩|⟨i,t,rfl,l,h⟩
    · exact Or.inl ⟨t,rfl⟩
    · exact Or.inr ⟨_,t,rfl,l,h⟩)
  have good:∀p∈profile (Circles.B18Actual.TenBareCircleData.rows r),0<p.1 ∧ p.1≤1125:=by
    have each (b : Bool) : ∀p∈(if b then Circles.B18Actual.TenBareCircleData.single else Circles.B18Actual.TenBareCircleData.plain),0<p.1 ∧ p.1≤1125:=by
      cases b <;> decide
    exact each _
  apply cash.trans_le
  unfold supplied
  generalize profile (Circles.B18Actual.TenBareCircleData.rows r)=L at good ⊢
  induction L with
  | nil=>simp
  | cons p tail ih=>
    obtain ⟨q,w⟩:=p
    have bounds:=good (q,w) List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (charge M T hb j bounds.1 bounds.2 hm) (by positivity))
      (ih (fun p h=>good p (List.mem_cons_of_mem _ h)))

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply
