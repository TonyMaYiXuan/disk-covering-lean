module

public import DiskCovering.N30.Lower.B18.K10.FaceMap
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalTerms
meta import DiskCovering.N30.Lower.B18.K10.FaceMap
meta import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalTerms

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification
open scoped BigOperators

structure Leg where
  a : Fin 88
  b : Fin 88
  count : Nat
  price : Nat
  deriving Inhabited

structure Packet where
  rods : List Leg
  rodUnit : Nat
  anchors : Array Int
  anchorUnit : Nat
  common : List (Finset Nat)
  deriving Inhabited

/-- Eliminate the original witnesses and centres first and leave the eighteen switches last. -/
def index (i : Fin 88) : Fin 88 := if h : i.val<18 then ⟨70+i.val,by omega⟩ else ⟨87-i.val,by omega⟩
def undo (i : Fin 88) : Fin 88 := if i.val<70 then ⟨87-i.val,by omega⟩ else ⟨i.val-70,by omega⟩
private theorem restore : ∀i,undo (index i)=i := by native_decide
def pin (i : Fin 18) : Fin 88 := ⟨i.val,by omega⟩
def objective := Classification.UnifiedKernels.OriginalTerms.polygon (n:=88) 0 ((List.finRange 18).map fun i=>(index (pin i),index (pin (i+1))))
def legRow (p : Packet) (e : Leg) := Classification.UnifiedKernels.HermitianBudget.rodRow (index e.a) (index e.b)
  ((e.price:ℚ)/p.rodUnit) ((e.count:ℚ)^2)
def unitRow (p : Packet) (i : Fin 18) := Classification.UnifiedKernels.HermitianBudget.pinRow (index (pin i)) ((p.anchors.getD i.val 0:ℚ)/p.anchorUnit)
def rows (p : Packet) := p.rods.map (legRow p) ++ (List.finRange 18).map (unitRow p)
def accepts (p : Packet) := decide (0<p.rodUnit ∧ p.rodUnit≤1024 ∧ p.anchors.size=18 ∧ 0<p.anchorUnit) &&
  Classification.UnifiedKernels.HermitianBudget.check upperRadiusQ B17.FourDeep.anchorFloor (rows p) objective

/-- A common centre of a priced triangular face reuses the actual face having exactly its three labels. -/
def image (p : Packet) (fs : List (List Nat)) (i : Fin 88) : Nat :=
  if i.val<76 ∨ p.common=[] then i.val else
    48+fs.findIdx (fun f=>f.toFinset == p.common.getD (i.val-76) ∅)

def link (fs : List (List Nat)) (a b : Nat) : Prop :=
  (a,b)∈K9.Shell.B18Actual.NineSource.wireRows fs ∨ (b,a)∈K9.Shell.B18Actual.NineSource.wireRows fs
instance (fs : List (List Nat)) (a b : Nat) : Decidable (link fs a b) := by unfold link;infer_instance

def neighbors (ws : List (Nat × Nat)) (a : Nat) :=
  (ws.filter (fun e=>e.1==a)).map Prod.snd ++ (ws.filter (fun e=>e.2==a)).map Prod.fst

theorem neighbor_iff (fs : List (List Nat)) (a b : Nat) :
    b∈neighbors (K9.Shell.B18Actual.NineSource.wireRows fs) a ↔ link fs a b := by
  simp only [neighbors,List.mem_append,List.mem_map,List.mem_filter,beq_iff_eq,link]
  constructor
  · rintro (⟨⟨u,v⟩,⟨h,rfl⟩,rfl⟩|⟨⟨u,v⟩,⟨h,rfl⟩,rfl⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact Or.inl ⟨(a,b),⟨h,rfl⟩,rfl⟩
    · exact Or.inr ⟨(b,a),⟨h,rfl⟩,rfl⟩

def supports (p : Packet) (fs : List (List Nat)) : Bool :=
  let ws:=K9.Shell.B18Actual.NineSource.wireRows fs
  p.rods.all fun e=>
    let a:=image p fs e.a
    let b:=image p fs e.b
    let adj:=neighbors ws a
    let next:=neighbors ws b
    (e.count==1 && decide (b∈adj)) || (e.count==2 && adj.any (fun j=>decide (j∈next)))

theorem path_of_support (p : Packet) (fs : List (List Nat)) (ok : supports p fs=true)
    {e : Leg} (mem : e∈p.rods) :
    let a:=image p fs e.a
    let b:=image p fs e.b
    (e.count=1 ∧ link fs a b) ∨ (e.count=2 ∧ ∃j : Nat,link fs a j ∧ link fs j b) := by
  have h:=List.all_eq_true.mp ok e mem
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.any_eq_true,neighbor_iff] at h
  rcases h with one|⟨two,j,aj,bj⟩
  · exact Or.inl one
  · exact Or.inr ⟨two,j,aj,Or.symm bj⟩

noncomputable section
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {hB : V.B=18} {fs : List (List Nat)}

structure Measurements (ρ : ℝ) (faces : List (List Nat)) where
  point : Nat → Point
  wires : ∀e∈K9.Shell.B18Actual.NineSource.wireRows faces,sqDist (point e.1) (point e.2)≤ρ^2
  unit : ∀i : Fin 18,sqNorm (point i.val)=1
  area : (B17.FourDeep.anchorFloor:ℝ)≤(1/2)*∑i : Fin 18,cross (point i.val) (point (i+1).val)

theorem edge_length {ρ : ℝ} (A : Measurements ρ fs) (nonneg : 0≤ρ) {a b : Nat} (h : link fs a b) :
    length (vsub (A.point a) (A.point b))≤ρ := by
  have sq : sqDist (A.point a) (A.point b)≤ρ^2 := by
    rcases h with f|r
    · exact A.wires _ f
    · have swap : sqDist (A.point a) (A.point b)=sqDist (A.point b) (A.point a):=by dsimp [sqDist];ring
      rw [swap];exact A.wires _ r
  change sqNorm (vsub (A.point a) (A.point b))≤ρ^2 at sq
  rw [←length_sq] at sq
  nlinarith only [sq,nonneg,length_nonneg (vsub (A.point a) (A.point b))]

/-- Pay the signed unit-switch area on the very table witnessing every positive one- and two-rod price. -/
theorem excludes_mapped {ρ : ℝ} (A : Measurements ρ fs) (nonneg : 0≤ρ) (cap : ρ≤upperRadius)
    (p : Packet) (ok : accepts p=true)
    (assign : Fin 88→Nat) (pin_eq : ∀i,assign (pin i)=i.val)
    (paths : ∀e∈p.rods,(e.count=1 ∧ link fs (assign e.a) (assign e.b)) ∨
      (e.count=2 ∧ ∃j,link fs (assign e.a) j ∧ link fs j (assign e.b))) : False := by
  let z:=fun i : Fin 88=>A.point (assign (undo i))
  have exactPoint (i : Fin 88) : z (index i)=A.point (assign i):=by simp only [z,restore]
  have pinPoint (i : Fin 18) : z (index (pin i))=A.point i.val := by
    rw [exactPoint,pin_eq]
  apply Classification.UnifiedKernels.HermitianBudget.sound upperRadiusQ B17.FourDeep.anchorFloor _ _ (Bool.and_eq_true_iff.mp ok).2 z
  · intro row hr
    rcases List.mem_append.mp hr with wl|wp
    · obtain ⟨e,mem,rfl⟩:=List.mem_map.mp wl
      have path:=paths e mem
      let a:=assign e.a
      let b:=assign e.b
      have len : length (vsub (A.point a) (A.point b))≤(e.count:ℝ)*ρ:=by
        rcases path with ⟨h,l⟩|⟨h,j,l,r⟩
        · simpa only [h,Nat.cast_one,one_mul] using edge_length A nonneg l
        · have tri:=length_vsub_triangle (A.point a) (A.point j) (A.point b)
          rw [h];push_cast
          linarith only [tri,edge_length A nonneg l,edge_length A nonneg r]
      apply Classification.UnifiedKernels.HermitianBudget.rod_at_radius _ _ _ _ _ z nonneg cap (by positivity)
      rw [exactPoint,exactPoint]
      have bound:=pow_le_pow_left₀ (length_nonneg _) len 2
      rw [length_sq,mul_pow] at bound
      push_cast
      exact bound
    · obtain ⟨j,_,rfl⟩:=List.mem_map.mp wp
      apply Classification.UnifiedKernels.HermitianBudget.pin_at_unit
      rw [pinPoint]
      exact A.unit _
  · rw [objective,Classification.UnifiedKernels.OriginalTerms.eval_polygon,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
    simp only [Function.comp_apply,Rat.cast_zero,zero_div,zero_mul,add_zero,pinPoint,←Finset.sum_div]
    rw [div_eq_inv_mul,←one_div];exact A.area

theorem excludes_measurements {ρ : ℝ} (A : Measurements ρ fs) (nonneg : 0≤ρ) (cap : ρ≤upperRadius)
    (p : Packet) (ok : accepts p=true) (meets : supports p fs=true) : False :=
  excludes_mapped A nonneg cap p ok (image p fs) (fun i=>by simp [image,pin,show i.val<76 by omega])
    (fun _ hp=>path_of_support p fs meets hp)

def measurements (A : K9.Shell.B18Actual.NineSource.Table V hB fs) : Measurements V.rho fs where
  point:=A.point
  wires:=A.wire_bound
  unit i:=by rw [A.pin_point];exact V.boundary.switch_unit _
  area:=K10.B18Actual.TenFaceMap.floor A

theorem excludes (A : K9.Shell.B18Actual.NineSource.Table V hB fs) (p : Packet) (ok : accepts p=true)
    (support : supports p fs=true) : False :=
  excludes_measurements (measurements A) V.radius_nonneg
    (V.rho_lt.trans radius_lt_upperRadius).le p ok support

end
end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice
