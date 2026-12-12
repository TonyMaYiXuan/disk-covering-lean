module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineShortData
public import DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineShortData
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedGeometry
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length_nonneg length_sq length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open NineAnnulus.Chart NineAnnulus.Prices DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators

abbrev Rim:=Fin 9
abbrev Deep:=Fin 4
abbrev Vertex:=Rim⊕Deep
def ring (i j : Rim) : Bool := decide (i+1=j ∨ j+1=i)
def boundary : Vertex→Vertex→Bool
  | .inl i,.inl j=>ring i j
  | _,_=>false
def boundaryPairs := (Finset.univ : Finset Rim).image fun i=>({Sum.inl i,Sum.inl (i+1)}:Finset Vertex)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=9)
variable (four : (deepSites M.diagram.center).card=4) (G : Gauge)
local notation "D" => M.diagram

def shellSite (i : Rim) := P.vertex ((shift G.rim G.back i).cast hk.symm)
def deepSite : Deep ↪ Fin M.diagram.m := ((deepSites M.diagram.center).orderEmbOfFin four).toEmbedding
def name : Vertex→Fin M.diagram.m := Sum.elim (shellSite M P hk G) (deepSite M four)
theorem low_mem (d : Deep) : deepSite M four d∈deepSites M.diagram.center:=Finset.orderEmbOfFin_mem _ _ _
theorem shell_mem (i : Rim) : shellSite M P hk G i∈shellSites M.diagram.center:=(Finset.mem_inter.mp (P.vertex_mem _)).2

theorem distinct : Function.Injective (name M P hk four G):=by
  rintro (i|d) (j|e) eq
  · have t:=P.vertex.injective eq
    have tv : (Fin.cast hk.symm (shift G.rim G.back i)).val = (Fin.cast hk.symm (shift G.rim G.back j)).val := congrArg Fin.val t
    simp only [Fin.val_cast] at tv
    have hshift : shift G.rim G.back i = shift G.rim G.back j := Fin.ext tv
    apply congrArg Sum.inl
    cases hb : G.back <;> simp only [shift, hb, Bool.false_eq_true, ↓reduceIte] at hshift
    · exact add_left_cancel hshift
    · have hsub := congrArg (G.rim - ·) hshift
      simpa only [sub_sub_cancel] using hsub
  · change shellSite M P hk G i = deepSite M four e at eq
    exact ((Finset.mem_sdiff.mp (low_mem M four e)).2 (eq ▸ shell_mem M P hk G i)).elim
  · change deepSite M four d = shellSite M P hk G j at eq
    exact ((Finset.mem_sdiff.mp (low_mem M four d)).2 (eq.symm ▸ shell_mem M P hk G j)).elim
  · exact congrArg Sum.inr ((deepSite M four).injective eq)

theorem owned (v : Vertex) : name M P hk four G v∈Q D:=by
  cases v with
  | inl i=>exact (Finset.mem_filter.mp (shell_mem M P hk G i)).1
  | inr d=>exact (Finset.mem_sdiff.mp (low_mem M four d)).1
theorem names (hm : M.diagram.m=30) (hb : M.diagram.B=17) : Finset.univ.image (name M P hk four G)=Q D:=by
  apply Finset.eq_of_subset_of_card_le
  · intro v h;obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp h;exact owned M P hk four G u
  · rw [Finset.card_image_of_injective _ (distinct M P hk four G),Finset.card_univ,Fintype.card_sum,
      Fintype.card_fin,Fintype.card_fin]
    have num:=owner_partition D
    change (interiorSites M.diagram.center).card≤9+4;omega

theorem counts (hm : M.diagram.m=30) (hb : M.diagram.B=17) (f : Fin M.diagram.m→Prop) [DecidablePred f] :
    ((Q D).filter f).card=(Finset.univ.filter fun v=>f (name M P hk four G v)).card:=by
  let n:=name M P hk four G
  have eq : (Q D).filter f=(Finset.univ.filter (fun v=>f (n v))).image n:=by
    rw [←names M P hk four G hm hb]
    ext v;simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨u,rfl⟩,yes⟩;exact ⟨u,yes,rfl⟩
    · rintro ⟨u,yes,rfl⟩;exact ⟨⟨u,rfl⟩,yes⟩
  rw [eq,Finset.card_image_of_injective _ (distinct M P hk four G)]

theorem shift_edge : ∀a : Rim,∀b : Bool,∀i j : Rim,
    ring i j=ring (shift a b i) (shift a b j) := by decide +kernel

private theorem around : ∀i j : Rim,i≠j → ring i j=false →
    ∃k : Fin 3,j=i+span k ∨ i=j+span k:=by decide +kernel

theorem shell_eq (i : Rim) : label M P (G.mark (.inr i))=shellSite M P hk G i:=by
  apply congrArg P.vertex
  apply Fin.ext;exact Nat.mod_eq_of_lt (hk.symm ▸ (shift G.rim G.back i).isLt)

theorem physical_restrictions (T : Realized (word balanced) M.diagram.rho)
    (mount : ∀a,T.center a=NineAnnulus.Prices.mirror G.back (M.diagram.center (label M P (G.mark a)))) :
    (∀i j,VoronoiAdjacent M.diagram.center (shellSite M P hk G i) (shellSite M P hk G j) → ring i j=true) ∧
    ∀d : Fin M.diagram.m,∀i : Rim,VoronoiAdjacent M.diagram.center d (shellSite M P hk G i) →
      ¬VoronoiAdjacent M.diagram.center d (shellSite M P hk G (i+4)) := by
  have lower (i : Rim) (k : Fin 3) :
      (DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts.length k:ℝ)^2*M.diagram.rho^2<sqDist (M.diagram.center (shellSite M P hk G i))
        (M.diagram.center (shellSite M P hk G (i+span k))) := by
    have q:=DiskCovering.N30.Lower.B17.Whole.Nine.NineShortData.longer M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le T k i
    simpa only [mount,NineAnnulus.Prices.mirror_dist,shell_eq M P hk G] using q
  constructor
  · intro i j adj
    cases hr:ring i j
    · obtain ⟨k,h|h⟩:=around i j (fun eq=>adj.1 (congrArg _ eq)) hr
      · subst j
        have a:=Classification.ShortCaps.rod D adj
        have b:=lower i k
        have cost : ∀k : Fin 3,2≤DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts.length k:=by intro k;simp [DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts.length];split_ifs <;> omega
        have cmp : (2:ℝ)^2≤(DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts.length k:ℝ)^2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast cost k) 2
        nlinarith only [a,b,mul_le_mul_of_nonneg_right cmp (sq_nonneg M.diagram.rho)]
      · subst i
        have a:=Classification.ShortCaps.rod D (Classification.TwoDeepEdge.symmetry adj)
        have b:=lower j k
        have cost : ∀k : Fin 3,2≤DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts.length k:=by intro k;simp [DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts.length];split_ifs <;> omega
        have cmp : (2:ℝ)^2≤(DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts.length k:ℝ)^2:=pow_le_pow_left₀ (by norm_num) (by exact_mod_cast cost k) 2
        nlinarith only [a,b,mul_le_mul_of_nonneg_right cmp (sq_nonneg M.diagram.rho)]
    · rfl
  · intro d i ha hb
    let a:=M.diagram.center (shellSite M P hk G i)
    let b:=M.diagram.center (shellSite M P hk G (i+4))
    let x:=M.diagram.center d
    have one : DiskCovering.Geometry.Basic.length (vsub a x)≤2*M.diagram.rho:=by
      obtain ⟨_,w,hj,hk⟩:=Classification.TwoDeepEdge.symmetry ha
      exact Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk M.diagram.radius_nonneg
        (cell_distance_le M.diagram.covering hj) (cell_distance_le M.diagram.covering hk)
    have two : DiskCovering.Geometry.Basic.length (vsub x b)≤2*M.diagram.rho:=by
      obtain ⟨_,w,hj,hk⟩:=hb
      exact Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk M.diagram.radius_nonneg
        (cell_distance_le M.diagram.covering hj) (cell_distance_le M.diagram.covering hk)
    have triangle:=length_vsub_triangle a x b
    have sq:=pow_le_pow_left₀ (length_nonneg (vsub a b))
      (show DiskCovering.Geometry.Basic.length (vsub a b)≤4*M.diagram.rho by linarith only [one,two,triangle]) 2
    have far:=lower i 2
    change (4:ℝ)^2*M.diagram.rho^2<sqDist a b at far
    rw [length_sq] at sq
    change sqDist a b≤_ at sq;nlinarith only [sq,far]
end
end DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedGeometry
