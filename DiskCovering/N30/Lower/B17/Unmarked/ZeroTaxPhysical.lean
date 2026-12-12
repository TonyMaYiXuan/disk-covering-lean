module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxMount

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxMount DiskCovering.N30.Lower.B17.BareCollar
open Rings.RingMesh DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=k) (p : Motion k) (fs : Cells)

structure Network (inside : Fin 13→Fin M.diagram.m) : Prop where
  distinct : Function.Injective inside
  interior : ∀u,inside u∈originalBlock M.root
  shallow : ∀j : Fin k,inside (j.val:Fin 13)=P.vertex (receiver hk p j)
  bounds : ∀s∈fs,∀v∈s,v<13
  original : ∀s∈fs,∃f∈DiskCovering.N30.Lower.B17.Leaf.core M,f.val=s.image (fun j : ℕ=>inside (j:Fin 13))

def paidBase:= (DiskCovering.N30.Lower.B17.Leaf.core M).filter (fun f=>¬f.val⊆shellSites M.diagram.center)
def paidCollar:= DiskCovering.N30.Lower.B17.Leaf.core M ∪ Finset.univ.image P.outsideFace

variable {fs} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk p fs inside)

def support (j : Fin k) := P.support ((portEquiv p j).cast hk.symm)
def originalName (v : ℕ) : Fin M.diagram.m:=if v<13 then inside (v:Fin 13) else support M P hk p (v-13:Fin k)
def originalTag (v : Fin M.diagram.m) : ℕ := if h:∃u,inside u=v then h.choose.val else 13

include N in
theorem tagged (v : ℕ) : originalTag M (inside:=inside) (originalName M P hk p (inside:=inside) v)=tag v:=by
  by_cases h:v<13
  · have atV:∃u,inside u=inside (v:Fin 13):=⟨_,rfl⟩
    have id:=N.distinct atV.choose_spec
    simp only [originalName,ite_eq_left h,originalTag,dite_eq_left atV,id,tag,min_eq_left h.le,
      Fin.val_natCast,Nat.mod_eq_of_lt h]
  · let s:=support M P hk p (v-13:Fin k)
    have exterior:s∈unitBoundaryCells M.diagram.center:=P.support_outer _
    have absent:¬∃u,inside u=s:=by
      rintro ⟨u,eq⟩
      exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (originalBlock_subset M.root (N.interior u)) (eq.symm ▸ exterior)
    change originalTag M (inside:=inside) (if v<13 then _ else s)=_
    simp [ite_eq_right h,originalTag,absent,tag,min_eq_right (Nat.le_of_not_lt h)]

include N in
theorem deep {j : ℕ} (lo : k≤j) (hi : j<13) (small : k≤13) : inside (j:Fin 13)∉shellSites M.diagram.center:=by
  intro sh
  have member:inside (j:Fin 13)∈originalBlock M.root∩shellSites M.diagram.center:=Finset.mem_inter.mpr ⟨N.interior _,sh⟩
  rw [←P.vertex_image] at member
  obtain ⟨a,_,eq⟩:=Finset.mem_image.mp member
  let s:=(rimOrder hk p).symm a
  have orig:receiver hk p s=a:=by rw [←order_apply hk p];exact (rimOrder hk p).apply_symm_apply _
  have same:=N.distinct ((N.shallow s).trans (orig.symm ▸ eq))
  have val:=congrArg Fin.val same
  have sm:s.val<13:=lt_of_lt_of_le s.isLt small
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt sm] at val
  have bound:=s.isLt
  omega

theorem across (j : Fin k) : ({p.site j,p.site (j+1)}:Finset _)={portEquiv p j,portEquiv p j+1}:=by
  cases b:p.back
  · simp [portEquiv,b,site_equiv,Rings.RingMesh.Motion.site,add_assoc]
  · have a : p.start-(j+1)+1=p.start-j:=by abel
    simp [portEquiv,b,site_equiv,Rings.RingMesh.Motion.site,a,Finset.pair_comm]

include N in
theorem rim (j : Fin k) (small : k≤13) :
    (P.outsideFace ((portEquiv p j).cast hk.symm)).val=(rimCell k j.val).image
      (originalName M P hk p (inside:=inside)):=by
  let s:=fun t : Fin k=>P.vertex (t.cast hk.symm)
  have both:=congrArg (Finset.image s) (across p j)
  simp only [Finset.image_insert,Finset.image_singleton] at both
  have aa : j.val<13:=lt_of_lt_of_le j.isLt small
  have bb : (j+1).val<13:=lt_of_lt_of_le (j+1).isLt small
  have h3 : 3 ≤ k := hk ▸ P.size_ge_three
  have one : (1:Fin k).val=1:=(Fin.val_one' k).trans (Nat.mod_eq_of_lt (by omega))
  have equal : (j.val+1)%k=(j+1).val:=by simp only [Fin.val_add,one]
  rw [P.outside_vertices]
  simp only [rimCell,Finset.image_insert,Finset.image_singleton,equal,originalName,
    ite_eq_left aa,ite_eq_left bb,port,ite_eq_right (by omega : ¬13+j.val<13),
    Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_left,Fin.cast_val_eq_self,N.shallow]
  have join:=congrArg (fun f:Finset (Fin M.diagram.m)=>f∪{support M P hk p j}) both.symm
  simpa only [s,receiver,rim_step M P hk,Finset.insert_union,Finset.singleton_union,support] using join

include N in
theorem core_at {t : Cell} (tm : t∈fs) :
    ∃f∈DiskCovering.N30.Lower.B17.Leaf.core M,f.val=t.image (originalName M P hk p (inside:=inside)):=by
  obtain ⟨f,fm,eq⟩:=N.original t tm
  refine ⟨f,fm,eq.trans (Finset.image_congr ?_)⟩
  intro v vm;simp [originalName,N.bounds t tm v vm]

include N in
def base_framing (small : k≤13) : Framing D (baseFaces k fs) (paidBase M)
    (originalName M P hk p (inside:=inside)):=by
  refine ⟨originalTag M (inside:=inside),fun v _=>tagged M P hk p N v,?_⟩
  intro t hm
  obtain ⟨tm,v,vm,large⟩:=Finset.mem_filter.mp hm
  obtain ⟨f,fm,eq⟩:=core_at M P hk p N tm
  have smallV:=N.bounds t tm v vm
  have actual:inside (v:Fin 13)∈f.val:=by
    rw [eq]
    simpa [originalName,smallV] using Finset.mem_image_of_mem (originalName M P hk p (inside:=inside)) vm
  exact ⟨f,Finset.mem_filter.mpr ⟨fm,fun sh=>deep M P hk p N large smallV small (sh actual)⟩,eq⟩

include N in
def collar_framing (small : k≤13) : Framing D (collarCells k fs) (paidCollar M P)
    (originalName M P hk p (inside:=inside)):=by
  refine ⟨originalTag M (inside:=inside),fun v _=>tagged M P hk p N v,?_⟩
  intro t hm
  rcases Finset.mem_union.mp hm with central|outer
  · obtain ⟨f,fm,eq⟩:=core_at M P hk p N central
    exact ⟨f,Finset.mem_union_left _ fm,eq⟩
  · obtain ⟨a,am,rfl⟩:=Finset.mem_image.mp outer
    let i:Fin k:=⟨a,Finset.mem_range.mp am⟩
    exact ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem P.outsideFace (Finset.mem_univ _)),rim M P hk p N i small⟩

include N in
theorem pay (proof : TrueAtlas k fs) (small : k≤13) :
    (DiskCovering.N30.Lower.B17.BareCollar.debit (bare (find k fs)).val:ℝ)≤∑f∈paidBase M,B16.TwoFiveStars.tax M.diagram.rho f ∧
    (joint (find k fs):ℝ)≤∑f∈paidCollar M P,B16.TwoFiveStars.tax M.diagram.rho f:=by
  have a:=base D proof (base_framing M P hk p N small)
  have b:=plusRow D proof (collar_framing M P hk p N small)
  have add:paidBase M⊆paidCollar M P:=fun f fm=>Finset.mem_union_left _ (Finset.mem_filter.mp fm).1
  have all:=Finset.sum_le_sum_of_subset_of_nonneg (f:=B16.TwoFiveStars.tax M.diagram.rho) add
    (fun f _ _=>B16.TwoFiveStars.tax_nonneg M.diagram.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f)
  exact ⟨a,by rw [joint,Rat.cast_max];exact max_le (a.trans all) b⟩

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical
