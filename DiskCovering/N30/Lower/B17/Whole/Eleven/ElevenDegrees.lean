module

public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenMesh
public import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section

/-- Full Voronoi degrees, including the exterior fan of a shell site. -/
def degree (m : Fin 1038) (w : Code) : Vertex → ℕ
  | .inl j => (base m).inner (.inl j)+widthAt w j+1
  | .inr d => (base m).inner (.inr d)

theorem transported_inner (p : Placement) (u : Vertex) :
    (base p.model).inner u=p.draw.inner (p.vertices u) := by
  let A:=Finset.univ.filter (fun v => (base p.model).adj u v=true)
  let B:=Finset.univ.filter (fun v => p.draw.adj (p.vertices u) v=true)
  have eq : A.image p.vertices=B := by
    ext v
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(transport_edge p u t).mpr (Finset.mem_filter.mp ht).2⟩
    · intro h
      let t:=p.vertices.symm v
      have e:p.vertices t=v:=p.vertices.apply_symm_apply _
      have hv:=(Finset.mem_filter.mp h).2
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (transport_edge p u t).mp (e.symm ▸ hv)⟩,e⟩
  change A.card=B.card
  rw [←eq,Finset.card_image_of_injective _ p.vertices.injective]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2) (p : Placement)
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "v" => name M P hk two p

theorem physical_degree (hm : M.diagram.m=30) (hb : M.diagram.B=17) (places : Placed (g M P hk two) p)
    (w : Code) (sync : Synchronized M P hk p whole w) (u : Vertex) :
    degree p.model w u=(neighbors M.diagram.center (v u)).card := by
  let H:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.physical M P hk two hm hb whole
  have moved:=transported_inner p u
  rw [places.1] at moved
  rcases u with i|d
  · change (base p.model).inner (.inl i)+widthAt w i+1=_
    rw [moved,sync.widths]
    change (g M P hk two).inner (.inl (p.rimEquiv i))+
      B15.PositiveCells.ShellFan.width M P whole ((p.site i).cast hk.symm)+1=
        (neighbors M.diagram.center (shell M P hk (p.rimEquiv i))).card
    rw [←site_equiv p i]
    exact shell_degree M P hk two hm hb whole H (p.rimEquiv i)
  · exact moved.trans (H.degrees (p.deepEquiv d))

structure DegreeRules (m : Fin 1038) (w : Code) : Prop where
  lower : ∀a,4≤degree m w a
  isolated : ∀a b,degree m w a=4 → degree m w b=4 → (base m).adj a b≠true
  total : (∑a,degree m w a)+w.ear.isSome.toNat=78

theorem degree_rules (hm : M.diagram.m=30) (hb : M.diagram.B=17) (places : Placed (g M P hk two) p)
    (w : Code) (sync : Synchronized M P hk p whole w) : DegreeRules p.model w := by
  let d:=physical_degree M P hk two p whole hm hb places w sync
  let H:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.physical M P hk two hm hb whole
  have pool : Finset.univ.image v=Q D:=by
    rw [←H.sites]
    ext y
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨a,e⟩=>⟨p.vertices a,e⟩,fun ⟨a,e⟩=>⟨p.vertices.symm a,
      by simpa only [name,Equiv.apply_symm_apply] using e⟩⟩
  have inside (a : Vertex) : v a∈Q D:=owned M P hk two (p.vertices a)
  have total:=tally M P hm hb whole
  have vinj : Function.Injective v:=(distinct M P hk two).comp p.vertices.injective
  rw [←pool,Finset.sum_image vinj.injOn] at total
  have points : (∑a,degree p.model w a)=∑a,(neighbors M.diagram.center (v a)).card:=
    Finset.sum_congr rfl (fun a _=>d a)
  refine ⟨fun a=>(d a).symm ▸ interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _
    (mem_interiorSites.mp (inside a)),?_,?_⟩
  · intro a b da db e
    have rel:=transport_edge p a b
    rw [places.1] at rel
    exact Classification.Quadrilateral.no_adjacent_four M (inside a) (inside b) ((d a).symm.trans da)
      ((d b).symm.trans db) ((H.edges _ _).mp (rel.mpr e))
  · rw [points,sync.flag];omega

theorem low_or_regular {m : Fin 1038} {w : Code} (rules : DegreeRules m w) :
    (∃a,degree m w a≤5) ∨ (w.ear=none ∧ ∀a,degree m w a=6) := by
  by_cases h:∃a,degree m w a≤5
  · exact Or.inl h
  have high (a : Vertex) : 6≤degree m w a := by
    by_contra! s
    exact h ⟨a,by omega⟩
  have sum : (∑a,degree m w a)=(∑a,(degree m w a-6))+78 := by
    have size : Fintype.card Vertex=13:=by decide
    calc ∑ a, degree m w a = ∑ a, ((degree m w a - 6) + 6) :=
            Finset.sum_congr rfl (fun a _ => (Nat.sub_add_cancel (high a)).symm)
         _ = (∑ a, (degree m w a - 6)) + ∑ _a : Vertex, 6 := Finset.sum_add_distrib
         _ = (∑ a, (degree m w a - 6)) + 78 := by
            rw [Finset.sum_const,Finset.card_univ,size,nsmul_eq_mul];norm_num
  have tot:=rules.total
  have cost : (∑a,(degree m w a-6))=0:=by omega
  have empty : w.ear=none := by
    cases e:w.ear with
    | none => rfl
    | some mark =>
      simp only [e,Option.isSome_some,Bool.toNat_true] at tot
      omega
  exact Or.inr ⟨empty,fun a=>by
    have le_:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>degree m w j-6)
      (fun j _=>Nat.zero_le _) (Finset.mem_univ a)
    have floor:=high a
    omega⟩

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
