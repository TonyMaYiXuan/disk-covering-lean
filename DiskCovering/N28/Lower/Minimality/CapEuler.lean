module

public import DiskCovering.N28.Lower.Minimality.OriginalCycle
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeChain
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Minimality.TwoSideCapacity Geometry.FiniteComplex.FiniteBoundaryIntegral
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteLinkEuler
open Classification.OwnerCycleRotation (shifted next_shift)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n → Point} {r : ℝ}

def sites (F : Finset (VoronoiFace d)) := F.biUnion Subtype.val
def vertices (z : Finset (Fin n×Fin n)) := z.image Prod.fst

namespace OriginalPatch
variable (F : Finset (VoronoiFace d))

def graph : SimpleGraph ↥(sites F) where
  Adj x y := x≠y ∧ ∃ f∈F,x.val∈f.val ∧ y.val∈f.val
  symm := ⟨fun _ _ ⟨h,f,hf,hx,hy⟩ => ⟨h.symm,f,hf,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def pt (f : ↥F) (i : Fin n) (hi : i∈f.val.val) : ↥(sites F) :=
  ⟨i,Finset.mem_biUnion.mpr ⟨f.val,f.prop,hi⟩⟩

def tri (f : ↥F) : Triangle ↥(sites F) :=
  let t := positiveTriangle f.val
  ⟨pt F f t.a (by rw [←positiveTriangle_vertices]; simp [t,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]),
   pt F f t.b (by rw [←positiveTriangle_vertices]; simp [t,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]),
   pt F f t.c (by rw [←positiveTriangle_vertices]; simp [t,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])⟩

private theorem touches (f : ↥F) (x y : ↥(sites F)) :
    s(x,y)∈(tri F f).edges ↔
      (x.val,y.val)∈sides f.val ∨ (y.val,x.val)∈sides f.val := by
  simp only [tri,pt,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges,Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff,
    Subtype.ext_iff,sides,directedEdges,Prod.mk.injEq]
  tauto

private theorem subfree (hn : NormalizedCover d r) (U : Finset ↥F) (hu : U.Nonempty) :
    ∃ e,(U.filter (fun f => e∈(tri F f).edges)).card=1 := by
  let W := U.image Subtype.val
  obtain ⟨⟨a,b⟩,he,h1⟩ := exists_free_directed_edge hn W (Finset.image_nonempty.mpr hu)
  obtain ⟨f,hf,hab⟩ := Finset.mem_biUnion.mp he
  obtain ⟨f',hf',rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨_,_,ha,hb,_,_,_,_⟩ := directed_edge_owners hn _ hab
  let x := pt F f' a ha
  let y := pt F f' b hb
  refine ⟨s(x,y),?_⟩
  let K := U.filter (fun f => s(x,y)∈(tri F f).edges)
  have im : K.image Subtype.val=W.filter (fun f => (a,b)∈sides f ∨ (b,a)∈sides f) := by
    ext g
    constructor
    · rintro hg
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨f,mem,rfl⟩,(touches F f x y).mp hit⟩
    · intro hg
      obtain ⟨w,hits⟩ := Finset.mem_filter.mp hg
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp w
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,(touches F f x y).mpr hits⟩,rfl⟩
  change K.card=1
  rw [←Finset.card_image_of_injective K Subtype.val_injective,im]
  exact h1

private theorem verts_of_edge (hn : NormalizedCover d r) {z : Fin n×Fin n} (hz : z∈allEdges F sides) :
    z.1∈sites F ∧ z.2∈sites F := by
  obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨_,_,ha,hb,_,_,_,_⟩ := directed_edge_owners hn f he
  exact ⟨Finset.mem_biUnion.mpr ⟨f,hf,ha⟩,Finset.mem_biUnion.mpr ⟨f,hf,hb⟩⟩

private theorem shared (f : VoronoiFace d) (hf : f∈F) {x y : ↥(sites F)} (hx : x.val∈f.val) (hy : y.val∈f.val) :
    (graph F).Reachable x y := by
  by_cases eq : x=y
  · subst y; exact .rfl
  exact SimpleGraph.Adj.reachable (show (graph F).Adj x y from ⟨eq,f,hf,hx,hy⟩)

private theorem connected {k : ℕ} [NeZero k] (v : Fin k↪Fin n) (hn : NormalizedCover d r)
    (hb : boundaryEdges F sides=Finset.univ.image (fun i => (v i,v (finRotate k i)))) : (graph F).Connected := by
  let t := finRotate k
  have inB (i : Fin k) : (v i,v (t i))∈boundaryEdges F sides := by
    rw [hb]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let lift (i : Fin k) : ↥(sites F) := ⟨v i,(verts_of_edge F hn (Finset.mem_filter.mp (inB i)).1).1⟩
  let root := lift 0
  have ring (i : Fin k) : (graph F).Reachable root (lift i) := by
    have step (j : Fin k) : (graph F).Reachable (lift j) (lift (t j)) := by
      obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp (inB j)).1
      obtain ⟨_,_,hx,hy,_,_,_,_⟩ := directed_edge_owners hn f he
      exact shared F f hf hx hy
    have iter (j : ℕ) : (graph F).Reachable root (lift (t^[j] 0)) := by
      induction j with
      | zero => exact .rfl
      | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans (step _)
    have id : t^[i.val] 0=i := by
      apply Fin.ext
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
      simp [Nat.mod_eq_of_lt i.isLt]
    simpa only [id] using iter i.val
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨root,?_⟩
  intro y
  by_contra fail
  let U := F.filter (fun f => ∃ x : ↥(sites F), x.val∈f.val ∧ ¬(graph F).Reachable root x)
  obtain ⟨f,hf,hy⟩ := Finset.mem_biUnion.mp y.prop
  have has : f∈U := Finset.mem_filter.mpr ⟨hf,y,hy,fail⟩
  obtain ⟨z,hz,hunique⟩ := exists_free_directed_edge hn U ⟨f,has⟩
  obtain ⟨g,hg,he⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨gF,x,hx,unreached⟩ := Finset.mem_filter.mp hg
  obtain ⟨_,_,h0,h1,_,_,_,_⟩ := directed_edge_owners hn g he
  let s := pt F ⟨g,gF⟩ z.1 h0
  have s0 : ¬(graph F).Reachable root s := fun h => unreached (h.trans (shared F g gF h0 hx))
  have only : ∀ h∈U,z∈sides h ∨ z.swap∈sides h → h=g := by
    intro h hm hr
    exact Finset.card_le_one.mp (le_of_eq hunique) _ (Finset.mem_filter.mpr ⟨hm,hr⟩) _
      (Finset.mem_filter.mpr ⟨hg,Or.inl he⟩)
  have bdy : z∈boundaryEdges F sides := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨g,gF,he⟩,?_⟩
    intro rev
    obtain ⟨h,hF,hr⟩ := Finset.mem_biUnion.mp rev
    obtain ⟨_,_,_,hs,_,_,_,_⟩ := directed_edge_owners hn h hr
    have hm : h∈U := Finset.mem_filter.mpr ⟨hF,s,hs,s0⟩
    exact Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse hn g he ((only h hm (Or.inr hr)) ▸ hr)
  rw [hb] at bdy
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp bdy
  exact s0 ((show lift i=s from Subtype.ext (congrArg Prod.fst hi)) ▸ ring i)

/-- A finite positive face family having one simple boundary has Euler
characteristic at most one. The inequalities suffice even before any
identification with a topological disk. -/
theorem bound {k : ℕ} [NeZero k] (v : Fin k↪Fin n) (hn : NormalizedCover d r)
    (hb : boundaryEdges F sides=Finset.univ.image (fun i => (v i,v (finRotate k i)))) :
    2*(sites F).card≤F.card+k+2 := by
  let G := graph F
  let D := allEdges F sides
  let B := boundaryEdges F sides
  have valid (f : ↥F) : (tri F f).Valid G := by
    let t := positiveTriangle f.val
    have T := positiveTriangle_valid hn f.val
    have vmem (i : Fin n) (hi : i∈t.vertices) : i∈f.val.val :=
      positiveTriangle_vertices f.val ▸ hi
    have ha := vmem t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have hb := vmem t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have hc := vmem t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    exact ⟨⟨fun eq => T.1.1 (congrArg Subtype.val eq),f.val,f.prop,ha,hb⟩,
      ⟨fun eq => T.2.1.1 (congrArg Subtype.val eq),f.val,f.prop,hb,hc⟩,
      ⟨fun eq => T.2.2.1 (congrArg Subtype.val eq),f.val,f.prop,hc,ha⟩⟩
  have chi := free_triangle_euler_bound (tri F) Finset.univ (fun U _ hU => subfree F hn U hU) G
    (connected F v hn hb) (fun f _ => valid f)
  simp only [Finset.card_univ,Fintype.card_coe,Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet] at chi
  have size (f : VoronoiFace d) : (sides f).card≤3 := by
    exact Finset.card_le_three
  have cardD : D.card≤3*F.card := calc
    _ ≤ ∑ f∈F,(sides f).card := Finset.card_biUnion_le
    _ ≤ ∑ _∈F,3 := Finset.sum_le_sum fun f _ => size f
    _ = _ := by simp [Nat.mul_comm]
  have cardB : B.card=k := by
    change (boundaryEdges F sides).card=_
    rw [hb,Finset.card_image_of_injective _ (fun i j eq => v.injective (congrArg Prod.fst eq))]
    simp
  let raw := Finset.univ.filter (fun e : ↥(sites F)×↥(sites F) => G.Adj e.1 e.2)
  let forget := fun e : ↥(sites F)×↥(sites F) => (e.1.val,e.2.val)
  have fi : Function.Injective forget := fun _ _ eq => Prod.ext (Subtype.ext (congrArg Prod.fst eq))
    (Subtype.ext (congrArg Prod.snd eq))
  have subset : raw.image forget⊆D∪B.image Prod.swap := by
    intro w hw
    obtain ⟨⟨x,y⟩,hadj,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨ne,f,hf,hx,hy⟩ := (Finset.mem_filter.mp hadj).2
    have near := (directed_or_swap_iff (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph d) (positiveTriangle f)
      (positiveTriangle_valid hn f) x.val y.val).mpr
      ⟨fun eq => ne (Subtype.ext eq),(positiveTriangle_vertices f).symm ▸ hx,(positiveTriangle_vertices f).symm ▸ hy⟩
    rcases near with pos|neg
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨f,hf,pos⟩)
    · by_cases has : (x.val,y.val)∈D
      · exact Finset.mem_union_left _ has
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y.val,x.val),
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,hf,neg⟩,has⟩,rfl⟩)
  have cardEdges := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ fi,Finset.card_image_of_injective _ Prod.swap_injective,cardB] at cardEdges
  have rc : 2*G.edgeFinset.card=raw.card := G.two_mul_card_edgeFinset
  omega

end OriginalPatch
end
end DiskCovering.N28.Lower.Minimality.ThreeChain
