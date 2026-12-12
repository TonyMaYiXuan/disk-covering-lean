module

public import DiskCovering.N30.Lower.B17.BareCollar.Exit
public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath
meta import DiskCovering.N30.Lower.B17.BareCollar.Exit
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath
meta import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceOrientation
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.BareCollar
open B15.Annulus (Site)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
noncomputable section

def across (f h : Face) := f.edges.any fun e=>h.edges.contains (e.2,e.1)

private theorem previous : ∀r : Fin 214, let fs:=faces r.val
    0<fs.length ∧ ∀i : Fin fs.length,0 < i.val →
      (List.finRange i.val).any (fun j=>across (fs.get ⟨j.val,lt_trans j.isLt i.isLt⟩) (fs.get i))=true:=by
  native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (name : Site→Fin D.m)

def vertices (f : Face) : Finset (Fin D.m):={name f.a,name f.b,name f.c}

def direction (b : Bool) (e : Site×Site) : Fin D.m×Fin D.m:=
  if b then (name e.2,name e.1) else (name e.1,name e.2)

def Carries (b : Bool) (F : D.Face) (f : Face) : Prop:=
  ∀e∈f.edges,direction D name b e∈directedEdges (positiveTriangle F)

theorem distinct_sites {F : D.Face} {f : Face} (v : F.val=vertices D name f) :
    name f.a≠name f.b ∧ name f.a≠name f.c ∧ name f.b≠name f.c:=by
  have impossible {a b : Fin D.m} (h : F.val⊆{a,b}) : False:=by
    have small:=(Finset.card_le_card h).trans Finset.card_le_two
    rw [F.card] at small;omega
  refine ⟨?_,?_,?_⟩
  · intro e;apply impossible (a:=name f.b) (b:=name f.c)
    rw [v,vertices,e];simp
  · intro e;apply impossible (a:=name f.b) (b:=name f.c)
    rw [v,vertices,e];simp
  · intro e;apply impossible (a:=name f.a) (b:=name f.c)
    rw [v,vertices,e];simp

private theorem alternatives (F : D.Face) (f : Face) (v : F.val=vertices D name f) :
    Carries D name false F f ∨ Carries D name true F f:=by
  obtain ⟨ab,ac,bc⟩:=distinct_sites D name v
  have all : name f.a∈(positiveTriangle F).vertices ∧ name f.b∈(positiveTriangle F).vertices ∧
      name f.c∈(positiveTriangle F).vertices:=by rw [positiveTriangle_vertices,v];simp [vertices]
  have ht:=positiveTriangle_valid D.normalizedCover F
  rcases (directed_or_swap_iff _ _ ht _ _).mpr ⟨ab,all.1,all.2.1⟩ with e|e
  · obtain ⟨h,k⟩:=Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges ht e all.2.2 ac.symm bc.symm
    left;intro s hs
    simp only [BareCollar.Face.edges,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl <;> assumption
  · obtain ⟨h,k⟩:=Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges ht e all.2.2 bc.symm ac.symm
    right;intro s hs
    simp only [BareCollar.Face.edges,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl <;> assumption

private theorem propagate {b : Bool} {F G : D.Face} (different : F≠G) {f h : Face}
    (across' : across f h=true) (v : G.val=vertices D name h) (curr : Carries D name b F f) :
    Carries D name b G h:=by
  obtain ⟨e,ef,eg⟩:=List.any_eq_true.mp across'
  have rev : (e.2,e.1)∈h.edges:=by simpa using eg
  have opposite : ¬Carries D name (!b) G h:=by
    intro bad
    have a:=curr e ef
    have c:=bad (e.2,e.1) rev
    apply different
    exact directed_edge_unique D.normalizedCover F G _ a
      (by cases b <;> simpa [direction] using c)
  cases b
  · exact (alternatives D name G h v).resolve_right opposite
  · exact (alternatives D name G h v).resolve_left opposite

/-- A shared edge of consecutive original faces fixes a single orientation for the
whole selection. The same argument applies when exterior collar faces are included. -/
theorem orient_faces (r : Fin 214) (F : Fin (faces r.val).length ↪ D.Face)
    (v : ∀i,(F i).val=vertices D name ((faces r.val).get i)) :
    ∃b,∀i,Carries D name b (F i) ((faces r.val).get i):=by
  let fs:=faces r.val
  obtain ⟨pos,parents⟩:=previous r
  let first : Fin fs.length:=⟨0,pos⟩
  have seed : ∃b,Carries D name b (F first) (fs.get first):=by
    rcases alternatives D name _ _ (v first) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨b,start⟩:=seed
  refine ⟨b,?_⟩
  have induction' (j : ℕ) (bound : j<fs.length) : Carries D name b (F ⟨j,bound⟩) (fs.get ⟨j,bound⟩):=by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases zero : j=0
      · subst j;exact start
      let i : Fin fs.length:=⟨j,bound⟩
      obtain ⟨k,_,edge⟩:=List.any_eq_true.mp (parents i (by change 0<j;omega))
      let prev : Fin fs.length:=⟨k.val,by have h:=k.isLt;change k.val<j at h;omega⟩
      apply propagate D name (F.injective.ne (show prev≠i by intro eq;have :=congrArg Fin.val eq;exact (Nat.ne_of_lt k.isLt) this)) edge (v i)
      exact ih k.val k.isLt prev.isLt
  exact fun i=>induction' i.val i.isLt

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceOrientation
