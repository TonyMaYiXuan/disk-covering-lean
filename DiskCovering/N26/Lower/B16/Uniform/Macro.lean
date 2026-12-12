module

public import DiskCovering.N26.Lower.B16.Uniform.Oriented
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut
meta import DiskCovering.N26.Lower.B16.Uniform.Oriented
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census.Macro
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators

abbrev Site := Fin 24
abbrev Sector := Fin 8
abbrev Mark := Sector × Fin 4
def even (i : Sector) : Site := ⟨2*i.val,by omega⟩
def odd (i : Sector) : Site := ⟨2*i.val+1,by omega⟩
def shell (i : Sector) : Site := ⟨16+i.val,by omega⟩
def following (i : Sector) := finRotate 8 i
def preceding (i : Sector) := (finRotate 8).symm i

/-- Positive boundary of each four-sided sector after removal of the original
central patch and its eight distinct outside SSO triangles. -/
def target (m : Mark) : Site × Site :=
  let i := m.1
  if m.2=0 then (even i,odd i) else if m.2=1 then (odd i,even (following i))
  else if m.2=2 then (even (following i),shell i) else (shell i,even i)

def ends (m : Mark) : Finset Site := {(target m).1,(target m).2}

private theorem finite_marks :
    (∀ a b : Mark, target a=target b → a=b) ∧
    (∀ a b c : Mark, a≠b → a≠c → b≠c → 4≤((ends a ∪ ends b) ∪ ends c).card) ∧
    (∀ (i : Sector) (j : Mark), j≠(i,0) →
      ((target j).1=odd i ∨ (target j).2=even i) →
      j=(i,1) ∨ j=(i,3) ∨ j=(preceding i,1)) := by
  let marks : List Mark := (List.finRange 8).flatMap fun i => (List.finRange 4).map (i, ·)
  have hm (m : Mark) : m ∈ marks := by
    exact List.mem_flatMap.mpr ⟨m.1, List.mem_finRange _, List.mem_map.mpr
      ⟨m.2, List.mem_finRange _, rfl⟩⟩
  have checked :
      (marks.all fun a => marks.all fun b =>
        !decide (target a=target b) || decide (a=b)) = true ∧
      (marks.all fun a => marks.all fun b => marks.all fun c =>
        !(decide (a≠b) && decide (a≠c) && decide (b≠c)) ||
        decide (4≤((ends a ∪ ends b) ∪ ends c).card)) = true ∧
      ((List.finRange 8).all fun i => marks.all fun j =>
        !(decide (j≠(i,0)) && decide ((target j).1=odd i ∨ (target j).2=even i)) ||
        decide (j=(i,1) ∨ j=(i,3) ∨ j=(preceding i,1))) = true := by native_decide
  obtain ⟨injective, three, options⟩ := checked
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at injective three options
  refine ⟨?_, ?_, ?_⟩
  · intro a b eq
    simpa [eq] using injective a (hm a) b (hm b)
  · intro a b c ab ac bc
    simpa [ab,ac,bc] using three a (hm a) b (hm b) c (hm c)
  · intro i j ne eq
    simpa [ne,eq] using options i j (hm j)

private theorem compatible {V : Type*} [DecidableEq V] (t : DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle V)
    {a b c d : V} (hb : (a,b)∈directedEdges t) (hd : (c,d)∈directedEdges t)
    (n : (a,b)≠(c,d)) : b=c ∨ d=a := by
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hb hd
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all

open scoped Classical
noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}

structure Ledger (F : Type*) [Fintype F] where
  label : Site ↪ Fin D.m
  place : F → D.Face
  select : Mark → F
  side : ∀ m, (label (target m).1,label (target m).2) ∈
    directedEdges (positiveTriangle (place (select m)))
  available : Fintype.card F=16

variable {F : Type*} [Fintype F] [DecidableEq F] (H : Ledger (D:=D) F)

omit [DecidableEq F] in
private theorem incident (x : F) (j : Mark) (hj : H.select j=x) :
    (ends j).image H.label ⊆ (H.place x).val := by
  obtain ⟨_,_,a,b,_⟩ := directed_edge_owners D.normalizedCover _ (H.side j)
  rw [hj] at a b
  intro v hv
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
  rcases Finset.mem_insert.mp he with rfl|he
  · exact a
  · rw [Finset.mem_singleton.mp he]; exact b

private theorem at_most_two (x : F) :
    (Finset.univ.filter (fun m => H.select m=x)).card≤2 := by
  by_contra! tooMany
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp tooMany
  let s := (ends i ∪ ends j) ∪ ends k
  have sub : s.image H.label ⊆ (H.place x).val := by
    intro v hv
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hv
    rcases Finset.mem_union.mp hm with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact incident H x i (Finset.mem_filter.mp hi).2 (Finset.mem_image_of_mem _ h)
      · exact incident H x j (Finset.mem_filter.mp hj).2 (Finset.mem_image_of_mem _ h)
    · exact incident H x k (Finset.mem_filter.mp hk).2 (Finset.mem_image_of_mem _ h)
  have cnt := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ H.label.injective,(H.place x).card] at cnt
  have low : 4≤s.card := finite_marks.2.1 i j k ij ik jk
  omega

theorem exactly_two (x : F) : (Finset.univ.filter (fun m => H.select m=x)).card=2 := by
  have upper := at_most_two H x
  by_contra bad
  have strict := Finset.sum_lt_sum (s:=Finset.univ) (fun e _ => at_most_two H e)
    ⟨x,Finset.mem_univ _,show (Finset.univ.filter (fun m => H.select m=x)).card<2 by omega⟩
  have count := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
    (f:=H.select) (fun i _ => Finset.mem_univ _)
  have n : Fintype.card Mark=32 := by decide
  simp only [Finset.card_univ,n] at count
  simp only [Finset.sum_const,Finset.card_univ,H.available,nsmul_eq_mul] at strict
  omega

theorem first_options (i : Sector) :
    H.select (i,0)=H.select (i,1) ∨ H.select (i,0)=H.select (i,3) ∨
    H.select (i,0)=H.select (preceding i,1) := by
  let e : Mark := (i,0)
  let x := H.select e
  let set := Finset.univ.filter fun m => H.select m=x
  have small : e∈set := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have other : ∃j∈set,j≠e := by
    by_contra! no
    have sub : set⊆{e} := fun j hj => Finset.mem_singleton.mpr (no j hj)
    have ct := Finset.card_le_card sub
    simp only [Finset.card_singleton] at ct
    have ex : set.card=2 := exactly_two H x
    omega
  obtain ⟨j,hj,ne⟩ := other
  have je : H.select j=H.select e := (Finset.mem_filter.mp hj).2
  have hj := H.side j
  rw [je] at hj
  have ne' : (H.label (target e).1,H.label (target e).2)≠(H.label (target j).1,H.label (target j).2) := by
    intro eq
    exact ne (finite_marks.1 _ _ (Prod.ext (H.label.injective (congrArg Prod.fst eq).symm)
      (H.label.injective (congrArg Prod.snd eq).symm)))
  have cmp := compatible _ (H.side e) hj ne'
  have ord : (target j).1=odd i ∨ (target j).2=even i := cmp.imp
    (fun h => H.label.injective h.symm) (fun h => H.label.injective h)
  rcases finite_marks.2.2 i j ne ord with rfl|rfl|rfl
  · exact Or.inl je.symm
  · exact Or.inr (Or.inl je.symm)
  · exact Or.inr (Or.inr je.symm)

/-- A boundary site whose two true boundary sides occur in a single
triangle cannot have another original Voronoi neighbour. -/
theorem ear_only {n : ℕ} {c : Fin n → Point} {v first last : Fin n}
    (P : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.Data c (fun _ => True) v first last)
    (f : VoronoiFace c) (hf : v∈f.val) (ha : first∈f.val) (hb : last∈f.val)
    (w : Fin n) (hw : w≠v) (t : VoronoiFace c) (ht : v∈t.val) (wt : w∈t.val) :
    w=first ∨ w=last := by
  obtain ⟨j,rfl⟩ := P.face_complete f trivial hf
  let a : Fin P.length := ⟨j.val,by have := j.isLt; omega⟩
  let b : Fin P.length := ⟨j.val+1,by have := j.isLt; omega⟩
  let l : Fin P.length := ⟨0,by have := P.length_ge_two; omega⟩
  let r : Fin P.length := ⟨P.length-1,by have := P.length_ge_two; omega⟩
  have identify (u : Fin P.length) (mem : P.vertex u∈(P.face j).val) : u=a ∨ u=b := by
    rw [P.face_vertices] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    have pair : P.vertex u=P.vertex a ∨ P.vertex u=P.vertex b := mem.resolve_left (P.vertex_ne u)
    exact pair.imp (fun ha => P.vertex.injective ha) (fun hb => P.vertex.injective hb)
  have hl := identify l (by change P.vertex ⟨0,_⟩∈_; rw [P.first_eq]; exact ha)
  have hr := identify r (by change P.vertex ⟨P.length-1,_⟩∈_; rw [P.last_eq]; exact hb)
  have len : P.length=2 := by
    rcases hl with h|h <;> rcases hr with h'|h'
    all_goals
      have e := congrArg Fin.val h
      have e' := congrArg Fin.val h'
      dsimp only [a,b,l,r] at e e'
      have := P.length_ge_two
      omega
  obtain ⟨z,hz⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut.vertex_index P t trivial ht wt hw
  rcases (show z=l ∨ z=r by by_cases h : z.val=0; exact Or.inl (Fin.ext h); right; apply Fin.ext; dsimp [r]; have := z.isLt; omega) with ee|ee
  · rw [←hz,ee]; exact Or.inl P.first_eq
  · rw [←hz,ee]; exact Or.inr P.last_eq

end
end DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census.Macro
