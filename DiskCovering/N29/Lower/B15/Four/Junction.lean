module

public import DiskCovering.N29.Lower.B15.Four.WalkFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (Autonomous FaceSet PhysicalDiagram Rim ShellPatch diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin 10→Fin n}

def junctionFace (k : Fin 4) (w : Fin 4 ↪ Fin n) (v : Fin 10→Fin n)
    (pos : Corner k→Fin 10) (i : Corner k) := insert (v (pos i)) ((walkEdge k i).image w)

/-- For each deep side, occurrences are assigned bijectively to original
shell third vertices. Occurrences on different sides may use the same shell vertex. -/
structure Rungs (F : FaceSet n) (k : Fin 4) (w : Fin 4 ↪ Fin n) (v : Fin 10→Fin n) (pos : Corner k→Fin 10) : Prop where
  positions : ∀ e∈sourceSides.get k,(crossings k e).image pos=shellChoices F v w e
  no_reuse : ∀ i j,walkEdge k i=walkEdge k j → pos i=pos j → i=j
  real : ∀ i,junctionFace k w v pos i∈F

private theorem enumerate {α β : Type*} (A : Finset α) (B : Finset β) [DecidableEq α] [DecidableEq β]
    [Nonempty β] (size : B.card=A.card) :
    ∃ z : α→β,A.image z=B ∧ Set.InjOn z (A : Set α) := by
  let x : ↥A ≃ Fin A.card:=Finset.equivFinOfCardEq rfl
  let y : ↥B ≃ Fin A.card:=Finset.equivFinOfCardEq size
  let t:=x.trans y.symm
  let z : α→β:=fun i=>if h : i∈A then (t ⟨i,h⟩).val else Classical.choice (inferInstance : Nonempty β)
  have atA {i} (m : i∈A) : z i=(t ⟨i,m⟩).val:=dite_eq_left m
  refine ⟨z,?_,?_⟩
  · ext j
    constructor
    · intro h;obtain ⟨i,m,rfl⟩:=Finset.mem_image.mp h;rw [atA m];exact (t ⟨i,m⟩).property
    · intro m;obtain ⟨i,eq⟩:=t.surjective (⟨j,m⟩ : ↥B)
      exact Finset.mem_image.mpr ⟨i.val,i.property,(atA i.property).trans (congrArg Subtype.val eq)⟩
  · intro i im j jm eq
    rw [atA im,atA jm] at eq
    exact congrArg Subtype.val (t.injective (Subtype.ext eq))

theorem assign {F : FaceSet n} {k : Fin 4} {w : Fin 4 ↪ Fin n}
    (counts : ∀ e∈sourceSides.get k,(shellChoices F v w e).card=(crossings k e).card) :
    ∃ pos : Corner k→Fin 10,Rungs F k w v pos := by
  let B (e : Finset (Fin 4)):=shellChoices F v w e
  let A (e : Finset (Fin 4)):=crossings k e
  have each (e) (em : e∈sourceSides.get k):=enumerate (A e) (B e) (counts e em)
  let name (e : Finset (Fin 4)) : Corner k→Fin 10:=if h : e∈sourceSides.get k then Classical.choose (each e h) else fun _=>0
  have maps {e} (m : e∈sourceSides.get k) : (A e).image (name e)=B e ∧ Set.InjOn (name e) (A e : Set (Corner k)):=by
    simpa only [name,dite_eq_left m] using Classical.choose_spec (each e m)
  let pos (i : Corner k):=name (walkEdge k i) i
  have id {e} {i} (m : i∈A e) : pos i=name e i:=by dsimp only [pos];rw [(Finset.mem_filter.mp m).2]
  have inA (i : Corner k) : i∈A (walkEdge k i):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have full {e} (m : e∈sourceSides.get k) : (A e).image pos=B e:=by
    rw [←(maps m).1]
    ext j
    constructor
    · intro hit;obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp hit
      exact Finset.mem_image.mpr ⟨i,im,(id im).symm⟩
    · intro hit;obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp hit
      exact Finset.mem_image.mpr ⟨i,im,id im⟩
  refine ⟨pos,fun e em=>full em,?_,?_⟩
  · intro i j same eq
    have fi:=inA i
    have fj : j∈A (walkEdge k i):=same.symm ▸ inA j
    exact (maps (walk_sides k i)).2 fi fj ((id fi).symm.trans (eq.trans (id fj)))
  · intro i
    have m : pos i∈B (walkEdge k i):=full (walk_sides k i) ▸ Finset.mem_image_of_mem pos (inA i)
    exact (Finset.mem_filter.mp m).2

def ActualRungs (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin 10→Fin n) : Prop :=
  let H:=Q\shell Q (positiveOwners d) D.labels.1
  let F:=onBlock D.labels.1 Q
  ∃ (k : Fin 4) (w : Fin 4 ↪ Fin n) (pos : Corner k→Fin 10),Finset.univ.image w=H ∧
    (sourceSides.get k).image (fun e=>e.image w)=innerEdges (onBlock (diskEdges D.labels.1) Q) H ∧
    (sourceTriangles.get k).image (fun f=>f.image w)=F.filter (fun f=>f⊆H) ∧ Rungs F k w v pos

theorem original_rungs (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (ps : P.size=10) (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (model : DeepShape D Q) : ActualRungs D Q v := by
  obtain ⟨k,w,h,sides,faces⟩:=model
  obtain ⟨pos,complete⟩:=assign (fun e em=>outer_fiber (k:=k) rfl rfl L.2.1 L.1 h sides faces (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.incidence A P ps L) em)
  exact ⟨k,w,pos,h,sides,faces,complete⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
