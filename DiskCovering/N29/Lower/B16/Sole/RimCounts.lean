module

public import DiskCovering.N29.Lower.B16.Sole.Circle
public import DiskCovering.N29.Lower.B15.Four.FacePropagation
public import DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex
meta import DiskCovering.N29.Lower.B16.Sole.Circle
meta import DiskCovering.N29.Lower.B15.Four.FacePropagation
meta import DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts
open DiskCovering.N29.Lower.Classification (Autonomous FaceSet PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} (P : ShellPatch (positiveOwners d) Q D.labels.1)
abbrev F (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) := onBlock D.labels.1 Q
private theorem vertex_mem (i : Fin P.size) : P.vertices i∈shell Q (positiveOwners d) D.labels.1 := by
  change P.vertices i∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
  rw [←P.vertex_set]
  exact Finset.mem_image_of_mem P.vertices (Finset.mem_univ i)

def arity (f : Finset (Fin n)) := (Finset.univ.filter (fun i=>P.inside i=f)).card
def boundarySites (f : Finset (Fin n)) := Finset.univ.filter (fun i=>P.vertices i∈f)
def consecutive {m : ℕ} (u : Finset (Fin m)) := u.filter (fun i=>finRotate m i∈u)

private theorem cycle {m : ℕ} (size : m=12) (u : Finset (Fin m)) :
    (u.card≤3 → (consecutive u).card≤2) ∧ (u.card≤2 → (consecutive u).card≤1) := by
  subst m
  exact (show ∀ u : Finset (Fin 12),(u.card≤3 → (consecutive u).card≤2) ∧ (u.card≤2 → (consecutive u).card≤1) by native_decide) u

theorem iff_inside (i : Fin P.size) {f : Finset (Fin n)} (mf : f∈F D Q) :
    P.inside i=f ↔ P.vertices i∈f ∧ P.vertices (finRotate P.size i)∈f := by
  constructor
  · rintro rfl;exact P.inside_edge i
  intro ⟨a,b⟩
  let u:=P.vertices i;let v:=P.vertices (finRotate P.size i)
  let e : Finset (Fin n):={u,v}
  have ne : u≠v:=P.vertices.injective.ne (Geometry.FiniteComplex.FinitePolygonComplex.next_ne (by have:=P.size_ge;omega) i).symm
  have sub : e⊆f:=Finset.insert_subset_iff.mpr ⟨a,Finset.singleton_subset_iff.mpr b⟩
  have edge : e∈onBlock (diskEdges D.labels.1) Q:=Finset.mem_filter.mpr ⟨mem_neighbors.mp
    (adjacent_of_face (Finset.mem_filter.mp mf).1 ne a b),sub.trans (Finset.mem_filter.mp mf).2⟩
  have ec:=P.incidence e edge
  rw [ite_eq_left (show e∈cyclicEdges P.vertices from Finset.mem_image_of_mem _ (Finset.mem_univ i))] at ec
  apply Finset.card_le_one.mp ec.le _ (Finset.mem_filter.mpr ⟨P.inside_mem i,?_⟩) _ (Finset.mem_filter.mpr ⟨mf,sub⟩)
  exact Finset.insert_subset_iff.mpr ⟨(P.inside_edge i).1,Finset.singleton_subset_iff.mpr (P.inside_edge i).2⟩

theorem counts (size : P.size=12) (x : Fin n) (off : x∉shell Q (positiveOwners d) D.labels.1)
    {f : Finset (Fin n)} (mf : f∈F D Q) : arity P f≤2 ∧ (x∈f → arity P f≤1) := by
  let u:=boundarySites P f
  have id : (Finset.univ.filter (fun i=>P.inside i=f))=consecutive u := by
    ext i;simp [consecutive,u,boundarySites,iff_inside P i mf]
  have img : u.image P.vertices⊆f := by
    intro z m;obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp m
    exact (Finset.mem_filter.mp im).2
  have num : f.card=3:=(D.incidences.faces f (Finset.mem_filter.mp mf).1).1
  have card : (u.image P.vertices).card=u.card:=Finset.card_image_of_injective _ P.vertices.injective
  have c0:=Finset.card_le_card img
  have bound:=cycle size u
  unfold arity;rw [id]
  refine ⟨bound.1 (by omega),?_⟩
  intro xf
  have smaller : u.image P.vertices⊆f.erase x := by
    intro z zm;apply Finset.mem_erase.mpr
    refine ⟨?_,img zm⟩
    rintro rfl
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp zm
    exact off (vertex_mem P i)
  have cnt:=Finset.card_le_card smaller
  rw [Finset.card_erase_of_mem xf] at cnt
  exact bound.2 (by omega)

theorem total_arity : ∑ f∈F D Q,arity P f=P.size := by
  simp only [arity,Finset.card_filter]
  rw [Finset.sum_comm]
  simp [P.inside_mem]

def stars (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) := (F D Q).filter (fun f=>x∈f)
def pure (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) := (F D Q).filter (fun f=>x∉f)
def cells (G : FaceSet n) (a : ℕ) := (G.filter (fun f=>arity P f=a)).card

variable {x : Fin n}

/-- Once some central face misses x, the original face adjacency forces a
star triangle whose opposite side belongs to the interior of the shell polygon. -/
theorem star_has_chord (A : Autonomous d mark r D.labels Q) (attach : n<(positiveOwners d).card+Q.card+4)
    (C : Circle D Q x) (_size : P.size=12) (hasPure : (pure D Q x).Nonempty) :
    cells P (stars D Q x) 1<(stars D Q x).card := by
  have off := (Finset.mem_sdiff.mp (C.sole.symm ▸ Finset.mem_singleton_self x)).2
  have ss (f) (fm : f∈stars D Q x):=Finset.mem_filter.mp fm
  by_contra! bad
  have all : (stars D Q x).filter (fun f=>arity P f=1)=stars D Q x :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) bad
  have step (f) (ff : f∈F D Q) (g) (gg : g∈F D Q) (share : Share f g) (xf : x∈f) : x∈g := by
    by_contra miss
    have mem : f∈(stars D Q x).filter (fun f=>arity P f=1):=all.symm ▸ (Finset.mem_filter.mpr ⟨ff,xf⟩ : f∈stars D Q x)
    have paid : arity P f=1:=(Finset.mem_filter.mp mem).2
    obtain ⟨i,im⟩:=Finset.card_pos.mp (show 0<(Finset.univ.filter (fun i=>P.inside i=f)).card by change 0<arity P f;omega)
    have id : P.inside i=f:=(Finset.mem_filter.mp im).2
    obtain ⟨a,af,b,bf,ab,ag,bg⟩:=share
    have aNe : a≠x:=fun eq=>miss (eq ▸ ag)
    have bNe : b≠x:=fun eq=>miss (eq ▸ bg)
    have num:= (D.incidences.faces f (Finset.mem_filter.mp ff).1).1
    have pair : ({a,b}:Finset (Fin n))=f.erase x := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨aNe,af⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨bNe,bf⟩)⟩
      · simp [Finset.card_erase_of_mem xf,num,ab]
    have inG (j : Fin P.size) (jf : P.vertices j∈f) : P.vertices j∈g := by
      have ne : P.vertices j≠x:=fun eq=>off (eq ▸ vertex_mem P j)
      have m : P.vertices j∈({a,b}:Finset (Fin n)):=pair.symm ▸ Finset.mem_erase.mpr ⟨ne,jf⟩
      exact (Finset.insert_subset_iff.mpr ⟨ag,Finset.singleton_subset_iff.mpr bg⟩ : ({a,b}:Finset (Fin n))⊆g) m
    have ends:=(iff_inside P i ff).mp id
    have same := (iff_inside P i gg).mpr ⟨inG i ends.1,inG _ ends.2⟩
    exact miss (id.symm.trans same ▸ xf)
  have count : 0<(stars D Q x).card:=by
    change 0<((F D Q).filter (fun f=>x∈f)).card
    rw [C.star.2.1];have:=C.star.1;omega
  obtain ⟨f,fm⟩:=Finset.card_pos.mp count
  obtain ⟨g,gm⟩:=hasPure
  have q:=Finset.mem_filter.mp gm
  exact q.2 (propagate A attach (fun t=>x∈t) step (ss f fm).1 q.1 (ss f fm).2)

def rows9 : List (ℕ×ℕ×ℕ×ℕ) := [(0,0,3,6),(0,1,2,7),(0,2,1,8),(1,0,2,8)]

/-- The observed quantities are counts of true central faces grouped by
their actual perimeter incidences. Every edge is billed through P.inside. -/
theorem nine (A : Autonomous d mark r D.labels Q) (attach : n<(positiveOwners d).card+Q.card+4)
    (C : Circle D Q x) (size : P.size=12) (cardQ : Q.card=13) (degree : (neighbors D.labels.1 x).card=9) :
    let S:=pure D Q x;let G:=stars D Q x
    (cells P S 0,cells P S 1,cells P S 2,cells P G 1)∈rows9 := by
  let S:=pure D Q x;let G:=stars D Q x
  have Fsize : (F D Q).card=12 := by
    have count : (F D Q).card+P.size+2=2*Q.card := P.face_count
    omega
  have Gsize : G.card=9:=C.star.2.1.trans degree
  have both:=Finset.card_filter_add_card_filter_not (s:=F D Q) (p:=fun f=>x∈f)
  change G.card+S.card=_ at both
  have ssize : S.card=3:=by omega
  have off := (Finset.mem_sdiff.mp (C.sole.symm ▸ Finset.mem_singleton_self x)).2
  let h:=cells P G 1
  have less : h<G.card:=star_has_chord P A attach C size (Finset.card_pos.mp (by change 0<S.card;omega))
  have p (f) (mem : f∈S) : arity P f≤2 :=(counts P size x off (Finset.mem_filter.mp mem).1).1
  have g (f) (mem : f∈G) : arity P f≤1:= (counts P size x off (Finset.mem_filter.mp mem).1).2 (Finset.mem_filter.mp mem).2
  have num : cells P S 0+cells P S 1+cells P S 2=S.card := by
    have ones : (∑ _ ∈ S,(1:ℕ))=S.card:=by simp
    rw [←ones]
    simp only [cells,Finset.card_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f mem;have:=p f mem;split_ifs <;> omega
  have part : (∑ f∈S,arity P f)=cells P S 1+2*cells P S 2 := by
    simp only [cells,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f mem;have:=p f mem;split_ifs <;> omega
  have grad : (∑ f∈G,arity P f)=h := by
    simp only [h,cells,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro f mem;have:=g f mem;split_ifs <;> omega
  have full:=Finset.sum_filter_add_sum_filter_not (F D Q) (fun f=>x∈f) (arity P)
  change (∑ f∈G,arity P f)+(∑ f∈S,arity P f)=_ at full
  rw [grad,part,total_arity,size] at full
  change (cells P S 0,cells P S 1,cells P S 2,h)∈rows9
  simp only [rows9,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts
