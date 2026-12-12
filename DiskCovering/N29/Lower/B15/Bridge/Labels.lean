module

public import DiskCovering.N29.Lower.B15.Bridge.Edges

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B16.Classification.SixteenCore
open scoped Classical BigOperators
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
abbrev Shell := Fin 10
abbrev Deep := Fin 3
abbrev Vertex := Fin 13
def sx (j : Shell) : Vertex := ⟨j.val,by omega⟩
def dx (j : Deep) : Vertex := ⟨10+j.val,by omega⟩
def sites (C : Core D Q) : Deep→Fin n := ![C.a,C.b,C.c]
def boundary (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) : Shell ↪ Fin n :=
  (finCongr hk.symm).toEmbedding.trans P.vertices
def label (C : Core D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) (u : Vertex) : Fin n :=
  if h : u.val<10 then boundary P hk ⟨u.val,h⟩ else sites C ⟨u.val-10,by omega⟩

theorem shell_label (C : Core D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) (j : Shell) :
    label C P hk (sx j)=boundary P hk j := by simp [label,sx,j.isLt]
theorem deep_label (C : Core D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) (j : Deep) :
    label C P hk (dx j)=sites C j := by simp [label,dx,show ¬10+j.val<10 by omega]

theorem shellImage (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) :
    Finset.univ.image (boundary P hk)=ownerShell Q (positiveOwners d) (diskEdges D.labels.1) := by
  rw [←P.vertex_set];ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩;exact ⟨finCongr hk.symm j,rfl⟩
  · rintro ⟨j,rfl⟩;exact ⟨(finCongr hk.symm).symm j,by simp [boundary]⟩

theorem deepImage (C : Core D Q) : Finset.univ.image (sites C)=deep D Q := by
  rw [C.labels]
  ext i
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩;fin_cases j <;> simp [sites]
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

def Labelled (C : Core D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) : Prop :=
  Function.Injective (label C P hk) ∧ Finset.univ.image (label C P hk)=Q

theorem labelled (C : Core D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) : Labelled C P hk := by
  have di : Function.Injective (sites C) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [sites,C.distinct.1,C.distinct.2.1,C.distinct.2.2,
      Ne.symm C.distinct.1,Ne.symm C.distinct.2.1,Ne.symm C.distinct.2.2]
  have de (j : Deep) : sites C j∈deep D Q := deepImage C ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have sh (j : Shell) : boundary P hk j∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) :=
    shellImage P hk ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have apart (i : Shell) (j : Deep) : boundary P hk i≠sites C j := by
    intro same;exact (Finset.mem_sdiff.mp (de j)).2 (same ▸ sh i)
  have kinds : ∀ v : Vertex,(∃ i : Shell,sx i=v) ∨ ∃ j : Deep,dx j=v := by decide +kernel
  constructor
  · intro i j eq
    rcases kinds i with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases kinds j with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact congrArg sx ((boundary P hk).injective (by simpa only [shell_label] using eq))
    · exact (apart x y (by simpa only [shell_label,deep_label] using eq)).elim
    · exact (apart y x (by simpa only [shell_label,deep_label] using eq.symm)).elim
    · exact congrArg dx (di (by simpa only [deep_label] using eq))
  · ext t;constructor
    · rintro ht;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      rcases kinds i with ⟨j,rfl⟩|⟨j,rfl⟩
      · rw [shell_label];exact (Finset.mem_filter.mp (sh j)).1
      · rw [deep_label];exact (Finset.mem_sdiff.mp (de j)).1
    · intro inside
      by_cases s : t∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
      · rw [←shellImage P hk] at s
        obtain ⟨j,_,eq⟩ := Finset.mem_image.mp s
        exact Finset.mem_image.mpr ⟨sx j,Finset.mem_univ _,(shell_label C P hk j).trans eq⟩
      · have deep : t∈deep D Q := Finset.mem_sdiff.mpr ⟨inside,s⟩
        rw [←deepImage C] at deep
        obtain ⟨j,_,eq⟩ := Finset.mem_image.mp deep
        exact Finset.mem_image.mpr ⟨dx j,Finset.mem_univ _,(deep_label C P hk j).trans eq⟩

def Edge (u : Vertex→Fin n) (F : FaceSet n) (x y : Vertex) := u y∈neighbors F (u x)
def Faces (u : Vertex→Fin n) (F : FaceSet n) (x y z : Vertex) := ({u x,u y,u z}:Finset (Fin n))∈F

theorem cliques (C : Core D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10)
    (x y z : Vertex) (xy : x≠y) (yz : y≠z) (zx : z≠x) :
    let u := label C P hk
    Faces u (onBlock D.labels.1 Q) x y z ↔ Edge u D.labels.1 x y ∧ Edge u D.labels.1 y z ∧ Edge u D.labels.1 z x := by
  let u := label C P hk
  have input := labelled C P hk
  have mem (i : Vertex) : u i∈Q := input.2 ▸ Finset.mem_image_of_mem u (Finset.mem_univ i)
  constructor
  · intro h;have hf := (Finset.mem_filter.mp h).1
    exact ⟨adjacent_of_face hf (input.1.ne xy) (by simp) (by simp),
      adjacent_of_face hf (input.1.ne yz) (by simp) (by simp),adjacent_of_face hf (input.1.ne zx) (by simp) (by simp)⟩
  · rintro ⟨a,b,c⟩
    exact Finset.mem_filter.mpr ⟨original_three D a b c,by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨mem x,mem y,mem z⟩⟩

theorem completeFaces (C : Core D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10)
    {f : Finset (Fin n)} (m : f∈onBlock D.labels.1 Q) :
    let u := label C P hk
    ∃ x y z : Vertex,x≠y ∧ y≠z ∧ z≠x ∧ f={u x,u y,u z} ∧
      Edge u D.labels.1 x y ∧ Edge u D.labels.1 y z ∧ Edge u D.labels.1 z x := by
  let u := label C P hk
  obtain ⟨mem,inside⟩ := Finset.mem_filter.mp m
  obtain ⟨i,j,k,ij,ik,jk,feq⟩ := Finset.card_eq_three.mp (D.incidences.faces f mem).1
  have reach (w) (h : w∈f) : ∃ v : Vertex,u v=w := by
    have found := inside h
    rw [←(labelled C P hk).2] at found
    exact (Finset.mem_image.mp found).imp (fun x hx => hx.2)
  obtain ⟨x,ax⟩ := reach i (by rw [feq];simp)
  obtain ⟨y,ay⟩ := reach j (by rw [feq];simp)
  obtain ⟨z,az⟩ := reach k (by rw [feq];simp)
  have xy : x≠y := fun eq => ij (ax.symm.trans ((congrArg u eq).trans ay))
  have yz : y≠z := fun eq => jk (ay.symm.trans ((congrArg u eq).trans az))
  have zx : z≠x := fun eq => ik.symm (az.symm.trans ((congrArg u eq).trans ax))
  have e : f={u x,u y,u z} := by rw [ax,ay,az];exact feq
  have original : ({u x,u y,u z}:Finset (Fin n))∈onBlock D.labels.1 Q := by rw [←e];exact m
  exact ⟨x,y,z,xy,yz,zx,e,(cliques C P hk x y z xy yz zx).mp original⟩

structure Drawing (C : Core D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) : Prop where
  named : Labelled C P hk
  chords : ((shellEdges D Q) \ cyclicEdges P.vertices).card≤1
  path : ({C.a,C.b,C.c}:Finset (Fin n))∉onBlock D.labels.1 Q → shellEdges D Q=cyclicEdges P.vertices
  rows : ∀ x y z : Vertex,x≠y → y≠z → z≠x →
    let u := label C P hk
    (Faces u (onBlock D.labels.1 Q) x y z ↔ Edge u D.labels.1 x y ∧ Edge u D.labels.1 y z ∧ Edge u D.labels.1 z x)
  all : ∀ f∈onBlock D.labels.1 Q,
    let u := label C P hk
    ∃ x y z : Vertex,x≠y ∧ y≠z ∧ z≠x ∧ f={u x,u y,u z} ∧
      Edge u D.labels.1 x y ∧ Edge u D.labels.1 y z ∧ Edge u D.labels.1 z x

theorem draw (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) (outer : Outside D Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (shape : Profile D P 13 10 12 14 3)
    (C : Core D Q) : Drawing C P shape.2.1 :=
  ⟨labelled C P shape.2.1,(excess M A outer P shape C).1,(excess M A outer P shape C).2,
    cliques C P shape.2.1,fun _ mem => completeFaces C P shape.2.1 mem⟩

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore
