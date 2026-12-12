module

public import DiskCovering.N29.Lower.B18.K9.Cycle
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence
public import DiskCovering.N29.Lower.Residual.Bridge.Leaf

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch diskEdges ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord
open scoped Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)}
abbrev Shell := Fin 11
def spin (b : Bool) (u i : Shell) := u+(if b then -i else i)
def rimPair (i j : Shell) := decide (i+1=j ∨ j+1=i)
theorem perimeter : ∀ i j : Shell,(∃ t : Shell,({i,j}:Finset Shell)={t,finRotate 11 t}) ↔ rimPair i j=true:=by decide +kernel
def boundary (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=11) : Shell ↪ Fin n :=
  (finCongr hk.symm).toEmbedding.trans P.vertices
def support (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=11) (i : Shell) := P.supporter (finCongr hk.symm i)
theorem shellImage (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=11) :
    Finset.univ.image (boundary P hk)=ownerShell Q (positiveOwners d) (diskEdges D.labels.1) := by
  rw [←P.vertex_set];ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩;exact ⟨finCongr hk.symm j,rfl⟩
  · rintro ⟨j,rfl⟩;exact ⟨(finCongr hk.symm).symm j,by simp [boundary]⟩

def slot (back : Bool) (s i : Shell) := if back then spin true s (i+1) else spin false s i

private theorem continue_cycle : ∀ (back : Bool) (s i z : Shell),rimPair (spin back s (i+1)) z=true →
    z≠spin back s i → z=spin back s (i+1+1) := by decide +kernel

/-- Recover the dihedral action from the first two vertices and the local
edge at each successive position. No enumeration of functions 10 → 10. -/
theorem circle_order (f : Shell→Shell) (inj : Function.Injective f) (links : ∀ i,rimPair (f i) (f (i+1))=true) :
    ∃ (back : Bool) (s : Shell),∀ i,f i=spin back s i := by
  let s := f 0
  have start : ∃ back : Bool,f 0=spin back s 0 ∧ f 1=spin back s 1 := by
    have law : ∀ a b : Shell,rimPair a b=true → ∃ back : Bool,a=spin back a 0 ∧ b=spin back a 1 := by decide +kernel
    exact law _ _ (links 0)
  obtain ⟨b,zero,one⟩ := start
  have recurrence (k : Nat) : f (Fin.ofNat 11 k)=spin b s (Fin.ofNat 11 k) ∧
      f (Fin.ofNat 11 k+1)=spin b s (Fin.ofNat 11 k+1) := by
    induction k with
    | zero => simpa using And.intro zero one
    | succ k ih =>
      let i := Fin.ofNat 11 k
      have edge := links (i+1)
      rw [show f (i+1)=_ from ih.2] at edge
      have ne : f (i+1+1)≠spin b s i := by
        rw [←ih.1];exact inj.ne ((by decide : ∀ i : Shell,i+1+1≠i) i)
      have next : Fin.ofNat 11 (k+1) = i+1 := (Fin.ofNat_add k (1 : Shell)).symm
      rw [next]
      exact ⟨ih.2,continue_cycle b s i _ edge ne⟩
  exact ⟨b,s,fun i => by simpa using (recurrence i.val).1⟩

theorem align (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hk : P.size=11) {V O : Shell→Fin n}
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 V O) :
    ∃ (back : Bool) (s : Shell),∀ j : Shell,V j=boundary P hk (spin back s j) ∧ O j=support P hk (slot back s j) := by
  let e := finCongr hk.symm
  let b := boundary P hk
  have step (i : Shell) : finRotate 11 i = i+1 := (by decide : ∀ j : Shell,finRotate 11 j=j+1) i
  have next (i : Shell) : finRotate P.size (e i)=e (i+1) := by
    rw [←step i]
    exact (Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate hk.symm i).symm
  have present (i : Shell) : V i∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) := by
    change V i ∈ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
    rw [← L.2.1]
    exact Finset.mem_image_of_mem V (Finset.mem_univ i)
  have sh (i : Shell) := (Finset.mem_filter.mp (present i)).1
  have owns (i : Shell) : O i∈positiveOwners d := L.2.2.1 i
  have notO {x} (q : x∈Q) : x∉positiveOwners d := Finset.disjoint_left.mp A.nonowners q
  have choose_vertex (i : Shell) : ∃ j : Shell,b j=V i := by
    have x := present i;rw [←shellImage P hk] at x
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp x;exact ⟨j,eq⟩
  choose τ pos using choose_vertex
  have Vi : Function.Injective V := L.1
  have inj : Function.Injective τ := by intro i j eq;apply Vi;rw [←pos i,←pos j,eq]
  have bo (j : Shell) : b j∉positiveOwners d := notO (Finset.mem_filter.mp
    (shellImage P hk ▸ Finset.mem_image_of_mem b (Finset.mem_univ j))).1
  have edge (i : Shell) : ∃ j : Shell,({τ i,τ (i+1)}:Finset Shell)={j,j+1} ∧ O i=support P hk j := by
    let f : Finset (Fin n) := {V i,V (i+1),O i}
    have fi : f∈D.labels.1 := by simpa only [f,step i] using L.2.2.2 i
    have outside : ¬f⊆Q := fun sub => notO (sub (by simp [f] : O i∈f)) (owns i)
    obtain ⟨j,map⟩ := Residual.Bridge.Receiver.BridgeLeaf.only_shell_support D A P (Vi.ne ((by decide : ∀ i : Shell,i≠i+1) i))
      (sh i) (sh (i+1)) fi (by simp [f]) (by simp [f]) outside
    let t := e.symm j
    have h : f={b t,b (t+1),support P hk t} := by
      change f={P.vertices (e t),P.vertices (e (t+1)),P.supporter (e t)}
      rw [←next t, e.apply_symm_apply j]
      exact map
    have same : O i=support P hk t := by
      have mem := h ▸ (by simp [f] : O i∈f)
      have left : O i≠b t := fun eq => bo t (eq ▸ owns i)
      have right : O i≠b (t+1) := fun eq => bo (t+1) (eq ▸ owns i)
      simpa [left,right] using mem
    refine ⟨t,?_,same⟩
    apply Finset.image_injective b.injective
    simp only [Finset.image_insert,Finset.image_singleton,pos]
    have remove := congrArg (fun g : Finset (Fin n) => g.erase (O i)) h
    have va := notO (sh i);have vb := notO (sh (i+1));have oc := owns i
    have ba := bo t;have bb := bo (t+1)
    have v₀ : V i≠O i := fun eq => va (eq.symm ▸ oc)
    have v₁ : V (i+1)≠O i := fun eq => vb (eq.symm ▸ oc)
    have b₀ : b t≠O i := fun eq => ba (eq.symm ▸ oc)
    have b₁ : b (t+1)≠O i := fun eq => bb (eq.symm ▸ oc)
    simpa [f,←same,Finset.erase_insert_of_ne,v₀,v₁,b₀,b₁,Ne.symm v₀,Ne.symm v₁,Ne.symm b₀,Ne.symm b₁] using remove
  have links (i : Shell) : rimPair (τ i) (τ (i+1))=true := by
    obtain ⟨j,h,_⟩ := edge i
    apply (perimeter _ _).mp
    exact ⟨j,by simpa only [step j] using h⟩
  obtain ⟨back,s,order⟩ := circle_order τ inj links
  have unique : ∀ (b : Bool) (s i j : Shell),({spin b s i,spin b s (i+1)}:Finset Shell)={j,j+1} → slot b s i=j := by decide +kernel
  refine ⟨back,s,fun i => ?_⟩
  obtain ⟨j,atEdge,pay⟩ := edge i
  rw [order,order] at atEdge
  exact ⟨(pos i).symm.trans (congrArg b (order i)),(unique back s i j atEdge).symm ▸ pay⟩

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment
