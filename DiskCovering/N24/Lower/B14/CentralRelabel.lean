module

public import DiskCovering.N24.Lower.B14.CentralFamily

@[expose] public section

namespace DiskCovering.N24.Lower.B14.CentralRelabel
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.NamedPins DiskCovering.N24.Lower.B14.AnnularPacket

def Directed {α β : Type*} (s : α→α) (t : β→β) (rev : Bool) (f : α→β) :=
  ∀ i,if rev then t (f (s i))=f i else t (f i)=f (s i)

theorem compose {α β γ : Type*} {a : α→α} {b : β→β} {c : γ→γ}
    {f : α→β} {g : β→γ} {p q : Bool} (F : Directed a b p f) (G : Directed b c q g) :
    Directed a c (Bool.xor p q) (g ∘ f) := by
  intro i
  cases p <;> cases q <;> simp only [Directed,Bool.xor,Function.comp_apply,Bool.false_eq_true,ite_true,ite_false] at F G ⊢
  · exact (G (f i)).trans (congrArg g (F i))
  · rw [←F i]; exact G (f i)
  · exact (G (f (a i))).trans (congrArg g (F i))
  · have at_next := G (f (a i)); rwa [F i] at at_next

def shellLabel {k : ℕ} (hk : k≤10) (i : Fin k) : Fin 24 := ⟨14+i.val,by have := i.isLt; omega⟩

/-- All three lists of names use one old-to-new correspondence. In particular
the two deep labels may be exchanged independently of either ring coordinate. -/
structure Action (k : ℕ) (hk : k≤10) where
  rev : Bool
  owner : Fin 14 ≃ Fin 14
  shell : Fin k ≃ Fin k
  site : Fin 24 ≃ Fin 24
  ownerStep : Directed (finRotate 14) (finRotate 14) rev owner
  shellStep : Directed (finRotate k) (finRotate k) rev shell
  atOwner : ∀ i : Fin 14,site (ownerId i)=ownerId (owner i)
  atShell : ∀ i : Fin k,site (shellLabel hk i)=shellLabel hk (shell i)
  atDeep : ∀ v : Fin 24,14+k≤(site v).val ↔ 14+k≤v.val

noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}
variable {hk : C.rim.size≤10} (A : Action C.rim.size hk) (P : Placement D C)

def reframe : Placement D C where
  rev := Bool.xor A.rev P.rev
  O := A.owner.trans P.O
  S := A.shell.trans P.S
  owner_next := compose (f:=A.owner) (g:=P.O) A.ownerStep P.owner_next
  shell_next := compose (f:=A.shell) (g:=P.S) A.shellStep P.shell_next

def relabel (L : Labels D C P.O P.S) : Labels D C (reframe A P).O (reframe A P).S where
  site := A.site.toEmbedding.trans L.site
  owner_eq i := by
    change L.site (A.site (ownerId i))=D.boundary.owner (P.O (A.owner i))
    rw [A.atOwner]; exact L.owner_eq _
  shell_eq i := by
    change L.site (A.site (shellLabel hk i))=C.rim.vertex (P.S (A.shell i))
    rw [A.atShell]; exact L.shell_eq _
  deep_labels v mem := by
    obtain ⟨i,bound,eq⟩ := L.deep_labels v mem
    refine ⟨A.site.symm i,(A.atDeep _).mp (by simpa using bound),?_⟩
    change L.site (A.site (A.site.symm i))=v
    simpa using eq
  tail_deep i bound := L.tail_deep _ ((A.atDeep i).mpr bound)
  complete v := by
    obtain ⟨i,eq⟩ := L.complete v
    refine ⟨A.site.symm i,?_⟩
    change L.site (A.site (A.site.symm i))=v
    simpa using eq

/-- Read the old face in the same order as the new row. Sorting may reorder
its three original sites but preserves its actual Voronoi witness. -/
theorem original_iff (L : Labels D C P.O P.S) (a b d : Fin 24) :
    original D C (relabel A P L) a b d ↔ original D C L (A.site a) (A.site b) (A.site d) := Iff.rfl

theorem inner (L : Labels D C P.O P.S) (i : Fin 677)
    (hs : (DiskCovering.N24.Lower.B14.InnerTerminal.row i).word.length=C.rim.size)
    (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0) (hr : D.rho≤comparisonRadius)
    (required : ∀ g∈(DiskCovering.N24.Lower.B14.InnerTerminal.row i).groups,∀ k,groupKey (DiskCovering.N24.Lower.B14.InnerTerminal.row i) g=some k →
      k.a<k.b ∧ k.b<k.c ∧ original D C L (A.site k.a) (A.site k.b) (A.site k.c)) : False := by
  let T := relabel A P L
  apply DiskCovering.N24.Lower.B14.InnerTerminal.excludes hb hm ha hr (reframe A P) T i hs
  intro x hx
  obtain ⟨k,hmk,rfl⟩ := List.mem_map.mp hx
  obtain ⟨g,hg,key⟩ := List.mem_filterMap.mp hmk
  obtain ⟨ab,bc,f⟩ := required g hg k key
  have mapped := (original_iff A P L k.a k.b k.c).mpr f
  have claim := code_in_source D C T mapped
  have e : DiskCovering.N24.Lower.B14.AnnularPacket.code k.a.val k.b.val k.c.val=k.code := by
    change k.a.val<k.b.val at ab
    change k.b.val<k.c.val at bc
    dsimp [DiskCovering.N24.Lower.B14.AnnularPacket.code,NamedPins.Key.code,tripleCode]; omega
  rwa [e] at claim

end
end DiskCovering.N24.Lower.B14.CentralRelabel
