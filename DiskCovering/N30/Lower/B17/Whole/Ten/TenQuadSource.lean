module

public import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCuts
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCuts

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenQuadSource
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCuts Fin.NatCast DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B18.Planar.B18Actual

def long (p : Rim) : Chord := (10+p.val:ℕ)
def active (g : Graph) : RimSet := g.left∪g.middle∪g.right
def possible (a b : Rim) : Bool := ring a b || (slot a b).isSome

private theorem possible_of {c : Chords} {a b : Rim} (h : rimEdge c a b=true) :
    possible a b=true := by
  cases e:ring a b <;> cases f:slot a b <;> simp_all [possible,rimEdge]

private theorem local_rules : ∀p : Rim,
    slot p (p+3)=some (long p) ∧ ring p (p+3)=false ∧
    ring p (p+1)=true ∧ ring (p+1) (p+2)=true ∧ ring (p+2) (p+3)=true ∧
    (∀j,possible p j=true → possible (p+3) j=true → j=p+1 ∨ j=p+2) ∧
    (∀t : Vertex,restricted (long p) (p+1) t=false →
      t=.inl p ∨ t=.inl (p+1) ∨ t=.inl (p+2) ∨ t=.inl (p+3)) ∧
    (∀t : Vertex,restricted (long p) (p+2) t=false →
      t=.inl p ∨ t=.inl (p+1) ∨ t=.inl (p+2) ∨ t=.inl (p+3)) ∧
    (∀d : Deep,restricted (long p) (p+1) (.inr d)=true ∧
      restricted (long p) (p+2) (.inr d)=true) := by decide +kernel

private theorem membership (g : Graph) (p : Rim) : p∈active g ↔ ∃d : Deep,g.adj (.inl p) (.inr d)=true := by
  simp only [active,Finset.mem_union,TenGraph.Graph.adj,decide_eq_true_eq,Fin.exists_fin_succ,TenGraph.Graph.mask]
  aesop

/-- The three possible within-cap neighbors of each private shell. -/
def firstChoices (p : Rim) (diagonal : Bool) : Finset Vertex :=
  if diagonal then {.inl p,.inl (p+2),.inl (p+3)} else {.inl p,.inl (p+2)}
def secondChoices (p : Rim) (diagonal : Bool) : Finset Vertex :=
  if diagonal then {.inl p,.inl (p+1),.inl (p+3)} else {.inl (p+1),.inl (p+3)}

private theorem choice_counts : ∀p : Rim,∀l r : Bool, ¬(l=true ∧ r=true) →
    (firstChoices p l).card+(secondChoices p r).card≤5:=by decide +kernel

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "G" => raw M P hk three
local notation "S" => shell M P hk

include hm hb whole in
private theorem symm (a b : Vertex) : ((raw M P hk three).adj) a b=((raw M P hk three).adj) b a:=by
  have ph:=physical_edges M P hk three hm hb whole
  exact Bool.eq_iff_iff.mpr ((ph a b).trans (Iff.trans ⟨DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent.symm,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent.symm⟩ (ph b a).symm))

include hm hb whole in
private theorem irreflexive (a : Vertex) : ((raw M P hk three).adj) a a=false:=
  Bool.eq_false_iff.mpr (fun h=>((physical_edges M P hk three hm hb whole a a).mp h).1 rfl)

private theorem edges (p : Rim) (member : long p∈((raw M P hk three).chords)) :
    ((raw M P hk three).adj) (.inl p) (.inl (p+3))=true ∧ ((raw M P hk three).adj) (.inl p) (.inl (p+1))=true ∧
    ((raw M P hk three).adj) (.inl (p+1)) (.inl (p+2))=true ∧ ((raw M P hk three).adj) (.inl (p+2)) (.inl (p+3))=true := by
  obtain ⟨a,b,c,d,e,_⟩:=local_rules p
  simp [TenGraph.Graph.adj,rimEdge,a,b,c,d,e,member]

include hm hb whole in
/-- A three-step chord has a genuine common deep neighbor. The only possible
two common shell neighbors are its two consecutive private sites, and both
together with the end sites would form a forbidden four-clique. -/
theorem deep_root (p : Rim) (hc : long p∈((raw M P hk three).chords)) :
    ∃d : Deep,((raw M P hk three).adj) (.inl p) (.inr d)=true ∧ ((raw M P hk three).adj) (.inl (p+3)) (.inr d)=true := by
  have ph:=geometry M P hk three hm hb whole
  obtain ⟨st,_,middle,_⟩:=edges M P hk three p hc
  have side:=ph.2.2 _ _ st
  change ((raw M P hk three).common) (.inl p) (.inl (p+3))=if ring p (p+3) then 1 else 2 at side
  rw [(local_rules p).2.1] at side
  let both:=(Finset.univ : Finset Vertex).filter fun j=>((raw M P hk three).adj) (.inl p) j && ((raw M P hk three).adj) (.inl (p+3)) j
  have two:both.card=2:=side
  obtain ⟨u,v,ne,uv⟩:=Finset.card_eq_two.mp two
  have bothAt (j : Vertex) (mem : j∈both) :
      ((raw M P hk three).adj) (.inl p) j=true ∧ ((raw M P hk three).adj) (.inl (p+3)) j=true:=Bool.and_eq_true_iff.mp (Finset.mem_filter.mp mem).2
  have a:=bothAt u (uv.symm ▸ Finset.mem_insert_self _ _)
  have b:=bothAt v (uv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  cases u with
  | inr d=>exact ⟨d,a⟩
  | inl i=>
    cases v with
    | inr d=>exact ⟨d,b⟩
    | inl j=>
      have opts (s : Rim) (h : ((raw M P hk three).adj) (.inl p) (.inl s)=true ∧ ((raw M P hk three).adj) (.inl (p+3)) (.inl s)=true) :
          s=p+1 ∨ s=p+2:=(local_rules p).2.2.2.2.2.1 s (possible_of h.1) (possible_of h.2)
      have adj : ((raw M P hk three).adj) (.inl i) (.inl j)=true:=by
        rcases opts i a with rfl|rfl <;> rcases opts j b with rfl|rfl
        · exact (ne rfl).elim
        · exact middle
        · rw [symm M P hk three hm hb whole];exact middle
        · exact (ne rfl).elim
      exact Bool.noConfusion ((forbids_four M P hk three hm hb whole _ _ _ _ st a.1 b.1 a.2 b.2).symm.trans adj)

include hm hb whole in
theorem cap (p : Rim) (hc : long p∈((raw M P hk three).chords)) :
    Nonempty (B18.Caps.Quad.B18Actual.QuadCut.RealCap M P hk whole p) ∧ p∈B18.Caps.B18Actual.CapCombinatorics.doubleStarts (active G) := by
  obtain ⟨d,a,b⟩:=deep_root M P hk three hm hb whole p hc
  have ph:=physical_edges M P hk three hm hb whole
  have st:=(ph _ _).mp (edges M P hk three p hc).1
  have ps:=(ph _ _).mp a
  have ts:=(ph _ _).mp b
  obtain ⟨F,eq⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points st ts ps.symm
  have dz:=low_mem M three d
  have notZ (i : Rim) : S i∉deepSites M.diagram.center:=fun h=>(Finset.mem_sdiff.mp h).2 (shell_mem M P hk i)
  have inside : F∈layer D (Q D) 3:=by
    apply (core_iff D F).mpr
    rw [eq]
    exact Finset.insert_subset_iff.mpr ⟨owned M P hk three (.inl p),Finset.insert_subset_iff.mpr
      ⟨owned M P hk three (.inl (p+3)),Finset.singleton_subset_iff.mpr (owned M P hk three (.inr d))⟩⟩
  have one : F.val∩deepSites M.diagram.center={deep M three d}:=by
    rw [eq];ext v
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨e|e|e,h⟩
      · rw [e] at h; exact (notZ p h).elim
      · rw [e] at h; exact (notZ (p+3) h).elim
      · exact e
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),dz⟩
  let f : ↥(B18.K10.B18Actual.TenDss.dss M):=⟨F,Finset.mem_filter.mpr ⟨inside,by rw [one,Finset.card_singleton]⟩⟩
  have mix:=Classification.ShortCaps.mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)
  have cut:=B18.Caps.Quad.B18Actual.QuadCut.real_cap_of_root M P hk whole (Or.inl rfl) hm (Or.inl hb) mix p f
    (eq.symm ▸ Finset.mem_insert_self _ _) (eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) st
  have off:=(local_rules p).2.2.2.2.2.2.2.2
  have hpriv (j : Rim) (h : ∀d : Deep,restricted (long p) j (.inr d)=true) : j∉active G:=by
    intro hit;obtain ⟨e,ae⟩:=(membership _ _).mp hit
    rw [separates M P hk three hm hb whole hc j (.inr e) (h e)] at ae
    contradiction
  exact ⟨cut,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(membership _ _).mpr ⟨d,a⟩,
    hpriv _ (fun e=>(off e).1),hpriv _ (fun e=>(off e).2),(membership _ _).mpr ⟨d,b⟩⟩⟩

include hm hb whole in
theorem private_degree (p : Rim) (hc : long p∈((raw M P hk three).chords)) :
    ((raw M P hk three).inner) (.inl (p+1))+((raw M P hk three).inner) (.inl (p+2))≤5:=by
  let l:=((raw M P hk three).adj) (.inl (p+1)) (.inl (p+3))
  let r:=((raw M P hk three).adj) (.inl p) (.inl (p+2))
  obtain ⟨base,e01,e12,e23⟩:=edges M P hk three p hc
  have one : ¬(l=true ∧ r=true):=by
    rintro ⟨hl,hr⟩
    have h:=forbids_four M P hk three hm hb whole _ _ _ _ e01 hr base e12 hl
    exact Bool.noConfusion (h.symm.trans e23)
  have short:=separates M P hk three hm hb whole hc
  have valid (j : Rim) (u : Vertex) (joined : ((raw M P hk three).adj) (.inl j) u=true) :
      restricted (long p) j u=false:=by
    apply Bool.eq_false_iff.mpr;intro h
    exact Bool.noConfusion ((short j u h).symm.trans joined)
  have firstSet:(Finset.univ.filter fun v=>((raw M P hk three).adj) (.inl (p+1)) v=true)⊆firstChoices p l:=by
    intro v hv
    have e:=(Finset.mem_filter.mp hv).2
    obtain h|h|h|h:=(local_rules p).2.2.2.2.2.2.1 v (valid _ _ e)
    · subst v;cases l <;> simp [firstChoices]
    · subst v;rw [irreflexive M P hk three hm hb whole] at e;contradiction
    · subst v;cases l <;> simp [firstChoices]
    · subst v;change l=true at e;simp [firstChoices,e]
  have secondSet:(Finset.univ.filter fun v=>((raw M P hk three).adj) (.inl (p+2)) v=true)⊆secondChoices p r:=by
    intro v hv
    have e:=(Finset.mem_filter.mp hv).2
    obtain h|h|h|h:=(local_rules p).2.2.2.2.2.2.2.1 v (valid _ _ e)
    · subst v;rw [symm M P hk three hm hb whole] at e
      change r=true at e;simp [secondChoices,e]
    · subst v;cases r <;> simp [secondChoices]
    · subst v;rw [irreflexive M P hk three hm hb whole] at e;contradiction
    · subst v;cases r <;> simp [secondChoices]
  exact (Nat.add_le_add (Finset.card_le_card firstSet) (Finset.card_le_card secondSet)).trans
    (choice_counts p l r one)

end
end DiskCovering.N30.Lower.B17.Whole.Ten.TenQuadSource
