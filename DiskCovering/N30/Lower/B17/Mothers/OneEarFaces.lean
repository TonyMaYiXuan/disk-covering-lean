module

public import DiskCovering.N30.Lower.B18.TwoEarsEndpointLedger

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Mothers.OneEar
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length_nonneg)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B18.TwoEars Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

structure Cut (span : MixedSpan D) where
  x : Subscribers D
  i : Fin D.B
  link : Ear D x.val i
  original : layer D (Q D) 0={face D i}
  edges : (lists D span x).edges={i,N D i}

theorem exists_cut (span : MixedSpan D) (root : InteriorVertex D.center) (one : ears D=1) : Nonempty (Cut D span):=by
  obtain ⟨e,single⟩:=Finset.card_eq_one.mp one
  have mem : e∈layer D (Q D) 0:=single.symm ▸ Finset.mem_singleton_self _
  rw [←all_ears D span root] at mem
  obtain ⟨x,_,hx⟩:=Finset.mem_biUnion.mp mem
  rcases (lists D span x).shape with ⟨_,_,_,h⟩|⟨i,ch,edges,h⟩
  · rw [h] at hx;exact (Finset.notMem_empty _ hx).elim
  · rw [h,Finset.mem_singleton] at hx
    exact ⟨⟨x,i,ch,hx ▸ single,edges⟩⟩

abbrev slots (i : Fin D.B) : Finset (Fin D.B):={i,N D i}

theorem source {span : MixedSpan D} (A : Cut D span) (f : Subscribers D) (other : f≠A.x) :
    ∃j : Fin D.B,face D j=f.val ∧ j∉slots D A.i:=by
  rcases (lists D span f).shape with ⟨j,h,edges,_⟩|⟨j,link,_,ears⟩
  · have dis:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span other
    rw [edges,A.edges] at dis
    exact ⟨j,h,fun m=>Finset.disjoint_left.mp dis (Finset.mem_singleton_self _) m⟩
  · have mem:=(Classification.B17Profile.Outer.SeventeenProfile.pure_iff D _).mp link.pure
    rw [A.original,Finset.mem_singleton] at mem
    have used : face D j∈(lists D span f).ears:=by rw [ears];simp
    have chosen : face D A.i∈(lists D span A.x).ears:=(linked_iff D span A.x _).mpr ⟨A.link.pure,A.link.linked⟩
    exact (Finset.disjoint_left.mp (Classification.B17Profile.Outer.SeventeenProfile.disjoint_ears D span other) used (mem.symm ▸ chosen)).elim

theorem ordinary_faces {span : MixedSpan D} (A : Cut D span) (p : ℝ) (hp : 0≤p) :
    (∑ f∈layer D (Q D) 1,dueAt D p f)≤dueAt D p A.x.val+
      ∑ j∈Finset.univ\slots D A.i,chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D j):=by
  let S:=(Finset.univ : Finset (Subscribers D))\{A.x}
  let E:=(Finset.univ : Finset (Fin D.B))\slots D A.i
  let C:=fun j=>chordCapacity p (Classification.B17Profile.Switch.SeventeenProfile.chord D j)
  have lift (f : ↑S):=source D A f.val (fun eq=>(Finset.mem_sdiff.mp f.property).2 (Finset.mem_singleton.mpr eq))
  let j:=fun f : ↑S=>(lift f).choose
  have hit (f : ↑S) : face D (j f)=f.val.val ∧ j f∉slots D A.i:=(lift f).choose_spec
  have inj : Function.Injective j:=fun x y eq=>Subtype.ext (Subtype.ext ((hit x).1.symm.trans ((congrArg (face D) eq).trans (hit y).1)))
  have same (f : ↑S) : dueAt D p f.val.val=C (j f):=by
    obtain ⟨a,b,ne⟩:=boundary_labels D (j f)
    rw [(hit f).1] at a b
    exact congrArg (chordCapacity p) (chord_of_pair D (Finset.mem_filter.mp f.val.property).2 ne a b (out D _) (out D _) upperRadius)
  have subset : Finset.univ.image j⊆E:=by
    intro i hi;obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(hit f).2⟩
  have pos (i : Fin D.B) : 0≤C i:=by
    let d:=Classification.B17Profile.Switch.SeventeenProfile.chord D i
    have h : 0≤d:=div_nonneg (length_nonneg _) (by norm_num [upperRadius,upperRadiusQ])
    exact (add_nonneg (mul_nonneg h (by positivity : 0≤1+Real.sqrt (1-d^2))) (mul_nonneg hp (Real.arcsin_nonneg.mpr h))).trans (le_max_left _ _)
  have bill:=Finset.sum_le_sum_of_subset_of_nonneg (f:=C) subset (fun i _ _=>pos i)
  rw [Finset.sum_image inj.injOn] at bill
  have left : (∑ f∈S,dueAt D p f.val)≤∑i∈E,C i:=by
    rw [Finset.sum_subtype S (fun _=>Iff.rfl) (fun f=>dueAt D p f.val)]
    simpa only [same] using bill
  have all:=Finset.sum_sdiff (Finset.subset_univ ({A.x}:Finset (Subscribers D))) (f:=fun f=>dueAt D p f.val)
  change (∑ f∈S,dueAt D p f.val)+_=_ at all
  rw [Finset.sum_singleton,←Finset.sum_subtype (layer D (Q D) 1) (fun _=>Iff.rfl) (dueAt D p)] at all
  linarith only [left,all]

end
end DiskCovering.N30.Lower.B17.Mothers.OneEar
