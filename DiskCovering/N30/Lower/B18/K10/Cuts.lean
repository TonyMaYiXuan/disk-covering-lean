module

public import DiskCovering.N30.Lower.B17.Cuts.CutPrices
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Topology
public import DiskCovering.N30.Lower.B18.K10.Ports
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.N30.Lower.B18.K10.Ports

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling B17.Cuts.CutGeometry
open scoped BigOperators

section Cycle
variable {n : ℕ} [NeZero n]

def middle (k : Fin n) := Finset.univ.filter fun j : Fin n => 0<j.val ∧ j.val<k.val
def after (k : Fin n) := Finset.univ.filter fun j : Fin n => k.val<j.val

def closedAt (k : Fin n) (S : Finset (Fin n)) : Prop := 0∉S ∧ k∉S ∧
  ∀j : Fin n, j≠0 → j≠k → j+1≠0 → j+1≠k → (j∈S ↔ j+1∈S)
instance (k : Fin n) (S : Finset (Fin n)) : Decidable (closedAt k S) :=
  decidable_of_iff
    (0 ∉ S ∧ k ∉ S ∧
      ((Finset.univ : Finset (Fin n)).checkAll fun j =>
        decide (j ≠ 0 → j ≠ k → j + 1 ≠ 0 → j + 1 ≠ k → decide (j ∈ S) = decide (j + 1 ∈ S))) = true)
    (by simp [closedAt, Finset.checkAll_eq_true, decide_eq_decide, or_iff_not_imp_left])

def ProperChord (k : Fin n) := k≠0 ∧ k≠1 ∧ k≠ -1
instance (k : Fin n) : Decidable (ProperChord k) := by unfold ProperChord; infer_instance

def ShortSide (k : Fin n) (S : Finset (Fin n)) :=
  ((k=2 ∨ k=3) ∧ S=middle k) ∨ ((k= -2 ∨ k= -3) ∧ S=after k)
instance (k : Fin n) (S : Finset (Fin n)) : Decidable (ShortSide k S) := by unfold ShortSide; infer_instance

private def smallSets (n : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard 1 ∪ Finset.univ.powersetCard 2

private theorem cycle_test_aux :
    (∀ k : Fin 10, ((smallSets 10).checkAll fun T => decide (ProperChord k → closedAt k T → ShortSide k T)) = true) ∧
    (∀ k : Fin 11, ((smallSets 11).checkAll fun T => decide (ProperChord k → closedAt k T → ShortSide k T)) = true) ∧
    (∀ k : Fin 12, ((smallSets 12).checkAll fun T => decide (ProperChord k → closedAt k T → ShortSide k T)) = true) := by
  refine ⟨by native_decide, by native_decide, by native_decide⟩

private theorem cycle_test (sizes : n=10 ∨ n=11 ∨ n=12) : ∀ k : Fin n,
    (smallSets n).checkAll (fun T => decide (ProperChord k → closedAt k T → ShortSide k T)) = true := by
  rcases sizes with rfl|rfl|rfl
  · convert cycle_test_aux.1
  · convert cycle_test_aux.2.1
  · convert cycle_test_aux.2.2

private theorem short_component (sizes : n=10 ∨ n=11 ∨ n=12) (k : Fin n) (p : ProperChord k)
    (S : Finset (Fin n)) (pos : S.Nonempty) (bound : S.card≤2) (h : closedAt k S) : ShortSide k S := by
  have count := Finset.card_pos.mpr pos
  have oneOrTwo : S.card=1 ∨ S.card=2 := by omega
  have mem : S∈smallSets n := Finset.mem_union.mpr (oneOrTwo.imp
    (fun one => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,one⟩)
    (fun two => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,two⟩))
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp (cycle_test sizes k) S mem) p h

private theorem nonconsecutive_aux :
    (∀ k : Fin 10, ProperChord k → ∀t : Fin 10,({0,k}:Finset (Fin 10))≠{t,t+1}) ∧
    (∀ k : Fin 11, ProperChord k → ∀t : Fin 11,({0,k}:Finset (Fin 11))≠{t,t+1}) ∧
    (∀ k : Fin 12, ProperChord k → ∀t : Fin 12,({0,k}:Finset (Fin 12))≠{t,t+1}) := by
  refine ⟨by native_decide, by native_decide, by native_decide⟩

private theorem nonconsecutive (sizes : n=10 ∨ n=11 ∨ n=12) :
    ∀ k : Fin n, ProperChord k → ∀t : Fin n,({0,k}:Finset (Fin n))≠{t,t+1} := by
  rcases sizes with rfl|rfl|rfl
  · convert nonconsecutive_aux.1
  · convert nonconsecutive_aux.2.1
  · convert nonconsecutive_aux.2.2

end Cycle

noncomputable section
open scoped Classical
variable {m : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover m R}

theorem neighbor_inside (W : ShellSide D) {x y : Fin D.m}
    (hx : x∈Classification.ThreeEdge.insideSites D W.C) (iy : y∈Q D) (off : y∉W.base.val)
    (edge : VoronoiAdjacent D.center x y) : y∈Classification.ThreeEdge.insideSites D W.C:=by
  have ix:=(Finset.mem_filter.mp hx).1
  obtain ⟨f,xf,yf⟩:=neighbor_has_face D.normalizedCover (mem_interiorSites.mp ix) (mem_neighbors.mpr edge)
  have avoid : y≠W.C.p ∧ y≠W.C.s:=by
    change y∉({W.C.s,W.C.p}:Finset _) at off;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at off;exact off.symm
  exact Finset.mem_filter.mpr ⟨iy,avoid.1,avoid.2,f,inside_star D W.C hx f xf,yf⟩

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable {n : ℕ} [NeZero n] (hk : P.size=n) (i : Fin n)
abbrev site (j : Fin n) := P.vertex (j.cast hk.symm)
omit [NeZero n] in
theorem site_mem (j : Fin n) : site M P hk j∈shellSites M.diagram.center:=(Finset.mem_inter.mp (P.vertex_mem _)).2
abbrev vertex (j : Fin n) := site M P hk (i+j)

omit [NeZero n] in
theorem vertex_inj : Function.Injective (vertex M P hk i):=fun _ _ h=>add_left_cancel (Fin.ext (congrArg (Fin.val : Fin P.size → ℕ) (P.vertex.injective h)))
theorem vertex_step_all (sz : n=10 ∨ n=11 ∨ n=12) (j : Fin n) : P.vertex (finRotate P.size ((i+j).cast hk.symm))=vertex M P hk i (j+1):=by
  apply congrArg P.vertex
  change finRotate P.size ((i+j).cast hk.symm)=((i+(j+1)).cast hk.symm)
  rw [←add_assoc]
  apply Fin.ext
  rcases sz with rfl|rfl|rfl <;> simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_add,Fin.val_one,hk]

theorem chord_not_rim_all (sz : n=10 ∨ n=11 ∨ n=12) (k : Fin n) (proper : ProperChord k)
    (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) (t : Fin P.size) :
    (edgeOfAdjacent edge).val≠{P.vertex t,P.vertex (finRotate P.size t)}:=by
  let v:=vertex M P hk i
  have ne:=vertex_inj M P hk i
  let j:=t.cast hk-i
  have h : (i+j).cast hk.symm=t:=by
    have cancel : i+j=t.cast hk:=by dsimp only [j];abel
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) cancel)
  have v0 : P.vertex t=v j:=congrArg P.vertex h.symm
  have v1 : P.vertex (finRotate P.size t)=v (j+1):=by rw [←h];exact vertex_step_all M P hk i sz j
  intro eq
  apply nonconsecutive sz k proper j
  apply Finset.image_injective ne
  change {v 0,v k}={P.vertex t,P.vertex (finRotate P.size t)} at eq
  rw [v0,v1] at eq
  simpa only [Finset.image_insert,Finset.image_singleton] using eq

/-- Extract the actual short side of a specified two- or three-step chord.
Every possible exterior face at its base would make it an original rim edge. -/
theorem cut_all (sz : n=10 ∨ n=11 ∨ n=12) (whole : originalBlock M.root=Q M.diagram) (upper : M.diagram.B≤18) (cap : ShortCapacity M.diagram)
    (k : Fin n) (proper : ProperChord k) (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) :
    ∃ W : ShellSide M.diagram,W.base=edgeOfAdjacent edge ∧
      ∀t : Fin P.size, W.base.val≠{P.vertex t,P.vertex (finRotate P.size t)}:=by
  let D:=M.diagram;let v:=vertex M P hk i
  let e:=edgeOfAdjacent edge
  have ne:=vertex_inj M P hk i
  have core (t : Fin n) : v t∈Q D:=(Finset.mem_filter.mp (site_mem M P hk (i+t))).1
  have notRim:=chord_not_rim_all M P hk i sz k proper edge
  let F:=Finset.univ.filter fun f : D.Face=>v 0∈f.val ∧ v k∈f.val
  have cnt : F.card=2:=interior_pair_faces_card D.normalizedCover (mem_interiorSites.mp (core 0)) edge
  obtain ⟨f,g,fg,fs⟩:=Finset.card_eq_two.mp cnt
  have touches {f : D.Face} (hf : f∈F) : touch f e:=by
    obtain ⟨l,r⟩:=(Finset.mem_filter.mp hf).2
    exact Finset.insert_subset_iff.mpr ⟨l,Finset.singleton_subset_iff.mpr r⟩
  have tf : touch f e:=touches (by rw [fs];simp)
  have tg : touch g e:=touches (by rw [fs];simp)
  have inQ {a : D.Face} (t : touch a e) : a.val⊆Q D:=by
    by_contra no
    obtain ⟨j,eq⟩:=exposed M P whole e (Finset.insert_subset_iff.mpr ⟨core 0,Finset.singleton_subset_iff.mpr (core k)⟩) a t no
    exact notRim j eq
  obtain ⟨W,b⟩:=B17.Cuts.CutGeometry.shell_side D upper cap (D.rho_lt.trans radius_lt_upperRadius)
    (site_mem M P hk _) (site_mem M P hk _) edge fg (inQ tf) (inQ tg) tf tg
  exact ⟨W,b,fun t=>b.symm ▸ notRim t⟩

variable (sz : n=10 ∨ n=11 ∨ n=12)

include sz in
theorem sector_of_all (whole : originalBlock M.root=Q M.diagram)
    (k : Fin n) (proper : ProperChord k) (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k))
    (W : ShellSide M.diagram) (base : W.base=edgeOfAdjacent edge) :
    ShortSide k (Finset.univ.filter fun j => vertex M P hk i j∈Classification.ThreeEdge.insideSites M.diagram W.C):=by
  let D:=M.diagram;let v:=vertex M P hk i
  have offRim (t : Fin P.size) : W.base.val≠{P.vertex t,P.vertex (finRotate P.size t)}:=by
    rw [base];exact chord_not_rim_all M P hk i sz k proper edge t
  let S:=Finset.univ.filter fun j=>v j∈Classification.ThreeEdge.insideSites D W.C
  have mem (j : Fin n) : j∈S ↔ v j∈Classification.ThreeEdge.insideSites D W.C:=by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
  have ne:=vertex_inj M P hk i
  have hcount : S.card≤2:=by
    have sub : S.image v⊆Classification.ThreeEdge.insideSites D W.C:=by
      intro x hx;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx;exact (mem j).mp hj
    have h:=Finset.card_le_card sub;rw [Finset.card_image_of_injective _ ne] at h;exact h.trans W.small
  obtain ⟨t,vt⟩:=hits_rim M P whole W.C offRim
  let j:=t.cast hk-i
  have h : (i+j).cast hk.symm=t:=by
    have eq : i+j=t.cast hk:=by dsimp only [j];abel
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) eq)
  have nz : S.Nonempty:=⟨j,(mem j).mpr (show v j∈Classification.ThreeEdge.insideSites D W.C by change P.vertex ((i+j).cast hk.symm)∈_;rwa [h])⟩
  have flags (u : Fin n) : v u∈W.base.val ↔ u=0 ∨ u=k:=by
    rw [base];change vertex M P hk i u∈({vertex M P hk i 0,vertex M P hk i k}:Finset _) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton,ne.eq_iff]
  have ends (u : Fin n) (hu : u=0 ∨ u=k) : u∉S:=by
    intro hit
    obtain ⟨_,p,s,_⟩:=Finset.mem_filter.mp ((mem _).mp hit)
    have inside:=(flags u).mpr hu
    change v u∈({W.C.s,W.C.p}:Finset _) at inside
    exact (Finset.mem_insert.mp inside).elim s (fun e=>p (Finset.mem_singleton.mp e))
  have link (a : Fin n) : VoronoiAdjacent D.center (v a) (v (a+1)):=by
    let j:=(i+a).cast hk.symm
    have memF:=Classification.B16Profile.SixteenProfile.Shell.rim_inside M P j
    dsimp only [v]
    rw [←vertex_step_all M P hk i sz a]
    exact Classification.ShortCaps.original_pair D (P.consecutive_ne D.normalizedCover j) memF.1 memF.2
  have grow {a b : Fin n} (atA : a∈S) (no : ¬(b=0 ∨ b=k)) (adj : VoronoiAdjacent D.center (v a) (v b)) : b∈S:=
    (mem _).mpr (neighbor_inside W ((mem _).mp atA) (Finset.mem_filter.mp (site_mem M P hk (i+b))).1
      (fun h=>no ((flags b).mp h)) adj)
  have c : closedAt k S:=by
    refine ⟨ends _ (Or.inl rfl),ends _ (Or.inr rfl),?_⟩
    intro a a0 ak b0 bk
    exact ⟨fun ha=>grow ha (not_or.mpr ⟨b0,bk⟩) (link a),fun hb=>grow hb (not_or.mpr ⟨a0,ak⟩) (link a).symm⟩
  exact short_component sz k proper S nz hcount c

include sz in
/-- Any proper chord on the actual ten- or eleven-shell cycle skips exactly one or two
shell vertices on its unique short side. None of the skipped vertices can meet a deep site. -/
theorem actual_chord_all (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (span : Classification.ShortCaps.MixedSpan M.diagram) (whole : originalBlock M.root=Q M.diagram)
    (k : Fin n) (proper : ProperChord k)
    (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) :
    ∃ W : ShellSide M.diagram, W.base=edgeOfAdjacent edge ∧
      ShortSide k (Finset.univ.filter fun j => vertex M P hk i j∈Classification.ThreeEdge.insideSites M.diagram W.C) ∧
      ∀ j : Fin n, vertex M P hk i j∈Classification.ThreeEdge.insideSites M.diagram W.C →
      ∀ x∈deepSites M.diagram.center, ¬VoronoiAdjacent M.diagram.center (vertex M P hk i j) x := by
  have cap : ShortCapacity M.diagram := B17.Cuts.CutPrices.full M hm.le hb span
  have upper : M.diagram.B≤18 := by rcases hb with h|h <;> omega
  obtain ⟨W,base,_⟩:=cut_all M P hk i sz whole upper cap k proper edge
  refine ⟨W,base,sector_of_all M P hk i sz whole k proper edge W base,?_⟩
  intro j inside x dx rod
  have off : x∉W.base.val:=by
    rw [base]; change x∉({vertex M P hk i 0,vertex M P hk i k}:Finset _)
    have ns := (Finset.mem_sdiff.mp dx).2
    intro mem
    rcases Finset.mem_insert.mp mem with e|e
    · exact ns (e.symm ▸ site_mem M P hk (i+0))
    · exact ns ((Finset.mem_singleton.mp e).symm ▸ site_mem M P hk (i+k))
  exact Finset.disjoint_left.mp W.empty_deep
    (neighbor_inside W inside (Finset.mem_sdiff.mp dx).1 off rod) dx

theorem vertex_step (sz : n=10 ∨ n=11) (j : Fin n) : P.vertex (finRotate P.size ((i+j).cast hk.symm))=vertex M P hk i (j+1):= vertex_step_all M P hk i (sz.imp_right Or.inl) j

theorem chord_not_rim (sz : n=10 ∨ n=11) (k : Fin n) (proper : ProperChord k)
    (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) (t : Fin P.size) :
    (edgeOfAdjacent edge).val≠{P.vertex t,P.vertex (finRotate P.size t)}:= chord_not_rim_all M P hk i (sz.imp_right Or.inl) k proper edge t

theorem cut (sz : n=10 ∨ n=11) (whole : originalBlock M.root=Q M.diagram) (upper : M.diagram.B≤18) (cap : ShortCapacity M.diagram)
    (k : Fin n) (proper : ProperChord k) (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) :
    ∃ W : ShellSide M.diagram,W.base=edgeOfAdjacent edge ∧
      ∀t : Fin P.size, W.base.val≠{P.vertex t,P.vertex (finRotate P.size t)}:= cut_all M P hk i (sz.imp_right Or.inl) whole upper cap k proper edge

theorem sector_of (sz : n=10 ∨ n=11) (whole : originalBlock M.root=Q M.diagram)
    (k : Fin n) (proper : ProperChord k) (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k))
    (W : ShellSide M.diagram) (base : W.base=edgeOfAdjacent edge) :
    ShortSide k (Finset.univ.filter fun j => vertex M P hk i j∈Classification.ThreeEdge.insideSites M.diagram W.C):= sector_of_all M P hk i (sz.imp_right Or.inl) whole k proper edge W base

theorem actual_chord (sz : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (span : Classification.ShortCaps.MixedSpan M.diagram) (whole : originalBlock M.root=Q M.diagram)
    (k : Fin n) (proper : ProperChord k)
    (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) :
    ∃ W : ShellSide M.diagram, W.base=edgeOfAdjacent edge ∧
      ShortSide k (Finset.univ.filter fun j => vertex M P hk i j∈Classification.ThreeEdge.insideSites M.diagram W.C) ∧
      ∀ j : Fin n, vertex M P hk i j∈Classification.ThreeEdge.insideSites M.diagram W.C →
      ∀ x∈deepSites M.diagram.center, ¬VoronoiAdjacent M.diagram.center (vertex M P hk i j) x := actual_chord_all M P hk i (sz.imp_right Or.inl) hm hb span whole k proper edge

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts
