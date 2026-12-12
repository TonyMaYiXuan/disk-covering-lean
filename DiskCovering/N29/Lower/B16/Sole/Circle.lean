module

public import DiskCovering.N29.Lower.B16.WideProviders
public import DiskCovering.N29.Lower.B17.DeepDegree
public import DiskCovering.N29.Lower.B17.K11.Supply
public import DiskCovering.N29.Lower.B16.Block

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch cover_radius_pos diskEdges onBlock ownerShell positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vadd vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Geometry.Rod.TwoLayerBoundaryCount (length_le_radius_of_sqDist_le)
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

structure Circle (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) : Prop where
  full : Q=Finset.univ \ positiveOwners d
  sole : Q \ shell Q (positiveOwners d) D.labels.1={x}
  marked : neighbors D.labels.1 x⊆shell Q (positiveOwners d) D.labels.1
  star : 5≤(neighbors D.labels.1 x).card ∧
    ((onBlock D.labels.1 Q).filter (fun f => x∈f)).card=(neighbors D.labels.1 x).card ∧
    ∑ f∈(onBlock D.labels.1 Q).filter (fun f => x∈f),DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x=2*Real.pi
  inside : length (unitCenter d r x)≤5-(q:ℝ)
  shellFar : ∀ i∈shell Q (positiveOwners d) D.labels.1,(q:ℝ)-3≤length (unitCenter d r i)
  ownerFar : ∀ i∈positiveOwners d,(q:ℝ)-1≤length (unitCenter d r i)
  cover : ∀ u,sqNorm u=1 → ∃ i∈neighbors D.labels.1 x,sqDist (vadd (unitCenter d r x) u) (unitCenter d r i)≤1

theorem original (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (window : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    {P : ShellPatch (positiveOwners d) Q D.labels.1} (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (size : P.size=12) (lt : P.size<Q.card) (full : Q=Finset.univ \ positiveOwners d) :
    ∃ x,Circle D Q x := by
  let S:=shell Q (positiveOwners d) D.labels.1
  have sizeQ:=B.size
  have sub : S⊆Q:=Finset.filter_subset _ _
  have card:=Finset.card_sdiff_add_card_eq_card sub
  have sizeS : S.card=P.size:=P.size_eq.symm
  obtain ⟨x,sole⟩:=Finset.card_eq_one.mp (show (Q \ S).card=1 by omega)
  have xm : x∈Q \ S:=sole.symm ▸ Finset.mem_singleton_self x
  have hx:=Finset.mem_sdiff.mp xm
  have no:=Finset.disjoint_left.mp A.nonowners hx.1
  have rest (i : Fin n) (ne : i≠x) (nonowner : i∉positiveOwners d) : i∈S := by
    by_contra away
    have iq : i∈Q:=full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,nonowner⟩
    exact ne (Finset.mem_singleton.mp (sole ▸ Finset.mem_sdiff.mpr ⟨iq,away⟩))
  have marked : neighbors D.labels.1 x⊆S := by
    intro i edge
    exact rest i (fun e => not_self _ x (e ▸ edge)) (fun ho =>
      hx.2 (Finset.mem_filter.mpr ⟨hx.1,i,ho,mem_neighbors.mp edge⟩))
  have hr:=cover_radius_pos M.covering
  have target:=scaled_target hr cap
  have one:=original_one_deep M.covering cap (j:=x) (fun i ne => by
    by_cases own : i∈positiveOwners d
    · exact Or.inl (window.positive_touch own)
    · exact Or.inr (shell_lower D M.covering window (rest i ne own)))
  refine ⟨x,full,sole,marked,⟨B17.Classification.SeventeenDeepDegree.single (D:=D) M window cap one,(B.star x xm).2⟩,(one.unit_eccentricity hr).trans (by linarith only [target]),?_,?_,?_⟩
  · intro i hi
    have h:=shell_lower D M.covering window hi
    rw [unitCenter,length_vsmul_nonneg _ _ (by positivity),one_div_mul_eq_div]
    apply le_trans (show (q:ℝ)-3≤1/r-3 by linarith)
    apply (le_div_iff₀ hr).mpr
    rw [sub_mul,div_mul_cancel₀ _ hr.ne']
    simpa only [one_mul] using h
  · intro i hi
    exact (show (q:ℝ)-1≤1/r-1 by linarith).trans (unit_outer_min hr (window.positive_touch hi))
  · intro u hu
    obtain ⟨i,edge,near⟩:=neighbor_circle D hr no hu
    have back : vsmul r (vadd (unitCenter d r x) u)=vadd (d x) (vsmul r u) := by
      ext <;> dsimp [unitCenter,vadd,vsmul] <;> field_simp [hr.ne']
    refine ⟨i,edge,?_⟩
    rw [unit_dist _ hr,back,div_le_iff₀ (sq_pos_of_pos hr),one_mul]
    exact near

variable [NeZero m] {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}
def label (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (j : Fin m) := v (W.perm j)
def provider (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i : O) := ownerAt D hb (W.start+i)

theorem inner_cover {x : Fin n} (C : Circle D Q x) (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (u : Point) (norm : sqNorm u=1) :
    ∃ j,label W j∈neighbors D.labels.1 x ∧ sqDist (vadd (unitCenter d r x) u) (unitCenter d r (label W j))≤1 := by
  obtain ⟨i,edge,near⟩:=C.cover u norm
  have mem := C.marked edge
  change i ∈ ownerShell Q (positiveOwners d) (diskEdges D.labels.1) at mem
  rw [←A.labels.2.1] at mem
  obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp mem
  exact ⟨W.perm.symm s,by simpa only [label,Equiv.apply_symm_apply] using edge,
    by simpa only [label,Equiv.apply_symm_apply] using near⟩

theorem same_provider (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hr : 0<r) (j : Fin m) :
    length (vsub (unitCenter d r (label W j)) (unitCenter d r (provider W (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j))))≤2 := by
  have edge:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.owner_edge W.drawing hr.le j (W.g j) le_rfl
  rw [W.outer,W.inner] at edge
  have scale (a b : Point) : vsub (vsmul (1/r) a) (vsmul (1/r) b)=vsmul (1/r) (vsub a b) := by
    ext <;> dsimp [vsub,vsmul] <;> ring
  rw [unitCenter,unitCenter,scale,length_vsmul_nonneg _ _ (by positivity),one_div_mul_eq_div,div_le_iff₀ hr,
      length_vsub_swap]
  exact edge

theorem radius_three (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hr : 0<r) (j : Fin m) (p : Point)
    (hits : sqDist p (unitCenter d r (label W j))≤1) :
    sqDist p (unitCenter d r (provider W (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j)))≤9 := by
  let a:=unitCenter d r (label W j)
  let b:=unitCenter d r (provider W (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j))
  have ap : length (vsub p a)≤1 := length_le_radius_of_sqDist_le (by norm_num) (by simpa only [one_pow] using hits)
  have ab : length (vsub a b)≤2:=same_provider W hr j
  have pb : length (vsub p b)≤3:=by linarith only [length_vsub_triangle p a b,ap,ab]
  have sq:=pow_le_pow_left₀ (length_nonneg _) pb 2
  rw [length_sq] at sq
  norm_num at sq
  exact sq

end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole
