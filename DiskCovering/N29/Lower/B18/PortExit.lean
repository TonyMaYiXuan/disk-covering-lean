module

public import DiskCovering.N29.Lower.B18.PortPrice
meta import DiskCovering.N29.Lower.B18.PortPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim cover_radius_pos onBlock positiveOwners positive_owner_at_boundary positive_subset_touch)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell shell_lower)
open Geometry.Basic (length length_sq sqNorm sqNorm_scale unitDisk_iff vsmul)
open Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

theorem owner_range {n : ℕ} {d : Fin n→Point} {r : ℝ}
    (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (i : Fin n) (hi : i∈positiveOwners d) :
    (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d i) ∧ radial (d i)≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) := by
  have hr := cover_radius_pos L.covering
  have qr : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)*r≤1 := ((lt_div_iff₀ hr).mp (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.scaled_target hr hu)).le
  have qp : 0≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q]
  have lo := DiskCovering.N29.Lower.Classification.NineDisk.far hr.le i (positive_subset_touch L hi)
  have up : length (d i)≤1 := by nlinarith [length_sq (d i),(unitDisk_iff _).mp (L.inside i)]
  unfold radial
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left lo qp,qr]
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left up qp

theorem group_demand {n : ℕ} {d : Fin n→Point} {r : ℝ}
    (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    (G : Finset (Fin n)) (sub : G⊆positiveOwners d) :
    Real.pi-((18-G.card:ℕ):ℝ)*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i∈G,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d i)) := by
  let O := positiveOwners d
  let mass (i : Fin n) := beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d i))
  let q : ℝ := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q
  have hr := cover_radius_pos L.covering
  have qp : 0<q := by norm_num [q,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q]
  have qr : q*r≤1 := ((lt_div_iff₀ hr).mp (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.scaled_target hr hu)).le
  let Z := fun i : ↥O => vsmul q (d i.val)
  have len (i : ↥O) : length (Z i)=radial (d i.val) := length_vsmul_nonneg _ _ qp.le
  have pos (i : ↥O) : 0<length (Z i) := by
    rw [len]
    have h := (owner_range L hu i.val i.property).1
    norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q] at h; linarith
  have cover (p : Point) (hp : sqNorm p=q^2) : ∃ i : ↥O,sqDist p (Z i)≤(1:ℝ)^2 := by
    let y := vsmul (1/q) p
    have hy : sqNorm y=1 := by dsimp [y]; rw [sqNorm_scale,hp]; field_simp [qp.ne']
    obtain ⟨i,hi,near⟩ := positive_owner_at_boundary L ⟨y,hy⟩
    have dist := cell_distance_le L.covering (i:=i) (p:=y) ⟨(unitDisk_iff _).mpr hy.le,near⟩
    have back : vsmul q y=p := by ext <;> dsimp [y,vsmul] <;> field_simp [qp.ne']
    refine ⟨⟨i,hi⟩,?_⟩
    change sqDist p (vsmul q (d i))≤_
    rw [←back,sqDist_vsmul]
    nlinarith only [mul_le_mul_of_nonneg_left dist (sq_nonneg q),pow_le_pow_left₀ (mul_nonneg qp.le hr.le) qr 2]
  have total := mul_le_mul_of_nonneg_right (Geometry.Circle.CircleDiskCapacity.one_le_sum_widths Z q 1 qp pos cover) Real.pi_pos.le
  have tot : Real.pi≤∑ i∈O,mass i := by
    rw [←Finset.sum_coe_sort]
    simpa only [mass,beta,q,len,one_mul,Finset.sum_mul] using total
  have rem : (O \ G).card=18-G.card := by
    have h := Finset.card_sdiff_add_card_eq_card sub
    change (O \ G).card+G.card=O.card at h
    change O.card=18 at hb
    omega
  have m i (hi : i∈O) : mass i≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ) :=
    (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.chargeTree.sound DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.checked (by simpa [Exact.Interval.Contains] using owner_range L hu i hi)).1
  have budget := Finset.sum_le_sum (s:=O \ G) (fun i hi => m i (Finset.mem_sdiff.mp hi).1)
  simp only [Finset.sum_const,rem,nsmul_eq_mul] at budget
  have decomp := Finset.sum_sdiff sub (f:=mass)
  linarith only [tot,budget,decomp]

theorem owner_demand {n : ℕ} {d : Fin n→Point} {r : ℝ}
    (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    (o : Fin 9→Fin n) (owner : ∀ i,o i∈positiveOwners d) (inj : Function.Injective o) :
    Real.pi-9*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i))) := by
  let G := Finset.univ.image o
  have sub : G⊆positiveOwners d := by
    rintro i hi; obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi; exact owner t
  have size : G.card=9 := by simp [G,Finset.card_image_of_injective _ inj]
  have result := group_demand L hu hb G sub
  rw [size,show 18-9=9 from rfl,Finset.sum_image inj.injOn] at result
  exact result

theorem owner_injective {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (distinct : ∀ i,o i≠o (finRotate 9 i)) : Function.Injective o := by
  have pos (i) : 0<length (d (v i)) := by
    have h := shell_lower D L.covering W (P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
    have small := hu.trans_lt (show (Root.cap:ℝ)<2/9 by norm_num [Root.cap]); linarith
  have one (i : Fin 9) : slot i 1=finRotate 9 i := by simpa only [slot_zero] using slot_succ i 0
  intro i j same
  rcases same_support_adjacent (D:=D) L W hu P G pos same.symm with eqn|eqn|eqn
  · exact eqn
  · rw [eqn,one] at same; exact (distinct _ same).elim
  · rw [eqn,one] at same; exact (distinct _ same.symm).elim

/-- The complete unperturbed physical exclusion for the source two-face
fan with nine distinct edge owners, at the 29/18 cutoff. -/
theorem exclude_two_fan_distinct {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (inside : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.InnerThirds D.labels.1 Q v)
    {x y : Fin n} (xy : x≠y) (pair : Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1={x,y})
    (edge : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2)
    (noEar : ((onBlock D.labels.1 Q).filter (fun f => f⊆DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)).card=0)
    (two : (starOnly (onBlock D.labels.1 Q) x y).card=2) (distinct : ∀ i,o i≠o (finRotate 9 i)) : False := by
  have inj := owner_injective D L W hu P G distinct
  obtain ⟨j,w,wind,hw,caps,upper⟩ := of_original_two_fan D L hu P inside (original_ports D L W hu P G) xy pair edge fans dds noEar two
  let o' := o ∘ perm j
  have inj' : Function.Injective o' := inj.comp (perm j).injective
  have owner' (i) : o' i∈positiveOwners d := P.2.2.1 _
  have nr (i) : o' i≠o' (finRotate 9 i) := inj'.ne ((show ∀ i : Fin 9,i≠finRotate 9 i by native_decide) i)
  have bot := actual_angular_lower o' w nr hw wind caps
  have top := budget_below d o' (fun i => owner_range L hu _ (owner' i)) (owner_demand L hu hb o' owner' inj')
  change response w≤∑ e : Fin 60,(normalizedWeight e:ℝ)*rodCap d o' e at upper
  linarith
def pricedCase {n : ℕ} (F : FaceSet n) (S : Finset (Fin n)) (x y : Fin n) (o : Fin 9→Fin n) : Prop :=
    (F.filter (fun f => f⊆S)).card=0 ∧ ((starOnly F x y).card=2 ∨ (starOnly F y x).card=2) ∧
    ∀ i,o i≠o (finRotate 9 i)

theorem swapped_fan {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {x y : Fin n}
    (h : FanCounts D Q x y) : FanCounts D Q y x := by
  obtain ⟨a,b,c,e,s⟩ := h
  exact ⟨b,a,e,c,by rw [add_comm (starOnly _ y x).card (starOnly _ x y).card]; exact s⟩
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
