module

public import DiskCovering.N29.Lower.B18.FanOwners

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (edge_length neighbors shell shell_lower)
open Geometry.Basic (cross dot length length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap sqDist_vsmul)
open K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical
noncomputable section

/-- The exact physical domain for a prospective scalar-table proof.
The two positions, owner and witness here are all in the one common
451/100 similarity. Their separate distances and common angle are retained. -/
structure EdgeDomain (s t v δ : ℝ) : Prop where
  first : 151/100≤s ∧ s≤249/100
  last : 151/100≤t ∧ t≤249/100
  owner : 351/100≤v ∧ v≤451/100
  turn : |δ|≤82/100
  lens : (s-t)^2+2*s*t*(1-Real.cos δ)+(v-49/100-2)^2≤4
  witness : ∃ p z o w : Point,length p=s ∧ length z=t ∧ length o=v ∧
    dot p z=s*t*Real.cos δ ∧ cross p z=s*t*Real.sin δ ∧
    sqDist p w≤1 ∧ sqDist z w≤1 ∧ sqDist o w≤1

/-- The full fan exit uses only these two scalar conditions after building
the directed star of the original covering. -/
structure ScalarChecks : Prop where
  outer : ∀ {v : ℝ},351/100≤v → v≤451/100 → mass v≤181/1000
  joint : ∀ (j : Fin 3) {s t v δ : ℝ},EdgeDomain s t v δ → charge j s t v δ≤213/1000

theorem physical_domain {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 10→Fin n} {a : Lifts 10}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (H : NineGeometry d v a) {x : Fin n} (J : OneDeep d r x)
    (adj : ∀ i,v i∈neighbors D.labels.1 x)
    (ins : ∀ i,({x,v i,v (finRotate 10 i)}:Finset (Fin n))∈D.labels.1) (i : Fin 10) :
    EdgeDomain (DiskCovering.N29.Lower.Classification.EightPrice.radial d (v i)) (DiskCovering.N29.Lower.Classification.EightPrice.radial d (v (finRotate 10 i)))
      (DiskCovering.N29.Lower.Classification.EightPrice.radial d (o i)) (a i).val := by
  let q : ℝ := DiskCovering.N29.Lower.Classification.EightPrice.q
  let u := d (v i)
  let z := d (v (finRotate 10 i))
  let y := d (o i)
  let δ := (a i).val
  have hq : 0<q := by norm_num [q,DiskCovering.N29.Lower.Classification.EightPrice.q]
  have qr : q*r≤1 := scaled_small hu
  have qsq : q^2*r^2≤1 := by simpa only [mul_pow,one_pow] using pow_le_pow_left₀ (mul_nonneg hq.le L.covering.1) qr 2
  have radii (k : Fin 10) : 151/100≤DiskCovering.N29.Lower.Classification.EightPrice.radial d (v k) ∧ DiskCovering.N29.Lower.Classification.EightPrice.radial d (v k)≤249/100 := by
    have sl := shell_lower D L.covering W (P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ k))
    have ht := length_vsub_triangle (d (v k)) (d x) (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (d (v k)) (d x)] at ht
    have sh : length (d (v k))≤7*r-1 := by linarith only [ht,J.eccentricity,edge_length D L.covering (adj k)]
    have lo := mul_le_mul_of_nonneg_left sl hq.le
    have hi := mul_le_mul_of_nonneg_left sh hq.le
    norm_num [q,DiskCovering.N29.Lower.Classification.EightPrice.q,DiskCovering.N29.Lower.Classification.EightPrice.radial] at qr lo hi ⊢
    constructor <;> linarith
  have own : 351/100≤DiskCovering.N29.Lower.Classification.EightPrice.radial d (o i) ∧ DiskCovering.N29.Lower.Classification.EightPrice.radial d (o i)≤451/100 := by
    have h := DiskCovering.N29.Lower.Classification.EightPrice.owner_domain L qr (P.2.2.1 i)
    norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q] at h
    exact ⟨by linarith only [h.1], h.2⟩
  have hpos (k) : 0<length (d (v k)) := by
    have h := (radii k).1
    norm_num [DiskCovering.N29.Lower.Classification.EightPrice.radial,DiskCovering.N29.Lower.Classification.EightPrice.q] at h; linarith
  obtain ⟨w,_,outside⟩ := D.face_rods L.covering (P.2.2.2 i)
  obtain ⟨h,_,inside⟩ := D.face_rods L.covering (ins i)
  have rod (k) (hk : k∈({v i,v (finRotate 10 i),o i}:Finset (Fin n))) :
      sqDist (vsmul q (d k)) (vsmul q w)≤1 := by
    rw [sqDist_vsmul]
    exact (mul_le_mul_of_nonneg_left (outside k hk).1 (sq_nonneg q)).trans qsq
  have lens := two_sided_lens L.covering.1 J.eccentricity (o:=y) (p:=u) (z:=z)
    (by have far := DiskCovering.N29.Lower.Classification.NineDisk.far L.covering.1 (o i) (W.positive_touch (P.2.2.1 i))
        have rr := hu.trans_lt (show (Root.cap:ℝ)<2/9 by norm_num [Root.cap])
        dsimp [y]; linarith)
    (wi:=h) (wo:=w) (by rw [sqDist_swap]; exact (inside x (by simp)).1)
    (by rw [sqDist_swap]; exact (inside _ (by simp)).1) (by rw [sqDist_swap]; exact (inside _ (by simp)).1)
    (by rw [sqDist_swap]; exact (outside _ (by simp)).1) (by rw [sqDist_swap]; exact (outside _ (by simp)).1)
    (by rw [sqDist_swap]; exact (outside _ (by simp)).1)
  have gd : sqDist u z=length u^2+length z^2-2*(length u*length z*Real.cos δ) := by
    rw [←H.2.2 i,length_sq,length_sq]; dsimp [u,z,sqDist,sqNorm,dot]; ring
  have ylo : 0≤q*length y-49/100-2 := by
    have lo : 351/100 ≤ q*length y := own.1
    linarith
  have yhi : q*length y-49/100-2≤q*(length y-(5*r-1)-2*r) := by
    dsimp [q,DiskCovering.N29.Lower.Classification.EightPrice.q] at qr ⊢; linarith
  refine ⟨radii _,radii _,own,step_limit (D:=D) L W hu P H hpos i,?_,?_⟩
  · have scaled := mul_le_mul_of_nonneg_left lens (sq_nonneg q)
    rw [gd] at scaled
    change (q*length u-q*length z)^2+2*(q*length u)*(q*length z)*(1-Real.cos δ)+
      (q*length y-49/100-2)^2≤4
    nlinarith only [scaled,pow_le_pow_left₀ ylo yhi 2,qsq]
  · refine ⟨vsmul q u,vsmul q z,vsmul q y,vsmul q w,length_vsmul_nonneg _ _ hq.le,
      length_vsmul_nonneg _ _ hq.le,length_vsmul_nonneg _ _ hq.le,?_,?_,rod _ (by simp),rod _ (by simp),rod _ (by simp)⟩
    · have h : dot (vsmul q u) (vsmul q z)=q^2*dot u z := by dsimp [dot,vsmul]; ring
      rw [h,H.2.2 i]; unfold DiskCovering.N29.Lower.Classification.EightPrice.radial; dsimp [q,u,z,δ]; ring
    · have h : cross (vsmul q u) (vsmul q z)=q^2*cross u z := by dsimp [cross,vsmul]; ring
      rw [h,H.2.1 i]; unfold DiskCovering.N29.Lower.Classification.EightPrice.radial; dsimp [q,u,z,δ]; ring

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
