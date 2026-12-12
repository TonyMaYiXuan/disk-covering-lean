module

public import DiskCovering.Exact.Certificate.DecodedBlocks
meta import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N30.Lower.B15.PositiveCells.StarSamples
meta import DiskCovering.N30.Lower.B15.PositiveCells.StarSamples
public import DiskCovering.N30.Lower.B16.LongCells.ReactionCount
meta import DiskCovering.N30.Lower.B16.LongCells.ReactionCount
public import DiskCovering.N30.Lower.B16.OneDeep.Data
meta import DiskCovering.N30.Lower.B16.OneDeep.Data
public import DiskCovering.N30.Lower.B16.OneDeep.Payment
meta import DiskCovering.N30.Lower.B16.OneDeep.Payment
public import DiskCovering.N30.Lower.B17.Base16.Geometry007
meta import DiskCovering.N30.Lower.B17.Base16.Geometry007
public import DiskCovering.N30.Lower.B17.Base16.Geometry008
meta import DiskCovering.N30.Lower.B17.Base16.Geometry008
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Coincident
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq sqDist_pos sqNorm sqNorm_scale unitDisk_iff vsmul vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.FiniteComplex (unit_disk_compact)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights Classification.MinimumStress
open Classification.LocalBalance B15.PositiveCells Classification.LimitDiagram Filter
open scoped Topology BigOperators
noncomputable section

private theorem difference (n a b : Point) : dot n (vsub a b)=dot n a-dot n b:=by
  dsimp [dot,vsub];ring

private theorem separating_ray {m : ℕ} {R : ℝ} (D : Diagram m R) {t u : Triple m}
    (ht : t∈(shape D).1) (hu : u∈(shape D).1) (diff : t≠u) :
    ∃ n : Point,sqNorm n=1 ∧ ∀ i∈vertices t,∀j∈vertices u,
      dot n (sites (points D) i)≤dot n (sites (points D) j) := by
  let X:=face (points D) t
  let Y:=face (points D) u
  have sep : X≠Y:=by
    obtain ⟨f,ft,fw⟩:=face_sample D ht
    obtain ⟨g,gu,gw⟩:=face_sample D hu
    intro eq
    have fg:=D.val.witness_injective (fw.symm.trans (eq.trans gw))
    exact diff (ft.symm.trans ((congrArg (labels D) fg).trans gu))
  let d:=vsub Y X
  have sq : 0<sqNorm d:=sqDist_pos sep.symm
  have len : 0<length d:=by
    have id:=length_sq d
    by_contra! bad
    have zero:=le_antisymm bad (length_nonneg d)
    rw [zero] at id
    nlinarith only [id,sq]
  let n:=vsmul (1/length d) d
  refine ⟨n,?_,?_⟩
  · change sqNorm (vsmul _ d)=1
    rw [sqNorm_scale,←length_sq];field_simp [len.ne']
  · intro i hi j hj
    let a:=sites (points D) i
    let b:=sites (points D) j
    have ix : sqDist X a≤sqDist X b:=((face_rows D ht).2 i hi).2 j
    have jy : sqDist Y b≤sqDist Y a:=((face_rows D hu).2 j hj).2 i
    have div : dot d a≤dot d b:=by
      dsimp only [d,dot,vsub,sqDist] at ix jy ⊢
      linarith only [ix,jy]
    have eq (v : Point) : dot n v=(1/length d)*dot d v:=by dsimp [n,vsmul,dot];ring
    exact (eq a).le.trans ((mul_le_mul_of_nonneg_left div (one_div_nonneg.mpr len.le)).trans_eq (eq b).symm)

variable {ρ : ℝ} (M : StrictModel ρ)

theorem separation (f g : (original M).val.Face) (ne : f≠g) :
    ∃ n : Point,sqNorm n=1 ∧ ∀ i : Vertex f,∀ j : Vertex g,
      dot n ((scaled M).c i.val)≤dot n ((scaled M).c j.val) := by
  let D:=original M
  let t:=labels D f
  let u:=labels D g
  have tags (a : D.val.Face) (k : ℕ) : labels D a∈(shape (M.trace k)).1:=by
    rw [M.frozen k]
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have ne' : t≠u:=(B15.PositiveCells.StarSamples.injective D).ne ne
  choose s unit side using fun k=>separating_ray (M.trace k) (tags f k) (tags g k) ne'
  obtain ⟨n,_,φ,mono,lim⟩:=unit_disk_compact.tendsto_subseq (x:=s)
    (fun k=>(unitDisk_iff _).mpr (unit k).le)
  have continuousNorm : Continuous sqNorm:=by fun_prop [sqNorm]
  have un : sqNorm n=1:=by
    apply tendsto_nhds_unique (f:=fun k=>sqNorm (s (φ k))) ((continuousNorm.tendsto n).comp lim)
    simpa only [unit] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1))
  have centres (a : Fin M.count) : Tendsto (fun k=>sites (points (M.trace (φ k))) a) atTop
      (𝓝 (sites M.positions a)):=(tendsto_pi_nhds.mp M.trace_points (.inl a)).comp mono.tendsto_atTop
  have dotLim (a : Fin M.count) : Tendsto (fun k=>dot (s (φ k)) (sites (points (M.trace (φ k))) a))
      atTop (𝓝 (dot n (sites M.positions a))):=(lim.fst_nhds.mul (centres a).fst_nhds).add (lim.snd_nhds.mul (centres a).snd_nhds)
  refine ⟨n,un,?_⟩
  intro i j
  let x:=Fin.cast D.property i.val
  let y:=Fin.cast D.property j.val
  have before:=le_of_tendsto_of_tendsto' (dotLim x) (dotLim y) (fun k=>
    side (φ k) x ((B15.PositiveCells.StarSamples.at_vertex D f i.val).mpr i.property)
      y ((B15.PositiveCells.StarSamples.at_vertex D g j.val).mpr j.property))
  rw [M.trace_sites] at before
  have scale (a : Fin D.val.m) : dot n ((scaled M).c a)=Q M*dot n (M.minimizer (Fin.cast D.property a)):=by
    dsimp [scaled,vsmul,dot,D];ring
  rw [scale,scale]
  exact mul_le_mul_of_nonneg_left before (zero_lt_one.trans (admissible M).1).le

private theorem positive_level {m : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover m R}
    {s : State D} {w : Leg D→ℝ} (H : Balanced s w) (f : D.Face) (n : Point)
    (below : ∀j : Vertex f,dot n (s.c j.val)≤dot n (s.w f)) (j : Vertex f)
    (active : 0<faceWeight w f j) : dot n (s.c j.val)=dot n (s.w f) := by
  let ray (v : Vertex f):=vsub (s.w f) (s.c v.val)
  have dir (v : Vertex f) : 0≤dot n (ray v):=by rw [show dot n (ray v)=_ from difference n _ _];exact sub_nonneg.mpr (below v)
  have row (v : Vertex f) : faceWeight w f v*dot n (ray v)=
      n.1*(faceWeight w f v*part false (ray v))+n.2*(faceWeight w f v*part true (ray v)):=by
    dsimp [dot,part];ring
  have total : (∑v : Vertex f,faceWeight w f v*dot n (ray v))=0:=by
    rw [Finset.sum_congr rfl fun v _=>row v,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    change n.1*(∑v : Vertex f,faceWeight w f v*part false (vsub (s.w f) (s.c v.val)))+
      n.2*(∑v : Vertex f,faceWeight w f v*part true (vsub (s.w f) (s.c v.val)))=0
    rw [H.face f false,H.face f true];ring
  have le:=Finset.single_le_sum (f:=fun v:Vertex f=>faceWeight w f v*dot n (ray v))
    (fun v _=>mul_nonneg (H.nonnegative _) (dir v)) (Finset.mem_univ j)
  rw [total] at le
  have non:=nonpos_of_mul_nonpos_right le active
  rw [show dot n (ray j)=_ from difference n _ _] at non
  exact le_antisymm (below j) (by linarith only [non])

private theorem on_line {a b c n : Point} (unit : sqNorm n=1) (ab : dot n a=dot n b)
    (ac : dot n a=dot n c) : orient a b c=0 := by
  let u:=vsub b a
  let v:=vsub c a
  have ua : dot n u=0:=by rw [show dot n u=_ from difference n b a,ab,sub_self]
  have va : dot n v=0:=by rw [show dot n v=_ from difference n c a,ac,sub_self]
  have det : sqNorm n*cross u v=dot n u*cross n v-dot n v*cross n u:=by dsimp [sqNorm,cross,dot];ring
  rw [unit,one_mul,ua,va,zero_mul,zero_mul,sub_zero] at det
  exact det

theorem positive_in_other {w : Leg (original M).val→ℝ} (H : Balanced (scaled M) w)
    (f g : (original M).val.Face) (hf : ∃ j : Vertex f,0<faceWeight w f j)
    (hg : ∃ j : Vertex g,0<faceWeight w g j) (eqw : (scaled M).w f=(scaled M).w g)
    (i : Vertex f) (pos : 0<faceWeight w f i) : i.val∈g.val := by
  by_cases eq : f=g
  · subst g;exact i.property
  let s:=scaled M
  obtain ⟨n,unit,both⟩:=separation M f g eq
  obtain ⟨a,_,ha⟩:=(face_bracket H f n hf).1
  obtain ⟨b,_,hb⟩:=(face_bracket H g n hg).2
  rw [difference,eqw] at ha
  rw [difference] at hb
  have below (j : Vertex f) : dot n (s.c j.val)≤dot n (s.w f):=by
    rw [show s.w f=s.w g from eqw]
    exact (both j b).trans (by linarith only [hb])
  have above (j : Vertex g) : dot n (s.w g)≤dot n (s.c j.val):=by
    exact (show dot n (s.w g)≤dot n (s.c a.val) by linarith only [ha]).trans (both a j)
  let neg : Point:=(-n.1,-n.2)
  have negdot (p : Point) : dot neg p= -dot n p:=by dsimp [neg,dot];ring
  have level (j : Vertex g) (hp : 0<faceWeight w g j) : dot n (s.c j.val)=dot n (s.w g):=by
    have res:=positive_level H g neg (fun h=>by rw [negdot,negdot];exact neg_le_neg (above h)) j hp
    rw [negdot,negdot] at res
    exact neg_inj.mp res
  have li:=positive_level H f n below i pos
  rw [eqw] at li
  obtain ⟨j,pj⟩:=hg
  obtain ⟨k,kne,pk⟩:=H.second_leg g j pj
  by_contra absent
  have ij : i.val≠j.val:=fun same=>absent (same.symm ▸ j.property)
  have ik : i.val≠k.val:=fun same=>absent (same.symm ▸ k.property)
  have jk : j.val≠k.val:=fun same=>kne (Subtype.ext same.symm)
  have orient:=on_line unit (li.trans (level j pj).symm) (li.trans (level k pk).symm)
  have hi:=H.unit_face f i pos
  rw [eqw] at hi
  exact orient_ne_of_equal_distances (s.c i.val) (s.c j.val) (s.c k.val) (s.w g)
    ((distinct_sites M).ne ij) ((distinct_sites M).ne ik) ((distinct_sites M).ne jk)
    (hi.trans (H.unit_face g j pj).symm) (hi.trans (H.unit_face g k pk).symm) orient

private theorem different_triples {m : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover m R}
    {f g : D.Face} (ne : f≠g) {i j k : Fin D.m} (jk : j≠k)
    (allF : i∈f.val ∧ j∈f.val ∧ k∈f.val) (allG : i∈g.val ∧ j∈g.val ∧ k∈g.val) : i=j ∨ i=k := by
  by_contra! h
  let names : Finset (Fin D.m):={i,j,k}
  have count : names.card=3:=by simp [names,h.1,h.2,jk]
  have fill (v : D.Face) (a : i∈v.val ∧ j∈v.val ∧ k∈v.val) : names=v.val:=by
    apply Finset.eq_of_subset_of_card_le
    · intro x mem
      rcases (show x=i ∨ x=j ∨ x=k by simpa [names] using mem) with rfl|rfl|rfl
      · exact a.1
      · exact a.2.1
      · exact a.2.2
    · rw [count,v.card]
  exact ne (Subtype.ext ((fill f allF).symm.trans (fill g allG)))

/-- The positive incidence label itself is recovered on the other original
face. This also covers a zero multiplier on either third, nonshared vertex. -/
theorem shared_positive {w : Leg (original M).val→ℝ} (H : Balanced (scaled M) w)
    (f g : (original M).val.Face) (hf : ∃ j : Vertex f,0<faceWeight w f j)
    (hg : ∃ j : Vertex g,0<faceWeight w g j) (eqw : (scaled M).w f=(scaled M).w g)
    (i : Vertex f) (active : 0<faceWeight w f i) : ∃ j : Vertex g,j.val=i.val ∧ 0<faceWeight w g j := by
  by_cases ne : f=g
  · subst g;exact ⟨i,rfl,active⟩
  obtain ⟨j,aj⟩:=hg
  obtain ⟨k,kne,ak⟩:=H.second_leg g j aj
  have map (v : Vertex g) (av : 0<faceWeight w g v) :=
    positive_in_other M H g f ⟨j,aj⟩ hf eqw.symm v av
  rcases different_triples ne (show j.val≠k.val from fun e=>kne (Subtype.ext e.symm))
    ⟨i.property,map j aj,map k ak⟩ ⟨positive_in_other M H f g hf ⟨j,aj⟩ eqw i active,j.property,k.property⟩ with a|b
  · exact ⟨j,a.symm,aj⟩
  · exact ⟨k,b.symm,ak⟩

theorem diameter {w : Leg (original M).val→ℝ} (H : Balanced (scaled M) w)
    (f g : (original M).val.Face) (ne : f≠g) (hg : ∃ j : Vertex g,0<faceWeight w g j)
    (eqw : (scaled M).w f=(scaled M).w g) (i : Vertex f) (ai : 0<faceWeight w f i) :
    ∃ j : Vertex f,j≠i ∧ i.val∈g.val ∧ j.val∈g.val ∧ 0<faceWeight w f j ∧
      faceWeight w f i=faceWeight w f j ∧
      2*((scaled M).w f).1=((scaled M).c i.val).1+((scaled M).c j.val).1 ∧
      2*((scaled M).w f).2=((scaled M).c i.val).2+((scaled M).c j.val).2 := by
  obtain ⟨j,ne',aj⟩:=H.second_leg f i ai
  have map (v : Vertex f) (av : 0<faceWeight w f v) := positive_in_other M H f g ⟨i,ai⟩ hg eqw v av
  refine ⟨j,ne',map i ai,map j aj,aj,H.two_positive f i j ne'.symm ai aj ?_⟩
  intro k ki kj
  have non:=H.nonnegative (.inl ⟨f,k⟩)
  refine le_antisymm ?_ non
  by_contra! ak
  rcases different_triples ne (show i.val≠j.val from fun e=>ne' (Subtype.ext e.symm))
    ⟨k.property,i.property,j.property⟩ ⟨map k ak,map i ai,map j aj⟩ with a|b
  · exact ki (Subtype.ext a)
  · exact kj (Subtype.ext b)

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Coincident
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.LocalLedger
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Circle (mirror)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B18.Terminal Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian
open DiskCovering.N30.Lower.Classification Classification.MinimumStress
open scoped BigOperators
noncomputable section

abbrev turn (z : Site→Point) (f : Tri) := orient (z (node f.1)) (z (node f.2.1)) (z (node f.2.2))
def mirrorPoint (z : Site→Point) (f : RootFace) : Point :=
  let a:=z (node f.tri.1)
  let b:=z (node f.tri.2.1)
  let w:=z (node f.w)
  (a.1+b.1-w.1,a.2+b.2-w.2)

/-- Pointwise subscriptions of the same two original caps and roots. Every
quantity is in the one unscaled physical placement, including the budget
of original triangles remaining beyond the selected family. -/
structure Receipts (s u : ℕ) (z : Site→Point) (r : ℝ) : Prop where
  roots : ∀ f∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.roots s u,∀ i∈corners f.tri,sqDist (z (node f.w)) (z (node i))=r^2
  caps : ∀ p∈(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.caps s u).zipIdx,∀ i∈corners p.1,sqDist (z (node (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.base s+p.2))) (z (node i))≤r^2
  mirrors : ∀ f∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.roots s u,sqDist (z (node f.opposite)) (mirrorPoint z f)≤r^2
  tight : ∀ i : Fin 16,
    (i.val∉DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.loose s u → sqDist (z (pin i.val)) (z (own i.val))=r^2) ∧
    ((i+1).val∉DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.loose s u → sqDist (z (pin (i+1).val)) (z (own i.val))=r^2)
  radial : ∀ p∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.power s u,sqNorm (z (node p.1))+(p.2:ℝ)*r^2≤sqNorm (z (pin 0))
  turns : ∀ f∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.bends s u,turn z f≤0
  positive : ∀ f∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.caps s u,0≤turn z f
  support : ∀ f∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.roots s u,∀ t∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.support f,0≤turn z t
  remainder : valuation z (cycle own)-((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.selected s u).map (fun f=>4*turn z f)).sum≤
    8*r^2*((42-((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.selected s u).length:ℝ))*(triCap:ℝ))

private theorem determinant (z : Site→Point) (f : Tri) :
    valuation z (triangle f)=4*turn z f := triangle_value z _ _ _

theorem image_mirror (z : Site→Point) (f : RootFace) :
    valuation z (formRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.mirror f))=8*sqDist (z (node f.opposite)) (mirrorPoint z f) := by
  unfold valuation
  rw [formRod,incidence_value]
  simp [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.mirror,DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear,sqDist,mirrorPoint]; ring

private theorem reference (s u : ℕ) : 0∉DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.loose s u := by
  unfold DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.loose DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.first DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.second
  split <;> simp [four,six]

section
variable {s u : ℕ} {z : Site→Point} {r : ℝ} (H : Receipts s u z r)
include H

private theorem roots_exact (v : Vec) (hv : v∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.incidence s u) : valuation z (formRod v)=8*r^2 := by
  obtain ⟨f,hf,inside⟩:=List.mem_flatMap.mp hv
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp inside
  rw [distVec,distance,H.roots f hf i hi]; norm_num

private theorem fitted_leg (v : Vec) (hv : v∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.legs s u) : Fits z r (chargeRod v) := by
  simp only [Fits,chargeRod,cost,Bool.false_eq_true,ite_false,Rat.cast_zero,Rat.cast_one]
  rw [zero_add,mul_one]
  rcases List.mem_append.mp hv with ordinary|mirrored
  · rcases List.mem_append.mp ordinary with unit|slack
    · exact (roots_exact H v unit).le
    · obtain ⟨p,hp,leg⟩:=List.mem_flatMap.mp slack
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp leg
      rw [distVec,distance]
      norm_num only [Int.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (H.caps p hp i hi) (by norm_num)
  · obtain ⟨f,hf,rfl⟩:=List.mem_map.mp mirrored
    rw [image_mirror]
    exact mul_le_mul_of_nonneg_left (H.mirrors f hf) (by norm_num)

private theorem tight_pin (p : ℕ×Vec) (hp : p∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.equalPins s u) : valuation z (formRod p.2)=8*r^2 := by
  obtain ⟨list,free⟩:=List.mem_filter.mp hp
  have keep : p.1∉DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.loose s u:=by simpa using free
  obtain ⟨k,hk,hp⟩:=List.mem_flatMap.mp (List.mem_of_mem_drop list : p∈pinRods)
  have kl:=List.mem_range.mp hk
  let i : Fin 16:=⟨k,kl⟩
  have ownId : node (16+k)=own i.val:=by simp [own,i,Nat.mod_eq_of_lt kl]
  have pinId : node k=pin i.val:=by simp [pin,i,Nat.mod_eq_of_lt kl]
  have nextId : node ((k+1)%16)=pin (i+1).val:=by change node ((k+1)%16)=node (((k+1)%16)%16);rw [Nat.mod_mod]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · change valuation z (formRod (distVec k (16+k)))=_
    rw [distVec,distance,pinId,ownId,(H.tight i).1 keep]; norm_num
  · change valuation z (formRod (distVec ((k+1)%16) (16+k)))=_
    rw [distVec,distance,nextId,ownId,(H.tight i).2 keep]; norm_num

private theorem exact_row (v : Vec) (hv : v∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.fixed s u) :
    Fits z r ⟨formRod v++neg (formRod (distVec 0 16)),0,0,true⟩ := by
  have left : valuation z (formRod v)=8*r^2:=by
    rcases List.mem_append.mp hv with pinLeg|root
    · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp pinLeg
      exact tight_pin H p hp
    · exact roots_exact H v root
  have ref : valuation z (formRod (distVec 0 16))=8*r^2:=by
    have pay:= (H.tight 0).1 (reference s u)
    change sqDist (z (node 0)) (z (node 16))=r^2 at pay
    rw [distVec,distance,pay]; norm_num
  simp only [Fits,cost,ite_true,Rat.cast_zero]
  unfold valuation at left ref ⊢
  rw [value_append,neg,value_scale,left,ref]; norm_num

private theorem power_row (p : ℕ×ℕ) (hp : p∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.power s u) :
    Fits z r ⟨diag (node p.1)++neg (diag (pin 0)),0,-(p.2:ℚ),false⟩ := by
  simp only [Fits,cost,Bool.false_eq_true,ite_false,Rat.cast_zero]
  change value (diag (node p.1)++neg (diag (pin 0))) (Energy.Graph.Physical.coords z)≤_
  rw [value_append,neg,value_scale]
  change valuation z (diag (node p.1))+((-1:ℤ):ℝ)*valuation z (diag (pin 0))≤_
  rw [diagonal,diagonal]
  push_cast
  nlinarith only [H.radial p hp]

private theorem cut_row :
    Fits z r ⟨cycle own++neg ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.selected s u).flatMap triangle),0,
      (42-((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.selected s u).length:ℚ))*triCap,false⟩ := by
  simp only [Fits,cost,Bool.false_eq_true,ite_false,Rat.cast_zero]
  change value (cycle own++neg ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.selected s u).flatMap triangle)) (Energy.Graph.Physical.coords z)≤_
  rw [value_append,neg,value_scale]
  change valuation z (cycle own)+((-1:ℤ):ℝ)*valuation z ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Layout.selected s u).flatMap triangle)≤_
  rw [sum_value]
  simp only [determinant,Int.cast_neg,Int.cast_one,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast]
  linarith only [H.remainder]

theorem assemble : LocalPlacement s u z r := by
  intro a mem
  rcases List.mem_append.mp mem with rods|rest
  · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp rods
    exact fitted_leg H v hv
  · dsimp only [localCharges] at rest
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at rest
    rcases rest with (((cut|radial)|fixed)|turns)|positive
    · subst a;exact cut_row H
    · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp radial
      exact power_row H p hp
    · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp fixed
      exact exact_row H v hv
    · obtain ⟨f,hf,rfl⟩:=List.mem_map.mp turns
      simp only [Fits,cost,Bool.false_eq_true,ite_false,Rat.cast_zero]
      rw [determinant]
      linarith only [H.turns f hf]
    · obtain ⟨f,hf,rfl⟩:=List.mem_map.mp positive
      have sign : 0≤turn z f:=by
        rcases List.mem_append.mp hf with cap|inside
        · exact H.positive f cap
        · obtain ⟨root,hr,hf⟩:=List.mem_flatMap.mp inside
          exact H.support root hr f hf
      simp only [Fits,cost,Bool.false_eq_true,ite_false,Rat.cast_zero]
      change value (neg (triangle f)) (Energy.Graph.Physical.coords z)≤_
      rw [neg,value_scale]
      change ((-1:ℤ):ℝ)*valuation z (triangle f)≤_
      rw [determinant]
      norm_num only [Int.cast_neg,Int.cast_one]
      linarith only [sign]

end

theorem excluded {ρ : ℝ} (M : StrictModel ρ) (hb : (original M).val.B=16) (a : Fin 16)
    (rev : Bool) (d : Description) (y : Site→Point) :
    ¬Receipts d.chart.1 d.chart.2 (circleChart M hb a rev y) (optimalRadius M.count) :=
  fun receipts=>chart_exit M hb a rev d y (assemble receipts)

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.LocalLedger
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (IsolatedGap MinimumCell Priced census charged extract_cell gapArcs kind minimum_packing minimum_price runs_disjoint)
open DiskCovering.N30.Lower.Classification Classification.OwnerWindows Classification.MinimumStress Classification.FaceStressModel
open Classification.MinimumWeights B15.PositiveCells DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

theorem original_offset (G H : IsolatedGap M w) (ne : G.first≠H.first) :
    ∃ k : Fin (original M).val.B,afterPin M G.first k.val=H.first ∧
      G.inside+2≤k.val ∧ k.val+H.inside+2≤(original M).val.B := by
  let B:=(original M).val.B
  obtain ⟨k,hit⟩:=(rotateAt_bijective G.first).2 H.first
  change afterPin M G.first k.val=H.first at hit
  have left : G.inside+2≤k.val:=by
    by_contra! bad
    have kz : 0<k.val:=by
      by_contra! non
      exact ne (by simpa [show k.val=0 by omega,afterPin] using hit)
    exact (G.gap k.val kz bad).not_gt (hit.symm ▸ H.start_load)
  have limit : k.val+H.inside+2≤B:=by
    by_contra! bad
    let t:=B-k.val
    have less : k.val<B:=k.isLt
    have ret : afterPin M H.first t=G.first:=by
      rw [←hit]
      apply Fin.ext
      simp only [afterPin,finRotate_iterate_val,Nat.mod_add_mod]
      have wrap : G.first.val+k.val+t=G.first.val+B:=by dsimp [t];omega
      rw [wrap,Nat.add_mod_right,Nat.mod_eq_of_lt G.first.isLt]
    exact (H.gap t (by dsimp [t];omega) (by dsimp [t];omega)).not_gt (ret.symm ▸ G.start_load)
  exact ⟨k,hit,left,limit⟩

private theorem two_kinds : ∀ a b : Fin 5,
    DiskCovering.N30.Lower.B16.LongCellPacking.allowed (census fun i : Fin 2=>if i=0 then a else b) →
    (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) ∨ (a=2 ∧ b=2) := by
  unfold DiskCovering.N30.Lower.B16.LongCellPacking.allowed census
  decide +kernel

private theorem reads {l : LengthBand} {n : ℕ} {θ : ℝ} (paid : Priced l n θ) :
    (kind l n=0 → l=.four ∧ n=1) ∧ (kind l n=2 → l=.six ∧ n=2) := by
  rcases paid with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> decide

structure PairKind {w : Leg (original M).val→ℝ} (C D : MinimumCell M w) : Prop where
  mixed_or_plain : (C.band=.four ∧ C.inside=1 ∧ D.band=.six ∧ D.inside=2) ∨
    (C.band=.six ∧ C.inside=2 ∧ D.band=.four ∧ D.inside=1) ∨
    (C.band=.six ∧ C.inside=2 ∧ D.band=.six ∧ D.inside=2)
  offset : ∃ k : Fin (original M).val.B,afterPin M C.first k.val=D.first ∧
    C.inside+2≤k.val ∧ k.val+D.inside+2≤(original M).val.B

/-- Distinct long intervals in the original minimum supply real unit chains.
Their forward offset includes touching endpoints and excludes all overlap. -/
theorem original_pair (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (G H : IsolatedGap M w)
    (ne : G.first≠H.first) : ∃ C D : MinimumCell M w,C.first=G.first ∧ C.inside=G.inside ∧
      D.first=H.first ∧ D.inside=H.inside ∧ PairKind M C D := by
  obtain ⟨C,fi,sz⟩:=extract_cell M hb S G
  obtain ⟨D,fj,st⟩:=extract_cell M hb S H
  have apart : Disjoint (charged M C) (charged M D):=by
    simpa only [charged,gapArcs,fi,sz,fj,st] using runs_disjoint M G H ne
  let pick (i : Fin 2):=if i=0 then C else D
  have dis (i j : Fin 2) (diff : i≠j) : Disjoint (charged M (pick i)) (charged M (pick j)):=by
    fin_cases i <;> fin_cases j
    · exact (diff rfl).elim
    · simpa [pick] using apart
    · simpa [pick] using apart.symm
    · exact (diff rfl).elim
  have ok:=minimum_packing M hb S pick dis
  have codes : (fun i : Fin 2=>kind (pick i).band (pick i).inside)=
      (fun i : Fin 2=>if i=0 then kind C.band C.inside else kind D.band D.inside):=by
    funext i
    by_cases zero : i=0 <;> simp [pick,zero]
  rw [codes] at ok
  have c:=reads (minimum_price M hb S C)
  have d:=reads (minimum_price M hb S D)
  refine ⟨C,D,fi,sz,fj,st,?_,?_⟩
  · rcases two_kinds _ _ ok with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact Or.inl ⟨(c.1 u).1,(c.1 u).2,d.2 v⟩
    · exact Or.inr (Or.inl ⟨(c.2 u).1,(c.2 u).2,d.1 v⟩)
    · exact Or.inr (Or.inr ⟨(c.2 u).1,(c.2 u).2,d.2 v⟩)
  · simpa only [fi,sz,fj,st] using original_offset M G H ne

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.FourTwo
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B16.Individual.Hermitian Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
def sn : Fin 11→ℤ:=![971148,980224,802571,472031,51570,-378715,-736856,-954628,-990547,-837769,-525400]
def cs : Fin 11→ℤ:=![238476,-197889,-596557,-881582,-998669,-925513,-676050,-297802,137177,546024,850855]
def arg (j : Fin 11) : ℚ := (j.val:ℚ)*(11/25)+133/100
def lower (x : ℤ) : ℚ:=((x:ℚ)-1)/1000000
def upper (x : ℤ) : ℚ:=((x:ℚ)+1)/1000000

theorem trig : ∀ i : Fin 11,Exact.Interval.RationalTrig.checkSinRadian (arg i) (lower (sn i)) (upper (sn i))=true ∧
    Exact.Interval.RationalTrig.checkCosRadian (arg i) (lower (cs i)) (upper (cs i))=true:=by native_decide

def projected (h : Fin 11) : QForm:=
  let j:=pin (16-h.val)
  (⟨pin 0,j,(if pin 0=j then 8 else 4)*sn h,-4*cs h⟩ : Atom 96).form

def stepCharge (t : Fin 10) : Charge:=⟨projected t.castSucc++neg (projected t.succ),4,0,false⟩
def rods :=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.chainRoots 4).flatMap (fun a=>faceRods a.1 a.2)
def prices : List Charge:=
  (((List.range 16).map chargePin++pinRods.map (fun p=>chargeRod p.2))++rods.map chargeRod)++
    ([DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.areaCharge 4,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.wall 16,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.wall 21,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.turn (0,16,34),DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.turn (36,21,6)]++List.ofFn stepCharge)
def check := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.checkFor prices
def proof (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) : Bool:=
  match DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with | some [r]=>check r | _=>false

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.FourTwo
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.Block000
open DiskCovering.N30.Lower.B16.LongCells (check)

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨67, #[⟨67, r"0RdA(2Ll2@CnY2!WM)..Gz9/ui@4Euz(Jp]GbIy4EjCA27#qky7VYF57MmZSDgERiEV(MR,7k/M9YMhU[+8rRxL6~KSRV+3A4uDRKm/eIw&(-HF,T?krfbL-5NB7hhS[n4L4Xy.TV?)?Gk]K:AYi_%,o__)0t@Pj?xBimKm,_?OR=;@]=4gGU.NG=CXL@@Ai[,#LA#rvKtYZgG6ya.;tp?.UOSfH!rcJ^48VHb=rAkq1Q,DB.#!8o/m-~YbDJg:00J,$g_MR?2ZZ&zfI*4=CaTI]$$*0gz&$asv5kmrARx&yKolp?MP^S+9GIZGFk65Ek&##ke%)^bt#BX=cnBB)hy~FC1n:^s[ydOVmEPn90#"⟩]⟩
set_option maxRecDepth 100000 in
theorem accepted : proof payload=true := by native_decide
attribute [irreducible] payload

theorem checked : ∃ r,check r=true:=by
  have yes:=accepted
  cases h : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode payload with
  | none => simp [proof,h] at yes
  | some rows =>
    cases rows with
    | nil => simp [proof,h] at yes
    | cons r rs =>
      cases rs with
      | nil => exact ⟨r,by simpa only [proof,h] using yes⟩
      | cons h' t => simp [proof,h] at yes

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.Block000
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Circle (mirror)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double

structure Strip where
  word : List ℕ
  full : Bool
  deriving DecidableEq

def decodeStrip (k code : ℕ) : Strip:=
  ⟨(List.range (k%16)).map (fun j=>code/4^j%4),decide (16≤k)⟩
def marker (w : Strip) : ℕ:=if w.full then 4 else w.word.length/2
def shell (w : Strip) (i : ℕ) : ℕ:=
  if i=marker w then 32 else if i+1=marker w then 35 else if i=marker w+1 then 36 else 40+i
def beginOwner (w : Strip) (i : ℕ) : ℕ:=
  (16+(w.word.take i).sum+(if marker w < i then 1 else 0)-(w.word.take (marker w)).sum)%16
def endOwner (w : Strip) (i : ℕ) : ℕ:=(beginOwner w i+w.word[i]!+(if i=marker w then 1 else 0))%16
def soff (j : ℕ) : ℕ:=16+j%16
def SOO (w : Strip) (i k : ℕ) : Tri:=(soff (beginOwner w i+k),soff (beginOwner w i+k+1),shell w i)
def SSO (w : Strip) (i : ℕ) : Tri:=(shell w i,soff (endOwner w i),shell w ((i+1)%w.word.length))
def countSOO (w : Strip) (i : ℕ) : ℕ:=if i=marker w then 0 else w.word[i]!
def usesSSO (w : Strip) (i : ℕ) : Bool:=(w.full || decide (i+1<w.word.length)) && decide (i+1≠marker w ∧ i≠marker w)
def aff (w : Strip) (i k : ℕ) : Vec:=
  let t:=SOO w i k
  [(pin (beginOwner w i+k+1),1),(node t.2.2,1),(node t.1,-1),(node t.2.1,-1)]
def cap := six 0 32 true
def seedFaces := cap.faces++cap.roots.map Double.RootFace.tri
def seedRods := (cap.roots.flatMap (fun f=>faceRods f.w f.tri))++
  (cap.faces.zipIdx.flatMap (fun e=>faceRods (37+e.2) e.1))++cap.roots.map Double.Layout.mirror
def runFaces (w : Strip) : List Tri:=(List.range w.word.length).flatMap fun i=>
  (List.range (countSOO w i)).map (SOO w i)++(if usesSSO w i then [SSO w i] else [])
def runRods (w : Strip) : List Vec:=(List.range w.word.length).flatMap fun i=>
  (List.range (countSOO w i)).map (aff w i)++(if usesSSO w i then faceRods (52+i) (SSO w i) else [])
def selected (w : Strip) := seedFaces++runFaces w
def cut (fs : List Tri) : Charge:=⟨cycle own++neg (fs.flatMap triangle),0,(42-(fs.length:ℚ))*triCap,false⟩
def wall (v k : ℕ) : Charge:=⟨diag (node v)++neg (diag (pin 0)),0,-(k:ℚ),false⟩
def unitRow (v : Vec) : Charge:=⟨formRod v++neg (formRod (distVec 0 16)),0,0,true⟩
def tie (i : ℕ) : Charge:=
  ⟨formRod (distVec i (16+(i-1)))++neg (formRod (distVec i (16+i))),0,0,true⟩
def fixed := ((pinRods.drop 1).filter (fun p=>!cap.loose.contains p.1)).map Prod.snd++
  cap.roots.flatMap (fun f=>faceRods f.w f.tri)
def common : List Charge:=
  [cut seedFaces]++((List.range 16).map (fun i=>wall (16+i) (if i=0 ∨ i=3 then 5 else 1)))++
  cap.radial.map (fun e=>wall e.1 e.2)++fixed.map unitRow++
  (cornersOfChain cap.chain).map (fun t=>(⟨triangle t,0,0,false⟩:Charge))++
  (cap.faces++cap.roots.flatMap Double.Layout.support).map (fun t=>(⟨neg (triangle t),0,0,false⟩:Charge))++
  [1,2,3].map tie++[cut [(16,17,18)]]

def bills (w : Strip) : List Charge:=
  ((pinRods.map Prod.snd)++seedRods++runRods w).map chargeRod++
    (List.range 16).map chargePin++common++[cut (selected w)]
def checkRow (r : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row) := Eight.TwoSite.checkFor (bills (decodeStrip r.shape r.shift)) r
def accepts (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) : Bool:=
  match DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>false
  | some rows=>decide (rows.map Double.Row.word=ws) && rows.all checkRow
abbrev Checked:={rows : List DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row//rows.all checkRow=true}
def checked (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : accepts p ws=true) : Checked:=by
  refine ⟨(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p).getD [],?_⟩
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>simp [accepts,hr] at h
  | some rows=>rw [accepts,hr] at h;exact (Bool.and_eq_true_iff.mp h).2
theorem checked_words (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : accepts p ws=true) :
    (checked p ws h).val.map Double.Row.word=ws:=by
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>simp [accepts,hr] at h
  | some rows=>
    have ok:=h
    rw [accepts,hr] at ok
    simpa [checked,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1 : rows.map Double.Row.word=ws)

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneDeep
open DiskCovering.N30.Lower.B16.OneDeep (Profile fees kind overdraw profiles share shell_transfer visit_sound weighted_mass)
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (Rotation length length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_scale vsmul)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification Classification.TenDisk Classification.TwoFanAttached
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

def samples (q : Rotation) (o : Fin M.diagram.B) : Point :=
  vsmul (1/3) (Classification.TwoFanAttached.centers M q (M.diagram.boundary.owner o))

theorem original (q : Rotation) (o : Fin M.diagram.B) :
    vsmul 3 (samples M q o)=Classification.TwoFanAttached.centers M q (M.diagram.boundary.owner o) := by
  ext <;> dsimp [samples,vsmul] <;> ring

private theorem receipt (P : Data M.diagram.center (originalBlock M.root))
    {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z}) (q : Rotation)
    {u : ℝ} (hu : 0≤u ∧ u≤1380) (axis : Classification.TwoFanAttached.centers M q z=(3*u,0)) (F : Profile) (band : F.span.Mem u) :
    2*mass F.inner.rows≤∑ o, share M.diagram P o*score u (samples M q o) F.inner.rows := by
  let D:=M.diagram
  apply weighted_mass
  intro p hp
  have valid:=(List.all_eq_true.mp F.valid) p hp
  let w:=vsmul 3 (p.point u)
  let x:=inverseSample q w
  have back : vsmul 45820 (q.apply x)=w := by
    dsimp only [x,inverseSample]
    rw [q.apply_inverse]
    ext <;> dsimp [vsmul] <;> ring
  have scaled (i : Fin D.m) : sqDist w (Classification.TwoFanAttached.centers M q i)=45820^2*sqDist x (D.center i) := by
    calc _ = sqDist (vsmul 45820 (q.apply x)) (Classification.TwoFanAttached.centers M q i) := by rw [back]
         _ = _ := by rw [Classification.TwoFanAttached.centers,sqDist_scale,q.sqDist_apply]
  have miss:=(B15.OneDeep.mirror_target band valid).1
  have near:=length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤10017) (B15.OneDeep.probe_ceiling u valid)
  have pos : 0≤3*u:=by linarith only [hu.1]
  have axisL : length (3*u,0)=3*u := by simp [length,sqNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg pos]
  have tri:=length_vsub_triangle w (3*u,0) (0,0)
  rw [length_vsub_zero,length_vsub_zero,axisL] at tri
  have small : length w≤25820:=by linarith only [tri,near,hu.2]
  have n : sqNorm w≤25820^2:=by simpa only [length_sq] using pow_le_pow_left₀ (length_nonneg _) small 2
  have targ : x∈centralDisk (1-2*D.rho) := by
    change sqNorm (q.inverse.apply (vsmul (1/45820) w))≤(1-2*D.rho)^2
    rw [q.inverse.sqNorm_apply,sqNorm_scale]
    calc _ ≤ (1/45820:ℝ)^2*25820^2 := mul_le_mul_of_nonneg_left n (sq_nonneg _)
         _ = (25820/45820:ℝ)^2 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [scaled_radius M]) 2
  have rm:=pow_le_pow_left₀ (mul_nonneg (by norm_num) D.radius_nonneg) (scaled_radius M) 2
  have outside (i : Fin D.m) (hi : i∈deepSites D.center) : D.rho^2<sqDist x (D.center i) := by
    rw [single,Finset.mem_singleton] at hi
    subst i
    have h:=scaled z
    rw [axis] at h
    nlinarith only [miss,h,rm]
  have core:=shell_transfer M P targ outside
  refine core.trans (Finset.sum_le_sum (fun o _=>?_))
  by_cases h : sqDist x (D.center (D.boundary.owner o))≤(3*D.rho)^2
  · have a:=scaled (D.boundary.owner o)
    rw [←original M q o] at a
    change sqDist (vsmul 3 (p.point u)) (vsmul 3 (samples M q o))=_ at a
    rw [sqDist_scale] at a
    have hit : sqDist (p.point u) (samples M q o)≤10000^2 := by nlinarith only [a,rm,h]
    dsimp only [D] at h
    rw [ite_eq_left h,ite_eq_left hit]
  · dsimp only [D] at h
    rw [ite_eq_right h]; exact Nat.zero_le _

private theorem singles (hb : M.diagram.B=16) (P : Data M.diagram.center (originalBlock M.root))
    (size : P.size≤13) {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z}) : False := by
  let D:=M.diagram
  obtain ⟨q,t,ht,axis⟩:=Classification.TenDisk.alignment (D.center z)
  have len : length (D.center z)=t := by
    unfold length
    rw [←q.sqNorm_apply (D.center z),axis]
    simp [sqNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg ht]
  have ecc:=Classification.ProtectedCore.eccentricity D (D.rho_lt.trans radius_lt_upperRadius) single
  rw [len] at ecc
  let u:ℝ:=45820*t/3
  have hu : 0≤u ∧ u≤1380 := by
    dsimp [u]
    norm_num [upperRadius,upperRadiusQ] at ecc
    constructor <;> linarith only [ht,ecc]
  have axis' : Classification.TwoFanAttached.centers M q z=(3*u,0) := by
    dsimp only [D] at axis
    simp only [Classification.TwoFanAttached.centers,axis,u,vsmul]; ext <;> dsimp <;> ring
  obtain ⟨F,band⟩:=profiles hu
  apply overdraw D hb P size F (samples M q) u (receipt M P single q hu axis' F band)
  intro o
  let c:=samples M q o
  have norm : sqNorm (vsmul 3 c)=45820^2*sqNorm (D.center (D.boundary.owner o)) := by
    rw [original,center_norm]
  have rad : length (vsmul 3 c)=45820*length (D.center (D.boundary.owner o)) := by
    rw [original,Classification.TwoFanAttached.centers,length_vsmul_nonneg _ _ (by norm_num)]
    unfold length
    rw [q.sqNorm_apply]
  have far : 35820≤45820*length (D.center (D.boundary.owner o)) := by
    have mem:=(D.boundary.owner_range _).mpr ⟨o,rfl⟩
    linarith only [boundary_center_far D.covering mem,scaled_radius M]
  have lower : 35820^2≤sqNorm (vsmul 3 c) := by
    rw [←length_sq,rad]
    exact pow_le_pow_left₀ (by norm_num) far 2
  have dom : B15.OneDeep.world.Mem c := by
    apply B15.OneDeep.world_mem
    rw [norm]
    nlinarith only [sq_nonneg D.rho,D.radial_wall (D.boundary.owner o)]
  have bill (j : Fin 3) (eq : kind D P o=j) :
      ((share D P o*score u c F.inner.rows:ℕ):ℝ)+F.rate*D.halfArc o≤(fees F.free F.one F.two j:ℕ) := by
    have e : share D P o=j.val:=congrArg Fin.val eq
    rw [e]
    fin_cases j
    · have hc:=Classification.TwoFanFootprints.half_cap D (D.rho_lt.trans radius_lt_upperRadius) o
      have num : 219806*(F.rate:ℝ)≤1000000*F.free:=by exact_mod_cast F.cut0
      simp only [fees,Nat.zero_mul,Nat.cast_zero,zero_add]
      change (F.rate:ℝ)*D.halfArc o≤(F.free:ℝ)
      linarith only [num,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg F.rate)]
    · simpa [fees] using visit_sound M o F.sound band rad lower dom F.cut1
    · simpa [fees] using visit_sound M o F.sound band rad lower dom F.cut2
  exact bill _ rfl

/-- The original thirteen shell sites with a unique deep centre cannot occur for sixteen owners. -/
theorem thirteen_excluded (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) : P.size≠13 := by
  intro h
  let D:=M.diagram
  have whole:=DiskCovering.N30.Lower.B17.Base16.B16.Leaf.original_block M hb hn
  have dep : deepSites D.center⊆originalBlock M.root:=by rw [whole]; exact Finset.sdiff_subset
  have ledger:=Classification.TwoFanAttachments.internal_deep_count D M.root dep P
  have count:=owner_partition D
  dsimp only [D] at count
  change M.diagram.B+M.diagram.interiorSites.card=M.diagram.m at count
  rw [←whole] at count
  have pos:=Finset.card_pos.mpr (show ∃ i,i∈deepSites D.center from
    ⟨M.root.val,Finset.mem_sdiff.mpr ⟨M.root.property,M.deep⟩⟩)
  obtain ⟨z,single⟩:=Finset.card_eq_one.mp (show (deepSites D.center).card=1 by omega)
  exact singles M hb P h.le single

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneDeep
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram LongCells.Double
open DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice (wrapOwner front right mirrorLeg rowCheck)

/-- The tight chart keeps the common four-rod shell slots. Original root
shell 32 is site 33 and its circumcenter 33 is site 32. Site 34 is free.
The left SSO starts at the previous shell in the tight source order. -/
def left (k : ℕ) : Tri := (36,wrapOwner k,35)
def faces (k : ℕ) : List Tri := [(16,17,18),(16,18,33)]++front k++[left k,right k]
def firstMirror : Vec := [(pin 1,1),(own 2,1),(own 0,-1),(own 1,-1)]
def secondMirror : Vec := [(pin 2,1),(own 0,1),(own 1,-1),(own 2,-1)]

def legs (k : ℕ) : List Vec :=
  pinRods.map Prod.snd++[firstMirror,secondMirror]++faceRods 32 (16,18,33)++
    (List.range 3).map (fun j=>mirrorLeg (k+j))++faceRods 38 (left k)++faceRods 39 (right k)

def charges (k : ℕ) : List Charge :=
  (legs k).map chargeRod++(List.range 16).map chargePin++
  (pinRods.drop 1).map (fun p=>⟨formRod p.2++neg (formRod (distVec 0 16)),0,0,true⟩)++
  (List.range 16).map (fun i=>⟨diag (own i)++neg (diag (pin 0)),0,-1,false⟩)++
  [⟨cycle own,0,42*triCap,false⟩,⟨cycle own++neg ((faces k).flatMap triangle),0,35*triCap,false⟩,
   ⟨neg (cycle own++neg ((faces k).flatMap triangle)),0,0,false⟩]++
  (faces k).map (fun f=>⟨neg (triangle f),0,0,false⟩)

def paidCheck (k : ℕ) := rowCheck (charges k)

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice
open DiskCovering.Geometry.Basic (length)

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨985, #[⟨985, r"0^8S*009Tt9~u[AMJOdA03$-~0^RG:KynxXWYBmGYv[70#hY[mZ96hRc2Jm.0=3m%C~SmLJ3jo=xw[GN8~srv/~?U~IV6/hq=y4[x-g-]H2?#eZK//*L9g7DvWQCnrxFE,k14fFTO+YFZpln&Hy?x+,V:w+@/^dELMkHDeZ[QgNX?!3lUe5i1,BqPBUw;(yv7gFZ(?,&TJT[u.~4L;?%]^qNwc5OdkINYog1Oxi6?;opr;[KsO^C0Z~K[JePy32udsVkOT_DI0.jfzvAg~!*MjS;]r-*A2B=?C)f!hbCIAG$Ay6.b.O@TacHD=n5Ni]=Gf591)4CF@gIXNm4*,II3!BWhMIEH&e#?.Q!q7i9=DOVKsR,%P858M7a9(EOgkJ!u$aWw*,A+]rr=!]&+H/:LZf5Hg?5oE:/*![X,Y~5U63a-?(Qp@.8+$5WJu]^!$ih4=3$992/IHFJHV-kqbKI8;/JrEP;&=R@t4.HpqxL]S;,JDwK[4KB[:YQXJN5Y%#[)&n+ewEE,yVt.z&,ZjfN_n%##x0_.cWmn2CJI1D4Gue2sM~;sg(G54*],DxaIT2rgjZ#rcxem?Kj*,4q4l%kQIetf8C!_QS..BJWf~Pa#iV5uCY/A[BDRLQfIpK3J;f2tH7q0yAXgu4Nd9-pooM5C]v95A5@ldGI0rKJ!:$yqCVpcae;LfqZcc/jD?Hw9OxXhB2sX%!7GGkh#f%:EKs]Bw9XbRQ_^fa;)4Bp-vN8,IJxLu;DgaS*(8uK.XJcaUyvcT$S:a:$[g!q11h!v&%iO)V_/^UjhY6hK+X@,hm@/4*iaoM7mUE8jauHKfF(IM%]7/U7p4R,)e/=P&4dTjt,jMwN&*I^1lN!pD&@asfFRWqzQ(cQvFgDL1RBVUQ3zx#4MzLr0E1MdY=p_[X3xq25NjBsB+pR5Y8y)lhF,x!*OKXSrh6mVU%3!@i&(g+&C/u(?OC~vK(Qn~7#*6P2nD~Y[/KP]%J$W]aA2~jc7^KtkJRG@du9B^Mi*fp6TEz*H1ck.%15MXRss!Q).?EM:m/0kjoCSor,JHAjozy@up_uPx:NHv;ZADjBY/Kg5fLPLWo~%]y7x-69ik9[1nwe5xSCmprN=BRvr;))$Z.OcbET.NnQz%rLXXCWO8ahC]tM6VeM6$N!-+Y?!j;LpmO7U+3Cck7AP]Po4[s-YApnC]yQaWQSqKCg.tj/7oi],H;]dmM,f;oCeaekSMuQ^o.^=+V$Oy:P&_8QDLr_FI8G[hh*@w7xTbwB+=l5lSs6_,k.[LjY#Es0SUtu]vbJNpr:aVCvL?Iu4v_;(,Ah1!aWEU~Md@EqW@&CW]h~^E.IXfJjIlOX,i)@GYP%Fk2[vmce-]23%R@6*OQBK~uN9GG*0f0@3Ka6OTn)X:BHL?#3e%dGybtdr?Cs~yJIO-Eu0L[NW1RB1vOO4n#.ZZyjgILyq2tI];PQB&x0S2gRHbZ.1($7p,Al5bK5Iv#5zFv$[ti8psuQ8xkJAevfr;IH@%n=,/hL6Y)@LYUs(6C5a3yD2E+S9J^):R!:TYN4~++fSFzo8[@;:1ydhiXKErp,cm-XQ1.L8wtEV^VL,wH]kiCosQ]U6*9tI#$6LeMS*+4rR+jL$c8l55W*R;#;Zg4l[-YlEDwL!XJQ%s4B9&)tq*n=EZ1@hLiZT2VmE7G3[2Tn/smBNX[a[)c[m(dHv~9U],&=Q#7&9.!w4LZB*b/!QxWo4O0J3Zw[b45Noh%mMIh.0E1PtJ[@lycg=[FSjW=9E:KmpL5QTz@DqktdR(Bx84*o:cYZ[Mb8iw18MwKe]b(U5xK$dG?oy^=udxULq4p[tH#GZ^l:8&XBzZXGv[E+^i0*oC+dWf7v[BOnwR1c8q~jizO0#8]?.Rz~.XHN%kyqW/$nRa@nDll;cGHwC9xy&li-lqHrCPjT+NCPo!E75TZANS4fc?xcN?89oK,RY-[H2X;Q(K8dbeq_7p!#x@N^Rj+V]JMp3xW(q8ojdt$2d3ydSVvLSk~C2IR$[&r67,)5Na_g-fElwx=*a54P#pHk(3+))wm$8%iHdX?4#6hq!0i)G@_ujMn4q@m0W/m:R4RTt3,+:14[Kh)&.sE#;6a+BozE$2,v=%=xt!/VtHgtYK5+sseJ22tm_Y5wm?RRFz&?dg4Ow#3Tv2Mun~47W!~=pvi@(J!N)oGJ9!TeqBbG!0S~O#A9&ev/,n9tF7TbG8uq2m]N%XsVAg:=W8v-6D2]LO/N]j4,&mmvFF(C16bjGyN=kLsT&e^tss(lmG-K--L8=Qo*P-,B0u6h&5fvnaAP]S+/4hEDZiDca3Ap,r#mW.1C]2r3#d[7gUCWdvBO(oMk6:Xa.F0c,N5a*~ciM&sjB_Jo.b-PQ9+l6Qk/Tj^NB*LmakEdsnNPt4a!W__1Qc+BM-@-/:9f?0eZ-3%BaJYdD$T.m)r.WtkyNbDMN?++y#=D.-=$,!,3/oomu@MRdE*3p2.7Yn%KodyovZq,OcuN1[u#!p*L:*#t#4A)5z&BwpDu,HH[P5ngWn_td/F.lu(zM%WS3l/#BcX67mploe+CXDa0oSf8]A%KzhvLQ0S2+HU(It1t-,YNT*AOXQ45Cijcx&RXmAKMXA;!PZ@C!zZrX7#lQiqg0zJ,xTvRAx=&m6=L4IRSqhThptPpT?ae[F%](!/iyXP);lKb3;1D_cIjMb@*0S2ISdpEbPKFi73ITXXPVRj73*eki~E+EFm$jz5_j-@o3AU@8ghq!H?wp+-PUZ4a%p$L8VcB15GlstkK.G?d$E(DX3IGux5?t7~xxy+e)Of~:;?s9ieKj6InPh-jQ17RteW+[&5DRQj;f1SSXLIDP--7M7Ck[M;rsf(-6B#;kXwrrST:EXCGOpx~=Ot/:)N8F(=P;-t_HUgzCPmqj/jRrk.%@)jgNFg6$QAd1+dS7=hzC$yu3hj=$m:!%:oRZW1!2$(B1xGVa,x*KA0&+@#rvoh@HRXQiAe?(*$-9DkqDry=GxcFR*yL3e.B;QNNU$vJwKc=?IfMgnS9#p*1a+5gBdxdNEAcNFcD1Uvpj_eRfPo7mqdIHAz(Cfw%,Bfi5Ku6YQGA/~vz_TS&gVg=f6rbFAWIKph5^CKxOcmio?&=fLkr89y_u^gG&lqrLZljp*57lTg=A)tyV7F0Ak,u^Sgv7UN-Hns8pgK!e:6A*:/EKxm$&7S.+hETN,(?25B#3zs_3p&b;pam#m0MX0659xAAdNpMcw~m?2s5&8lQW@qCO7Qx2?#OS?erF!;KNG46gem-N;MfE5+C]mwHOX%lZVl2O55?ZOsTjELexQ1U^N2efMQx/cXqJd?UEXYuc1alak_WgI8@=G:15y-Q6K6*mZdffzdP;y#Dm7:MK9sDVk4Xa-*bptpj2yzUwJ+2C09YS%?Xb2sL0f3;z~efI+Q[ona)9xH;8mA^vVH7br_Vp)y0RA=4[rk1kM^jEFpSJ(9qfiY844A76h652q+0t_anVuPY!t4i.t5Jwskta5B-!D&HV@9SU+w%^8ScKLiLAEkD@13hoKX:z.rV=3@7~*QNGgjXJT)RTMMzR8!dGBi,YX-6F&P2w5RDkS;iIhjX:9*Il@?uHTFi?t=n:a@Zc!ZWk%oYl,N9*0,8kDCodIP/tW?o9Y%jStL2M[w#/3h)T_y-_;0wI=V.IRf^2h]qBRf+m!=^H#$*-%WWGxERSIe1RA_+T7NV+X,1*$gILzzV!4HYBvHD_VPGKCj;^d0w):pvI0PETxEhBv.pt.c&pDU3@-uyX9@E)0D+~l:K$aga[RllN/rwbH(sxDN.-3#PPSqIs0S2N!-v%/Mdfhn#Jv76z-dTtT*fP7?N,zpV9,r5GHjy9%A9O;9Vjo*CKKr-UbJG(9z8O1FHSJ0y[N;tM!L4F]2gBS:EnNS9ZaoHuzlqiqUVnO36BVEEl+7hNxl][4R0]zVXz!G]gH*rFuS6jL1RBF0nkGpIKp=q%fe_(j,0-6TdlB?Ti.BnCP=3n8bSES3K$j:=MnlD:9cy;1M]~x5kFZqU5ubh#M?[AL4V9aQ9vWdcoRsSQdZy?(-DU^_l9?!ijTGdTntli)ehNSII_t%jEz_c^@dP40Ne)vXh$#8GBB]_ziltu1fcx(puKCJEFh5@(UF[;r;O)?zZddf&-].aT[0N3JK[X[xq++ei#k:,sTH+QdqoV,:RzhZGZ:VC1WWND2a?uc.Dr,Bw[CaG;YH=-8vq1+3H1lC5QfwFI0lEXPE:tLD+~@GYExT#Zy/@/85Nh[Pi(Js)T+^LW4P#q;n&uV)mPS=Lg=A)wa4+V$+xAWV-1FvXXSlr3!GnlEZ?mBV:DP_OYyHdE*C#Af@_:IoJ=Nz:@C?!P7AsW;0u4avoO5qn/z%g4]aJ=/g6tLCux3fAmzda#xIeD+Y]A$F=)(D:L@W4#efMoC.Y%A/4HP"⟩]⟩
attribute [irreducible] payload

def bank := (DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked payload (DiskCovering.Exact.Certificate.CompactStream.readList (DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readInt))).getD []
attribute [irreducible] bank

def accepts (xs : List (List ℤ)) : Bool :=
  decide (xs.length=8) && (List.range 8).all (fun i=>paidCheck (2+i) ((xs[i]?).getD []))

set_option maxRecDepth 100000 in
theorem checked : accepts bank=true := by native_decide

theorem present (k : ℕ) (lo : 2≤k) (hi : k≤9) :
    paidCheck k ((bank[k-2]?).getD [])=true := by
  have h:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (k-2)
    (List.mem_range.mpr (by omega))
  simpa only [show 2+(k-2)=k by omega] using h

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice
end

section
namespace DiskCovering.N30.Lower.B17.Base16.Separator.SmallSide
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open scoped BigOperators
noncomputable section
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
variable {n : ℕ} [NeZero n] (hk : P.size=n) (i : Fin n) (sz : n=10 ∨ n=11)

/- For either shell chord type, the original short cap contains exactly the
intermediate shell labels in the designated clockwise interval. No deep
neighbor can attach behind it. -/
include sz in
theorem sector_of (whole : originalBlock M.root=Q M.diagram)
    (k : Fin n) (len : k=2 ∨ k=3) (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k))
    (W : ShellSide M.diagram) (base : W.base=edgeOfAdjacent edge) :
    ∀j : Fin n,vertex M P hk i j∈Classification.ThreeEdge.insideSites M.diagram W.C ↔ j∈middle k:=by
  let D:=M.diagram;let v:=vertex M P hk i
  have offRim (t : Fin P.size) : W.base.val≠{P.vertex t,P.vertex (finRotate P.size t)}:=by
    rw [base];exact chord_not_rim M P hk i sz k len edge t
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
    exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val eq)
  have nz : S.Nonempty:=⟨j,(mem j).mpr (show v j∈Classification.ThreeEdge.insideSites D W.C by change P.vertex ((i+j).cast hk.symm)∈_;rwa [h])⟩
  have flags (u : Fin n) : v u∈W.base.val ↔ u=0 ∨ u=k:=by
    rw [base];change v u∈({v 0,v k}:Finset _) ↔ _
    dsimp only [v]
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
    rw [←vertex_step M P hk i sz a]
    exact Classification.ShortCaps.original_pair D (P.consecutive_ne D.normalizedCover j) memF.1 memF.2
  have grow {a b : Fin n} (atA : a∈S) (no : ¬(b=0 ∨ b=k)) (adj : VoronoiAdjacent D.center (v a) (v b)) : b∈S:=by
    have hmem : v b∈Q D:=by classical exact (Finset.mem_filter.mp (site_mem M P hk (i+b))).1
    exact (mem _).mpr (neighbor_inside W ((mem _).mp atA) hmem (fun h=>no ((flags b).mp h)) adj)
  have c : closedAt k S:=by
    refine ⟨ends _ (Or.inl rfl),ends _ (Or.inr rfl),?_⟩
    intro a a0 ak b0 bk
    exact ⟨fun ha=>grow ha (not_or.mpr ⟨b0,bk⟩) (link a),fun hb=>grow hb (not_or.mpr ⟨a0,ak⟩) (link a).symm⟩
  have eq:=short_component sz k len S nz hcount c
  exact fun a=>(mem a).symm.trans (Iff.of_eq (congrArg (fun S : Finset (Fin n)=>a∈S) eq))

include sz in
theorem sector (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (k : Fin n) (len : k=2 ∨ k=3) (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) :
    ∃ W : ShellSide M.diagram, W.base=edgeOfAdjacent edge ∧
      ∀j : Fin n, vertex M P hk i j∈Classification.ThreeEdge.insideSites M.diagram W.C ↔ j∈middle k:=by
  have cap : ShortCapacity M.diagram:=fun {a k} C=>DiskCovering.N30.Lower.B17.Base16.Separator.AllEars.all_strata M hm (by omega) C
  obtain ⟨W,base,_⟩:=cut M P hk i sz whole (by omega) cap k len edge
  exact ⟨W,base,sector_of M P hk i sz whole k len edge W base⟩

include sz in
theorem no_spoke (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (k : Fin n) (len : k=2 ∨ k=3) (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k))
    {j : Fin n} (mid : j∈middle k) {x : Fin M.diagram.m} (dx : x∈deepSites M.diagram.center) :
    ¬VoronoiAdjacent M.diagram.center (vertex M P hk i j) x:=by
  obtain ⟨W,base,h⟩:=sector M P hk i sz hm hb whole k len edge
  intro rod
  have off : x∉W.base.val:=by
    rw [base];change x∉({vertex M P hk i 0,vertex M P hk i k}:Finset _)
    rcases Finset.mem_sdiff.mp dx with ⟨_,ns⟩
    intro mem
    rcases Finset.mem_insert.mp mem with e|e
    · exact ns (e.symm ▸ site_mem M P hk (i+0))
    · exact ns ((Finset.mem_singleton.mp e).symm ▸ site_mem M P hk (i+k))
  exact Finset.disjoint_left.mp W.empty_deep (neighbor_inside W ((h j).mpr mid) (Finset.mem_sdiff.mp dx).1 off rod) dx

end
end DiskCovering.N30.Lower.B17.Base16.Separator.SmallSide
end
