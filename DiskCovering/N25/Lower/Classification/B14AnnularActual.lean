module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.N25.Lower.Classification.B14AnnularRealization

@[expose] public section

/-! Apply one canonical face-price certificate directly to a numbered physical
chart. Removing a listed oriented face deducts exactly one from the remaining
area budget. -/

namespace DiskCovering.N25.Lower.Classification.B14AnnularActual
open DiskCovering.Geometry.Basic (cross length sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.N25.Lower.Classification.B14AnnularForm DiskCovering.N25.Lower.Classification.B14OrientedForm DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N25.Lower.Classification.B14FaceBudget
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (r : Row)

def reflect : Bool → Point → Point
  | false,p => p
  | true,p => (p.1,-p.2)

theorem reflect_norm (r : Bool) (a : Point) : sqNorm (reflect r a)=sqNorm a := by
  cases r <;> simp [reflect,sqNorm]

theorem reflect_dist (r : Bool) (a b : Point) : sqDist (reflect r a) (reflect r b)=sqDist a b := by
  cases r
  · rfl
  · dsimp [reflect,sqDist]
    ring

theorem reflect_cross (a b : Point) : cross (reflect true a) (reflect true b)=cross b a := by
  dsimp [reflect,cross]; ring

def movedSwitch (reverse : Bool) (index : I ≃ Fin C.boundary.count) : I ≃ Fin C.boundary.count :=
  if reverse then (finRotate 14).trans index else index

private theorem next14 (i : I) : finRotate 14 i=i+1 := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  rfl

structure Chart where
  index : I ≃ Fin C.boundary.count
  reverse : Bool
  next : ∀ i,if reverse then C.boundary.next (index (i+1))=index i else index (i+1)=C.boundary.next (index i)
  site : V → Fin C.m
  point : V → Point
  switch_at : ∀ i,point (Z i)=reflect reverse (C.boundary.switch (movedSwitch C reverse index i))
  owner_at : ∀ i,point (O i)=reflect reverse (C.center (C.boundary.owner (index i)))
  face : Face → VoronoiFace C.center
  vertices : ∀ f∈r.band++r.core,∀ v∈[f.a,f.b,f.c],site v∈(face f).val
  at_center : ∀ f∈r.band++r.core,∀ v∈[f.a,f.b,f.c],point v=reflect reverse (C.center (site v))
  positive : ∀ f∈active r,if reverse then
    0<orient (C.center (site f.c)) (C.center (site f.b)) (C.center (site f.a))
    else 0<orient (C.center (site f.a)) (C.center (site f.b)) (C.center (site f.c))
  distinct : ((active r).map face).Nodup

variable {C r} (X : Chart C r)

theorem terms (p : V → Point) (v : I → V) (g : Fin C.boundary.count → Point)
    (reverse : Bool) (index : I ≃ Fin C.boundary.count)
    (next : ∀i,if reverse then C.boundary.next (index (i+1))=index i else index (i+1)=C.boundary.next (index i))
    (hh : ∀ i,p (v i)=reflect reverse (g (index i))) :
    eval p (cycle v)=DiskCovering.Energy.Analytic.CircleAnchorArea.area C.boundary.next g := by
  rw [cycle_eval]
  dsimp only [DiskCovering.Energy.Analytic.CircleAnchorArea.area]
  apply congrArg ((1/2:ℝ)*·)
  cases reverse
  · simp only [Bool.false_eq_true,ite_false] at next
    simp only [hh,reflect,next]
    exact Equiv.sum_comp index (fun i => cross (g i) (g (C.boundary.next i)))
  · simp only [ite_true] at next
    simp only [hh,reflect_cross]
    calc
      _ = ∑ i:I,cross (g (index (i+1))) (g (C.boundary.next (index (i+1)))) := by
        apply Finset.sum_congr rfl; intro i _; rw [next]
      _ = _ := by simpa only [Equiv.trans_apply,next14] using
        (Equiv.sum_comp ((finRotate 14).trans index) (fun i => cross (g i) (g (C.boundary.next i))))

theorem outer_total : eval X.point (cycle O)=∑ f:VoronoiFace C.center,faceArea C f := by
  rw [sum_all]
  exact terms X.point O _ X.reverse X.index X.next X.owner_at

theorem start_area : eval X.point (cycle Z)=DiskCovering.Energy.Analytic.CircleAnchorArea.area C.boundary.next
    (fun i => boundaryPoint (C.boundary.turns i.castSucc)) := by
  have nx (i:I) : if X.reverse then
      C.boundary.next (movedSwitch C X.reverse X.index (i+1))=movedSwitch C X.reverse X.index i
      else movedSwitch C X.reverse X.index (i+1)=C.boundary.next (movedSwitch C X.reverse X.index i) := by
    cases hr : X.reverse
    · simpa only [movedSwitch,hr,Bool.false_eq_true,ite_false] using X.next i
    · simpa only [movedSwitch,hr,ite_true,Equiv.trans_apply,next14] using X.next (i+1)
  rw [terms X.point Z _ X.reverse _ nx X.switch_at]
  dsimp only [DiskCovering.Energy.Analytic.CircleAnchorArea.area]
  apply congrArg ((1/2:ℝ)*·)
  simp only [C.boundary.switch_eq_next_start,C.boundary_next_eq_rotate]
  exact Equiv.sum_comp (finRotate C.boundary.count) (fun i =>
    cross (boundaryPoint (C.boundary.turns i.castSucc))
      (boundaryPoint (C.boundary.turns (finRotate C.boundary.count i).castSucc)))

private theorem named_triangle (f : VoronoiFace C.center) (a b c : Fin C.m)
    (ha : a∈f.val) (hb : b∈f.val) (hc : c∈f.val)
    (hp : 0<orient (C.center a) (C.center b) (C.center c)) :
    triple (C.center a) (C.center b) (C.center c)=faceArea C f := by
  have diff₁ : a≠b := by intro h; rw [h] at hp; simp [orient,cross,vsub] at hp
  have diff₂ : a≠c := by intro h; rw [h] at hp; simp [orient,cross,vsub] at hp
  have diff₃ : b≠c := by intro h; rw [h] at hp; simp [orient,cross,vsub] at hp; linarith
  exact (named C f diff₁ diff₂ diff₃ ha hb hc hp).symm

private theorem active_sub (f : Face) (hf : f∈active r) : f∈r.band++r.core := by
  dsimp only [active] at hf
  split at hf
  · exact List.mem_append_left _ hf
  · exact hf

theorem one_face (f : Face) (hactive : f∈active r) : eval X.point f.area=faceArea C (X.face f) := by
  have hf := active_sub f hactive
  have hp := X.positive f hactive
  rw [B14AnnularForm.Face.area_eval,X.at_center f hf f.a (by simp),X.at_center f hf f.b (by simp),
    X.at_center f hf f.c (by simp)]
  have hm (v) (hv : v=f.a ∨ v=f.b ∨ v=f.c) : X.site v∈(X.face f).val := by
    exact X.vertices f hf v (by simpa using hv)
  cases hr : X.reverse
  · simp only [hr,Bool.false_eq_true,ite_false] at hp
    exact named_triangle _ _ _ _ (hm _ (by simp)) (hm _ (by simp)) (hm _ (by simp)) hp
  · simp only [hr,ite_true] at hp
    have h := named_triangle (X.face f) _ _ _ (hm f.c (by simp)) (hm f.b (by simp)) (hm f.a (by simp)) hp
    rw [←h]
    simp only [triple,reflect_cross]
    ring

private theorem removed_sum (faces : List Face) (sub : ∀ f∈faces,f∈active r) :
    eval X.point (faces.flatMap B14AnnularForm.Face.area)=((faces.map X.face).map (faceArea C)).sum := by
  induction faces with
  | nil => simp [eval]
  | cons f rem ih =>
    simp only [List.flatMap_cons,eval_append,List.map_cons,List.sum_cons]
    rw [one_face X f (sub f (by simp)),ih (fun t ht => sub t (by simp [ht]))]

theorem complement (hcount : (Finset.univ : Finset (VoronoiFace C.center)).card=34)
    (hu : ∀ f,faceArea C f≤(cap:ℝ)) (faces : List Face) (sub : ∀ f∈faces,f∈active r)
    (nd : (faces.map X.face).Nodup) : eval X.point (remaining faces) ≤ (34-(faces.length:ℝ))*(cap:ℝ) := by
  let F := (faces.map X.face).toFinset
  have cardF : F.card=faces.length := (List.toFinset_card_of_nodup nd).trans (List.length_map ..)
  let A := (Finset.univ : Finset (VoronoiFace C.center))\F
  have part : (∑ f∈A,faceArea C f)=(∑ f,faceArea C f)-∑ f∈F,faceArea C f :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ F)
  have bound := Finset.sum_le_sum (s:=A) (fun f _ => hu f)
  have size : faces.length≤34 := by
    have cut := Finset.card_le_card (Finset.subset_univ F)
    rwa [cardF,hcount] at cut
  have cardA : (A.card:ℝ)=34-(faces.length:ℝ) := by
    simp only [A,Finset.card_sdiff_of_subset (Finset.subset_univ F),cardF,hcount,
      Nat.cast_sub size,Nat.cast_ofNat]
  rw [Finset.sum_const,nsmul_eq_mul,cardA,part] at bound
  rw [remaining,eval_append,eval_scale,Rat.cast_neg,Rat.cast_one,outer_total X,removed_sum X faces sub]
  have re : ((faces.map X.face).map (faceArea C)).sum=∑ f∈F,faceArea C f :=
    (List.sum_toFinset (faceArea C) nd).symm
  rw [re]
  linarith only [bound]

theorem realized {r : Row} (X : Chart C r) (ok : DiskCovering.N25.Lower.Classification.B14AnnularForm.check r=true)
    (hcount : (Finset.univ : Finset (VoronoiFace C.center)).card=34)
    (hu : ∀ f,faceArea C f≤(cap:ℝ)) (x : Item 39) (hx : x∈items r) : B14OrientedForm.Item.Realized X.point x := by
  have format := (Bool.and_eq_true_iff.mp ok).1
  have fs := (Bool.and_eq_true_iff.mp format).2
  have ss := (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp format).1)).2
  simp only [items,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with ((⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | ⟨f,hf,rfl⟩) | h
  · let p := price r.first[i.val]!
    let q := price r.last[i.val]!
    have totalQ : 0≤p+q := of_decide_eq_true (List.all_eq_true.mp ss i (by simp))
    have total : 0≤(p:ℝ)+(q:ℝ) := by exact_mod_cast totalQ
    have cmp := mul_le_mul_of_nonneg_left (radiusCap C) total
    simp only [B14OrientedForm.Item.Realized,switchItem,Bool.false_eq_true,ite_false,eval,B14OrientedForm.Atom.eval,X.switch_at,
      X.owner_at,reflect_dist,add_zero,Rat.cast_mul,Rat.cast_add,Rat.cast_pow]
    change (p:ℝ)*_+(q:ℝ)*_≤((p:ℝ)+(q:ℝ))*(U:ℝ)^2
    apply le_trans _ cmp
    cases hr : X.reverse
    · have hn := X.next i
      simp only [hr,Bool.false_eq_true,ite_false] at hn
      simp only [movedSwitch,Bool.false_eq_true,ite_false,hn]
      exact DiskCovering.N25.Lower.Classification.B14Exclusion.switch_price_bound C (X.index i) _ _ total
    · have hn := X.next i
      simp only [hr,ite_true] at hn
      simp only [movedSwitch,ite_true,Equiv.trans_apply,next14]
      have h := DiskCovering.N25.Lower.Classification.B14Exclusion.switch_price_bound C (X.index (i+1)) (q:ℝ) (p:ℝ) (by linarith)
      rw [hn] at h
      linarith only [h]
  · simp [B14OrientedForm.Item.Realized,normItem,eval,B14OrientedForm.Atom.eval,X.switch_at,reflect_norm,C.boundary.switch_unit]
  · have member : f∈r.band++r.core := List.mem_append.mpr hf
    have H := B14AnnularForm.Face.realized C f (List.all_eq_true.mp fs f member) (fun v=>C.center (X.site v)) X.site (X.face f)
      (fun _ _=>rfl)
    have map_eval : eval X.point f.item.terms=eval (fun v => C.center (X.site v)) f.item.terms := by
      simp only [B14AnnularForm.Face.item,eval,B14OrientedForm.Atom.eval,X.at_center f member f.a (by simp),
        X.at_center f member f.b (by simp),X.at_center f member f.c (by simp),reflect_dist]
    change eval X.point f.item.terms≤(f.item.bound:ℝ)
    rw [map_eval]
    apply H
    exact X.vertices f member
  · have band_sub (f : Face) (hf : f∈r.band) : f∈active r := by
      dsimp only [active]
      split
      · exact hf
      · exact List.mem_append_left _ hf
    have leftN : (r.band.map X.face).Nodup := by
      have hN := X.distinct
      dsimp only [active] at hN
      split at hN
      · exact hN
      · rw [List.map_append] at hN
        exact (List.nodup_append'.mp hN).1
    rcases h with rfl | rfl | rfl
    · simpa [B14OrientedForm.Item.Realized,areaItem] using complement X hcount hu [] (by simp) (by simp)
    · simpa [B14OrientedForm.Item.Realized,areaItem] using complement X hcount hu r.band band_sub leftN
    · simpa [B14OrientedForm.Item.Realized,areaItem] using complement X hcount hu (active r) (fun _ h=>h) X.distinct

private theorem switch_next (i:I) : if X.reverse then
    C.boundary.next (movedSwitch C X.reverse X.index (i+1))=movedSwitch C X.reverse X.index i
    else movedSwitch C X.reverse X.index (i+1)=C.boundary.next (movedSwitch C X.reverse X.index i) := by
  cases hr : X.reverse
  · simpa only [movedSwitch,hr,Bool.false_eq_true,ite_false] using X.next i
  · simpa only [movedSwitch,hr,ite_true,Equiv.trans_apply,next14] using X.next (i+1)

theorem switch_chords : eval X.point chords=(1/5:ℝ)*∑ i,
    sqDist (C.boundary.switch i) (C.boundary.switch (C.boundary.next i)) := by
  rw [chords_eval]
  apply congrArg ((1/5:ℝ)*·)
  simp only [X.switch_at,reflect_dist]
  cases hr : X.reverse
  · let e := movedSwitch C false X.index
    have hn (i:I) : e (i+1)=C.boundary.next (e i) := by
      simpa only [e,hr,Bool.false_eq_true,ite_false] using switch_next X i
    change (∑i:I,sqDist (C.boundary.switch (e i)) (C.boundary.switch (e (i+1))))=_
    simp only [hn]
    exact Equiv.sum_comp e
      (fun i => sqDist (C.boundary.switch i) (C.boundary.switch (C.boundary.next i)))
  · let e := movedSwitch C true X.index
    have hn (i:I) : C.boundary.next (e (i+1))=e i := by
      simpa only [e,hr,ite_true] using switch_next X i
    change (∑i:I,sqDist (C.boundary.switch (e i)) (C.boundary.switch (e (i+1))))=_
    calc
      _ = ∑i:I,sqDist (C.boundary.switch (e (i+1))) (C.boundary.switch (C.boundary.next (e (i+1)))) := by
        apply Finset.sum_congr rfl; intro i _; rw [hn,sqDist_swap]
      _ = _ := by simpa only [Equiv.trans_apply,next14] using
        (Equiv.sum_comp ((finRotate 14).trans e) (fun i=>sqDist (C.boundary.switch i) (C.boundary.switch (C.boundary.next i))))

include X in
theorem impossible (ok : DiskCovering.N25.Lower.Classification.B14AnnularForm.check r = true)
    (hcount : (Finset.univ : Finset (VoronoiFace C.center)).card=34)
    (hu : ∀ f,faceArea C f≤(cap:ℝ))
    (energy : (359/100:ℝ)<∑ i,(cross (C.boundary.switch i) (C.boundary.switch (C.boundary.next i))/2+
      sqDist (C.boundary.switch i) (C.boundary.switch (C.boundary.next i))/5))
    (hl : (floorArea:ℝ)<DiskCovering.Energy.Analytic.CircleAnchorArea.area C.boundary.next (fun i => boundaryPoint (C.boundary.turns i.castSucc))) : False := by
  have bound := budget_sound (objective r) (items r) (lowerTarget r) (Bool.and_eq_true_iff.mp ok).2 X.point
    (realized X ok hcount hu)
  cases hr : r.energetic
  · simp only [objective,lowerTarget,hr,Bool.false_eq_true,ite_false,start_area X] at bound
    exact (not_lt_of_ge hl.le) bound
  · simp only [objective,lowerTarget,hr,ite_true,eval_append,switch_chords X] at bound
    have sa : eval X.point (cycle Z)=DiskCovering.Energy.Analytic.CircleAnchorArea.area C.boundary.next C.boundary.switch :=
      terms X.point Z _ X.reverse _ (switch_next X) X.switch_at
    rw [sa] at bound
    simp only [DiskCovering.Energy.Analytic.CircleAnchorArea.area,Finset.sum_add_distrib,div_eq_mul_inv,
      ←Finset.sum_mul] at bound energy
    linarith only [bound,energy]

end
end DiskCovering.N25.Lower.Classification.B14AnnularActual
