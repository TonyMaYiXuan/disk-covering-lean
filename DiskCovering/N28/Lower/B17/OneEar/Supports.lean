module

public import DiskCovering.N28.Lower.B17.OneEar.Moment
public import DiskCovering.N28.Lower.Classification.ClippedAnnulus
meta import DiskCovering.N28.Lower.B17.OneEar.Moment

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Moment
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralRootBlock
open Classification.ActualCentral B16.Classification.ActualCentral Classification.AnnularReading
open B16.OwnerCaps.Radial (rad)
open DiskCovering.N28.Lower.B17.FanSpan (rotate)
open Classification.OuterEar.ClippedAnnulus (run raw cutOffset)
open Minimality.TwoSideCapacity (value)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {Q : originalBlock A.root=Geometry.Rod.TwoLayerBoundaryCount.interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

private theorem split (w : List Nat) (hs : w.sum=17) {n j m : Nat}
    (_hn : n<w.length) (_hj : j<w.length) (h₁ : (w.take n).sum<m) (h₂ : m<(w.take (n+1)).sum) :
    Fin.ofNat 17 (w.take (j+1)).sum≠Fin.ofNat 17 m :=by
  have all (i : Nat) : (w.take i).sum≤17:=by
    have e:=congrArg List.sum (List.take_append_drop i w)
    rw [List.sum_append,hs] at e; omega
  have a:=all (n+1); have b:=all (j+1)
  have diff : (w.take (j+1)).sum≠m:=by
    by_cases le:j<n
    · have :=List.monotone_sum_take w (show j+1≤n by omega)
      dsimp only at this
      omega
    · have :=List.monotone_sum_take w (show n+1≤j+1 by omega)
      dsimp only at this
      omega
  intro eq
  have e:=congrArg Fin.val eq
  change (w.take (j+1)).sum%17=m%17 at e
  omega

/-- The middle vertex of the clipped ear is not an original SSO supporter. -/
theorem no_tip (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1)
    (h10 : A.rim.size=10) (i : Fin A.rim.size) : A.supportOwner i≠C.next T.start :=by
  let S:=Classification.AnnularReading.around h10 ⟨0,by omega⟩ false
  obtain ⟨O,H⟩:=Classification.OuterEar.ClippedAnnulus.actual_faces T S h17 (by decide)
  obtain ⟨n,eq,tip,_⟩:=Classification.OuterEar.ClippedAnnulus.ear_positions T S H
  let w:=raw T S
  let j:=S.map.symm i
  let m:=run T S n+cutOffset T false+1
  have hi (c : Fin 10):c.val<w.length:=by simpa only [w, raw, List.length_ofFn] using c.isLt
  have endAt (c : Fin 10):(w.take (c.val+1)).sum=run T S c+T.advances (S.map c):=by
    rw [List.take_succ_eq_append_getElem (hi c),List.sum_append,List.sum_singleton]
    change (w.take c.val).sum + w[c.val] = (w.take c.val).sum + T.advances (S.map c)
    simp only [w, raw, List.getElem_ofFn]
  have hs : w.sum = 17 := by
    simp only [w, raw, List.sum_ofFn]
    rw [S.map.sum_comp, T.total one, h17]
  have lim:=T.cut.2.isLt
  have u : (w.take n.val).sum<m:=by dsimp [m,run,w]; omega
  have v : m<(w.take (n.val+1)).sum:=by
    rw [endAt,eq]
    dsimp [m,cutOffset,Classification.OuterEar.Reading.advances]
    simp only [ite_true]
    omega
  have avoid:=split w hs (hi n) (hi j) u v
  rw [endAt] at avoid
  have atJ:=H.support j
  have ie:S.edge j=i:=by simp [Classification.AnnularReading.Reading.edge,j]
  rw [ie] at atJ
  change O.map (Fin.ofNat 17 m)=C.next T.start at tip
  intro hit
  have owner:C.owner (A.supportOwner i)=A.rim.support i:=by rw [A.supportOwner_eq]
  exact avoid (O.map.injective (C.owner_injective (atJ.symm.trans (owner.symm.trans (congrArg C.owner (hit.trans tip.symm))))))

def keep (J : Finset (Fin 10)):=Finset.univ.filter (fun i : Fin 10=>i-1∉J)
private def prev (J : Finset (Fin 10)) (i : Fin 10):=if i-1∈J then i-1 else i
private theorem reaches : ∀ J : Finset (Fin 10), J.card<10 → ∀ i : Fin 10,(prev J)^[10] i∈keep J :=by native_decide

private theorem preserved (o : Fin 10→Fin 17) (J : Finset (Fin 10)) (small:J.card<10)
    (joins : ∀ i∈J,o i=o (i+1)) : (keep J).image o=Finset.univ.image o :=by
  apply Finset.Subset.antisymm (Finset.image_mono (f := o) (Finset.subset_univ _))
  intro x hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
  have same (k : Fin 10):o (prev J k)=o k:=by
    by_cases member:k-1∈J
    · simpa [prev,member] using joins (k-1) member
    · simp [prev,member]
  have stable (n : Nat) : o ((prev J)^[n] i)=o i:=by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [Function.iterate_succ_apply',same,ih]
  exact Finset.mem_image.mpr ⟨_,reaches J small i,stable 10⟩

def clipped (x : ℝ):=max 0 (min (limit:ℝ) (x^2-(base:ℝ)^2))

private theorem minimum (hn : NormalizedCover d upperRadius) (i : Fin C.count) : (base:ℝ)≤rad C i :=by
  have real:=Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hn.covering (C.owner_boundary i)
  have U:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  apply (le_div_iff₀ U).mpr
  have eq:(base:ℝ)*upperRadius=1-upperRadius:=by norm_num [base,upperRadius,upperRadiusQ]
  linarith only [eq,real]

def kept := (Finset.univ : Finset (Fin 17)).erase 1
def observed {rev : Bool} (S : Reading 10 A.rim.size rev) (h17 : C.count=17) (i : Fin 10) :
    Fin 17:=(rotate h17 T.start).symm (A.supportOwner (S.edge i))

def normSum (o : Fin 10→Fin 17) (J : Finset (Fin 10)) (s : Fin 17→ℝ):ℝ:=
  (∑ i∈keep J,(s (o i))^2)+(10-((keep J).card:ℝ))*(base:ℝ)^2

private theorem count_pay (o : Fin 10→Fin 17) (s : Fin 17→ℝ) (J : Finset (Fin 10))
    (minS : ∀ t,(base:ℝ)≤s t) (ret : ∀ i,o i∈kept)
    (sm : J.card<10) (joins : ∀ i∈J,o i=o (i+1)) :
    10*(base:ℝ)^2+∑ i∈kept,clipped (s i)-
      (16-((Finset.univ.image o).card:ℝ))*(limit:ℝ)≤normSum o J s :=by
  let K:=Finset.univ.image o
  have sub : K⊆kept:=by intro i hi; obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hi; exact ret j
  have p0 (i) : 0≤clipped (s i):=le_max_left _ _
  have h (i) : clipped (s i)≤(s i)^2-(base:ℝ)^2:=max_le
    (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num [base,upperRadiusQ]) (minS i) 2)) (min_le_right _ _)
  have cap (i):clipped (s i)≤(limit:ℝ):=max_le (by norm_num [limit]) (min_le_left _ _)
  have others:=Finset.sum_le_sum (s:=kept\K) (fun i _=>cap i)
  rw [Finset.sum_const,nsmul_eq_mul] at others
  have count:(kept\K).card+K.card=16:=by simpa [kept] using Finset.card_sdiff_add_card_eq_card sub
  have sizes : ((kept\K).card:ℝ)=16-(K.card:ℝ):=eq_sub_of_add_eq (by exact_mod_cast count)
  rw [sizes] at others
  have splits:=Finset.sum_sdiff (f:=fun i=>clipped (s i)) sub
  have image_bound (L : Finset (Fin 10)) :
      (∑ i∈L.image o,clipped (s i))≤∑ k∈L,clipped (s (o k)):=by
    induction L using Finset.induction_on with
    | empty=>simp
    | @insert k L fresh ih=>
      rw [Finset.image_insert,Finset.sum_insert fresh]
      by_cases present:o k∈L.image o
      · rw [Finset.insert_eq_of_mem present]
        exact ih.trans (le_add_of_nonneg_left (p0 _))
      · rw [Finset.sum_insert present]
        exact add_le_add_right ih _
  have weighted:=image_bound (keep J)
  rw [preserved o J sm joins] at weighted
  have sum:=Finset.sum_le_sum (s:=keep J) (fun i _=>h (o i))
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at sum
  change _+(∑ i∈K,clipped (s i))=_ at splits
  change (∑ i∈K,clipped (s i))≤_ at weighted
  change 10*(base:ℝ)^2+_-(16-(K.card:ℝ))*(limit:ℝ)≤_
  unfold normSum
  linarith only [sum,weighted,others,splits]

def cutoff (s : Nat):ℚ:=245225/100000-(162/1000)*s

/-- Original moment relation for every subset of repeated adjacent supports.
The clipped ear tip contributes no debit to the distinct-support count. -/
theorem adjusted (h17 : C.count=17) (h10 : A.rim.size=10) (one : Fintype.card (OwnerFace d)=1)
    (hn : NormalizedCover d upperRadius) {rev : Bool} (S : Reading 10 A.rim.size rev)
    (J : Finset (Fin 10)) (sm:J.card<10) (joins : ∀ i∈J,A.supportOwner (S.edge i)=A.supportOwner (S.edge (i+1))) :
    let o:=observed T S h17
    let s:=fun i=>rad C (rotate h17 T.start i)
    (∑ f∈unpaid T h17 hn,(Minimality.OwnerEdgeTax.A-value f))-(mu:ℝ)*(normSum o J s-130)<
       (cutoff (Finset.univ.image o).card:ℝ) :=by
  let o:=observed T S h17
  let s:=fun i=>rad C (rotate h17 T.start i)
  have ret (i):o i∈kept:=by
    apply Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro atOne
    have same:=congrArg (rotate h17 T.start) atOne
    have e : rotate h17 T.start (o i)=A.supportOwner (S.edge i):=(rotate h17 T.start).apply_symm_apply _
    rw [e] at same
    have pos:rotate h17 T.start 1=C.next T.start:=
      (DiskCovering.N28.Lower.B17.FanSpan.rotate_next h17 T.start 0).symm.trans (congrArg C.next (rotate_zero h17 T.start))
    exact no_tip T h17 one h10 _ (same.trans pos)
  have less:=retained_budget T h17 one hn
  have count:=count_pay o s J (fun i=>minimum hn _) ret sm (fun i hi=>congrArg (rotate h17 T.start).symm (joins i hi))
  let n:=(Finset.univ.image o).card
  have total : 2*retained (fun i=>bonus (s i))=(mu:ℝ)*∑ i∈kept,clipped (s i):=by
    unfold retained bonus clipped kept
    rw [←Finset.mul_sum]; ring
  change _< -(880112/10^6)+2*retained (fun i=>bonus (s i)) at less
  rw [total] at less
  have paid:=mul_le_mul_of_nonneg_left count (show (0:ℝ)≤mu by norm_num [mu])
  have arithmetic : -(880112/10^6)-(mu:ℝ)*(10*(base:ℝ)^2-(16-(n:ℝ))*(limit:ℝ)-130)<(cutoff n:ℝ):=by
    have lower : (343016962/100000000 : ℝ) ≤ (base : ℝ) := by norm_num [base, upperRadiusQ]
    have square := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 343016962/100000000) lower 2
    simp only [cutoff, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    norm_num only [mu, limit, Rat.cast_div, Rat.cast_ofNat]
    norm_num at square
    linarith only [square]
  change _-(mu:ℝ)*(normSum o J s-130)<(cutoff n:ℝ)
  dsimp only [n] at arithmetic
  nlinarith only [paid,less,arithmetic]

end
end DiskCovering.N28.Lower.B17.OneEar.Moment
