module

public import DiskCovering.N30.Lower.Classification.TwoFanCensus

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanWords
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.TwoFanJunctions DiskCovering.N30.Lower.Classification.TwoFanTours DiskCovering.N30.Lower.Classification.TwoFanCensus
open scoped Classical BigOperators Fin.NatCast
noncomputable section

/-- Cut at an edge with the other colour on both sides of the cut. The
first and last occurrences of x force both switches, so there is no gap
between them. -/
private theorem interval {α : Type*} [DecidableEq α] (k : ℕ) (c : ℕ → α) (x y : α)
    (xy : x≠y) (hzero : c 0=y) (hlast : c (k-1)=y)
    (two : ∃ a b, a<k ∧ b<k ∧ a≠b ∧ c a=x ∧ c b=x)
    (changes : ∀ a b d, 0<a → a<k → 0<b → b<k → 0<d → d<k →
      c (a-1)≠c a → c (b-1)≠c b → c (d-1)≠c d → a=b ∨ a=d ∨ b=d) :
    ∃ lo hi, 0<lo ∧ lo<hi ∧ hi+1<k ∧
      c (lo-1)≠c lo ∧ c hi≠c (hi+1) ∧
      ∀ i, i<k → (c i=x ↔ lo ≤ i ∧ i≤hi) := by
  classical
  let X := (Finset.range k).filter (fun i => c i=x)
  have mem (i : ℕ) : i∈X ↔ i<k ∧ c i=x := by simp [X]
  obtain ⟨a,b,ha,hb,hab,ha',hb'⟩ := two
  have haX := (mem a).mpr ⟨ha,ha'⟩
  have hbX := (mem b).mpr ⟨hb,hb'⟩
  let H : X.Nonempty := ⟨a,haX⟩
  let lo := X.min' H
  let hi := X.max' H
  have hlo := (mem lo).mp (X.min'_mem H)
  have hhi := (mem hi).mp (X.max'_mem H)
  have bounds (i : ℕ) (hiX : i∈X) : lo ≤ i ∧ i≤hi := ⟨X.min'_le i hiX,X.le_max' i hiX⟩
  have ab := bounds a haX
  have bb := bounds b hbX
  have loPos : 0<lo := by
    by_contra! h
    exact xy (hlo.2.symm.trans (by rwa [show lo=0 by omega]))
  have hiLt : hi+1<k := by
    by_contra! h
    have he : hi=k-1 := by omega
    exact xy (hhi.2.symm.trans (by rwa [he]))
  have loHi : lo<hi := by omega
  have before : c (lo-1)≠c lo := by
    intro he
    have h := (bounds _ ((mem _).mpr ⟨by omega,he.trans hlo.2⟩)).1
    omega
  have after : c hi≠c (hi+1) := by
    intro he
    have h := (bounds _ ((mem _).mpr ⟨hiLt,he.symm.trans hhi.2⟩)).2
    omega
  have equalStep (i : ℕ) (h1 : lo < i) (h2 : i≤hi) : c (i-1)=c i := by
    by_contra he
    have h := changes lo (hi+1) i loPos hlo.1 (by omega) hiLt (by omega) (by omega)
      before (by simpa only [Nat.add_sub_cancel] using after) he
    omega
  refine ⟨lo,hi,loPos,loHi,hiLt,before,after,?_⟩
  intro i hik
  constructor
  · intro hx
    exact bounds i ((mem i).mpr ⟨hik,hx⟩)
  · rintro ⟨hil,hih⟩
    clear hik
    induction i with
    | zero => omega
    | succ j ih =>
      by_cases he : j+1=lo
      · simpa only [he] using hlo.2
      · have h := equalStep (j+1) (by omega) hih
        exact h.symm.trans (by simpa only [Nat.add_sub_cancel] using ih (by omega) (by omega))

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}
variable {S : Spine D Q} {P : Data D.center Q} {k : ℕ} [NeZero k] (T : Tour S P k)

/-- Both monochromatic runs, their exact shared endpoints and their original
deep labels. Addition on slots is cyclic. -/
structure Word where
  start : Fin k
  length : ℕ
  two_le : 2≤length
  room : length+2≤k
  labels : ∀ j : Fin k, T.owner (start+j) = if j.val<length then S.x else S.y
  junctions :
    (site T start=S.z ∧ site T (start+(length : Fin k))=S.w) ∨
    (site T start=S.w ∧ site T (start+(length : Fin k))=S.z)

theorem install (hk : k=8 ∨ k=9) (H : DeepClosed D Q)
    (hcard : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card=11) : Nonempty (Word T) := by
  classical
  obtain ⟨⟨a,ha,hxa,hya⟩,⟨b,hb,hyb,hxb⟩⟩ := private_shell_vertices_of_closed S H
  obtain ⟨u,_,hu,hu'⟩ := private_run T hk H hcard S.deep (Or.inl ⟨rfl,rfl⟩) ha hxa hya
  obtain ⟨v,_,hv,hv'⟩ := private_run T hk H hcard (S.deep.trans (Finset.pair_comm _ _))
    (Or.inr ⟨rfl,rfl⟩) hb hyb hxb
  let pos (i : ℕ) := v+(i : Fin k)
  let c (i : ℕ) := T.owner (pos i)
  have kpos : 0<k := NeZero.pos _
  have following (i : ℕ) : finRotate k (pos i)=pos (i+1) := by
    simp only [finRotate_apply, pos, Nat.cast_add, Nat.cast_one, add_assoc]
  have prev (i : ℕ) (hi : 0 < i) : finRotate k (pos (i-1))=pos i := by
    rw [following,show i-1+1=i by omega]
  have inj (i j : ℕ) (hi : i<k) (hj : j<k) (he : pos i=pos j) : i=j := by
    have h := congrArg Fin.val (add_left_cancel (show v+(i:Fin k)=v+(j:Fin k) from he))
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using h
  have cover (t : Fin k) : pos (t-v).val=t := by
    simp only [pos,Fin.cast_val_eq_self]
    abel
  have noFixed : ∀ w : Fin k, finRotate k w≠w := by
    rcases hk with rfl | rfl <;> decide +kernel
  have y0 : c 0=S.y := by simpa [c,pos] using hv
  have yLast : c (k-1)=S.y := by
    have h : pos (k-1)=(finRotate k).symm v := (finRotate k).eq_symm_apply.mpr (by
      rw [following,show k-1+1=k by omega]
      simp [pos])
    simpa only [c,h] using hv'
  let u' := (finRotate k).symm u
  have hne : u≠u' := by
    intro h
    have e := congrArg (finRotate k) h
    exact noFixed u (e.trans ((finRotate k).apply_symm_apply u))
  have two : ∃ a b, a<k ∧ b<k ∧ a≠b ∧ c a=S.x ∧ c b=S.x := by
    refine ⟨(u-v).val,(u'-v).val,(u-v).isLt,(u'-v).isLt,?_,?_,?_⟩
    · intro h
      exact hne ((cover u).symm.trans ((congrArg pos h).trans (cover u')))
    · simpa only [c,cover] using hu
    · simpa only [c,cover,u'] using hu'
  have common (i : ℕ) (hi : 0 < i) (hs : c (i-1)≠c i) :
      site T (pos i)=S.z ∨ site T (pos i)=S.w := by
    have h1 := (owner_adjacent T (pos (i-1))).2
    rw [prev i hi] at h1
    have h2 := (owner_adjacent T (pos i)).1
    apply (common_iff S _).mp
    change T.owner (pos (i-1))≠T.owner (pos i) at hs
    rcases T.deep (pos (i-1)) with h | h <;> rcases T.deep (pos i) with e | e
    · exact False.elim (hs (h.trans e.symm))
    · exact ⟨h ▸ h1,e ▸ h2⟩
    · exact ⟨e ▸ h2,h ▸ h1⟩
    · exact False.elim (hs (h.trans e.symm))
  have changes (a b d : ℕ) (a0 : 0<a) (ak : a<k) (b0 : 0<b) (bk : b<k)
      (d0 : 0<d) (dk : d<k) (ha : c (a-1)≠c a) (hb : c (b-1)≠c b)
      (hd : c (d-1)≠c d) : a=b ∨ a=d ∨ b=d := by
    have ab (he : site T (pos a)=site T (pos b)) := inj a b ak bk (site_injective T he)
    have ad (he : site T (pos a)=site T (pos d)) := inj a d ak dk (site_injective T he)
    have bd (he : site T (pos b)=site T (pos d)) := inj b d bk dk (site_injective T he)
    rcases common a a0 ha with h|h <;> rcases common b b0 hb with e|e <;>
      rcases common d d0 hd with f|f <;> grind
  obtain ⟨lo,hi,lo0,loHi,hiK,changeL,changeR,middle⟩ :=
    interval k c S.x S.y S.xy y0 yLast two changes
  let p := hi-lo+1
  have endSlot : pos lo+(p:Fin k)=pos (hi+1) := by
    change (v+(lo:Fin k))+(p:Fin k)=v+((hi+1:ℕ):Fin k)
    rw [add_assoc,← Nat.cast_add,show lo+p=hi+1 by dsimp [p]; omega]
  refine ⟨⟨pos lo,p,by dsimp [p]; omega,by dsimp [p]; omega,?_,?_⟩⟩
  · intro j
    let q := (lo+j.val)%k
    have hmod : ((q:ℕ):Fin k)=((lo+j.val:ℕ):Fin k) := by
      apply Fin.ext
      simp only [q,Fin.val_natCast,Nat.mod_mod]
    have hslot : pos lo+j=pos q := by
      change (v+(lo:Fin k))+j=v+(q:Fin k)
      rw [hmod,Nat.cast_add,Fin.cast_val_eq_self,add_assoc]
    have jq := j.isLt
    have qlt : q<k := Nat.mod_lt _ kpos
    have window : lo≤q ∧ q≤hi ↔ j.val<p := by
      by_cases he : lo+j.val<k
      · simp only [q,Nat.mod_eq_of_lt he,p]
        omega
      · have he' : k≤lo+j.val := by omega
        have hred : lo+j.val-k<k := by omega
        simp only [q,Nat.mod_eq_sub_mod he',Nat.mod_eq_of_lt hred,p]
        omega
    rw [hslot]
    by_cases h : j.val<p
    · rw [ite_eq_left h]
      exact (middle q qlt).mpr (window.mpr h)
    · rw [ite_eq_right h]
      exact (T.deep (pos q)).resolve_left (fun hx => h (window.mp ((middle q qlt).mp hx)))
  · rw [endSlot]
    have hl := common lo lo0 changeL
    have hr := common (hi+1) (by omega) (by simpa only [Nat.add_sub_cancel] using changeR)
    have ne : site T (pos lo)≠site T (pos (hi+1)) :=
      fun e => (show lo≠hi+1 by omega) (inj _ _ (by omega) hiK (site_injective T e))
    rcases hl with hl|hl <;> rcases hr with hr|hr <;> grind

theorem physical {ρ : ℝ} (M : StrictModel ρ) (hN : M.diagram.m=M.diagram.B+11) :
    ∃ (S : Spine M.diagram (originalBlock M.root)) (P : Data M.diagram.center (originalBlock M.root)),
      (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P j)
        (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P (finRotate P.size j)))=1 ∧
      ((∃ T : Tour S P 9, Nonempty (Word T)) ∨ (∃ T : Tour S P 8, Nonempty (Word T))) := by
  obtain ⟨S,P,hw,h⟩ := DiskCovering.N30.Lower.Classification.TwoFanTours.physical M hN
  obtain ⟨_,_,_,hcard,_,_⟩ := (M.critical hN).rim
  refine ⟨S,P,hw,?_⟩
  rcases h with h | h
  · obtain ⟨T⟩ := h
    exact Or.inl ⟨T,install T (Or.inr rfl) (closed_of_interior (M.critical hN).all_interior) hcard⟩
  · obtain ⟨T⟩ := h
    exact Or.inr ⟨T,install T (Or.inl rfl) (closed_of_interior (M.critical hN).all_interior) hcard⟩

end
end DiskCovering.N30.Lower.Classification.TwoFanWords
