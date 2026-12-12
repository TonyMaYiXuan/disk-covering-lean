module

public import DiskCovering.N30.Lower.B18.OriginalEarsCaps
meta import DiskCovering.N30.Lower.B18.OriginalEarsCaps

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- The first four-owner interval starts at zero. The three vertices of an
outside face miss both intermediate owners. Compare only its relative start,
width and relative middle vertex. -/
private theorem disjoint0 : ∀ (s : I) (k t : Fin 4),2≤k.val → 0<t.val → t.val<k.val →
    (∀ v∈({s,s+Fin.ofNat 18 t.val,s+Fin.ofNat 18 k.val}:Finset I),v≠1 ∧ v≠2) →
    (∀ a b : Fin 3,b.val<k.val → Fin.ofNat 18 a.val≠s+Fin.ofNat 18 b.val) ∧
    (∀ a : Fin 2,∀ b : Fin 4,b.val≤k.val → Fin.ofNat 18 (a.val+1)≠s+Fin.ofNat 18 b.val) := by
  native_decide

theorem disjoint_caps (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) {i j : Fin D.B}
    (P : VoronoiAdjacent D.center (O D i) (vertex D i 3)) {f : D.Face} (outside : f∉Classification.OwnerChord.cap D P)
    {k t : ℕ} (W : Window D f j k t) :
    Disjoint (steps D i 3) (steps D j k) ∧ Disjoint (Classification.OwnerChord.cap D P) (Classification.OwnerChord.cap D (edge D hb W)) := by
  obtain ⟨s,eqS⟩:=rotate_onto D hb i j
  subst j
  let Q:=edge D hb W
  have kl:=W.lower;have kh:=W.upper;obtain ⟨tl,th⟩:=W.inside
  have raw (a : ℕ) (ha : a<18) : rotate D i (Fin.ofNat 18 a)=path D i a:=by
    rw [rotate,Fin.val_ofNat,Nat.mod_eq_of_lt ha]
  let A : Fin 4:=⟨k,by omega⟩
  let B : Fin 4:=⟨t,by omega⟩
  have skip (a : ℕ) (alo : 0<a) (ahi : a<3) : vertex D i a∉f.val:=fun mem=>
    outside (inside_star D P (Classification.OwnerChord.internal_eighteen D hb (by decide) (by decide) P) (by omega) alo ahi f mem)
  have cover (q : I) (hq : q∈({s,s+Fin.ofNat 18 t,s+Fin.ofNat 18 k}:Finset I)) : O D (rotate D i q)∈f.val:=by
    rw [W.labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    rcases Finset.mem_insert.mp hq with e|h
    · exact Or.inl (congrArg (fun r=>O D (rotate D i r)) e)
    rcases Finset.mem_insert.mp h with e|e
    · exact Or.inr (Or.inl (congrArg (O D) ((congrArg (rotate D i) e).trans (shift D hb i s t).symm)))
    · exact Or.inr (Or.inr (congrArg (O D) ((congrArg (rotate D i) (Finset.mem_singleton.mp e)).trans (shift D hb i s k).symm)))
  have avoid (v : I) (hv : v∈({s,s+Fin.ofNat 18 t,s+Fin.ofNat 18 k}:Finset I)) : v≠1 ∧ v≠2 := by
    have z:=cover v hv
    exact ⟨fun e => by rw [e] at z; change O D (rotate D i (Fin.ofNat 18 1)) ∈ f.val at z; rw [raw 1 (by decide)] at z; exact skip 1 (by decide) (by decide) z,
      fun e => by rw [e] at z; change O D (rotate D i (Fin.ofNat 18 2)) ∈ f.val at z; rw [raw 2 (by decide)] at z; exact skip 2 (by decide) (by decide) z⟩
  obtain ⟨arc,sites⟩:=disjoint0 s A B kl tl th avoid
  constructor
  · apply Finset.disjoint_left.mpr
    intro z za zb
    obtain ⟨a,ha,ea⟩:=Finset.mem_image.mp za
    obtain ⟨b,bb,eb⟩:=Finset.mem_image.mp zb
    have a3:=Finset.mem_range.mp ha;have bk:=Finset.mem_range.mp bb
    apply arc ⟨a,a3⟩ ⟨b,by omega⟩ bk
    exact rotate_inj D hb i ((raw a (by omega)).trans ((ea.trans eb.symm).trans (shift D hb i s b)))
  · apply Finset.disjoint_left.mpr
    intro g gp gq
    obtain ⟨a,al,ah,am⟩:=(cap_sites D hb hn hU (by decide) (by decide) P gp).2
    obtain ⟨b,bk,eq⟩:=(cap_sites D hb hn hU kl kh Q gq).1 _ am
    have same:=D.boundary.owner_injective eq
    let a' : Fin 2:=⟨a-1,by omega⟩
    have rep : a'.val+1=a:=by dsimp [a'];omega
    apply sites a' ⟨b,by omega⟩ bk
    rw [rep]
    exact rotate_inj D hb i ((raw a (by omega)).trans (same.trans (shift D hb i s b)))

end
end DiskCovering.N30.Lower.B18.OriginalEars
