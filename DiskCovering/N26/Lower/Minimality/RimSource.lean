module

public import DiskCovering.N26.Lower.Minimality.RimCoordinates
public import DiskCovering.N26.Lower.Minimality.RimSelection
public import DiskCovering.N26.Lower.Residual.FanChart

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.FullRim
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Classification.ActualCentral
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N26.Lower.Residual Residual.FanTopology DiskCovering.N26.Lower.Minimality.RimSelection
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def zeroSector : Fin A.rim.size := ⟨0,by have := A.seven; omega⟩

def shell (i : ℕ) := sector A (zeroSector A) i

theorem shell_val (i : ℕ) : (shell A i).val=i%A.rim.size := by
  simp [shell,sector,finRotate_iterate_val,zeroSector]

theorem shell_eq (i : ℕ) (hi : i<A.rim.size) : shell A i=⟨i,hi⟩ :=
  Fin.ext ((shell_val A i).trans (Nat.mod_eq_of_lt hi))

theorem periodic_shell (i : ℕ) : shell A (i%A.rim.size)=shell A i := by
  apply Fin.ext
  simp [shell_val]

theorem shell_next (i : ℕ) : shell A (i+1)=finRotate A.rim.size (shell A i) :=
  Function.iterate_succ_apply' _ _ _

theorem word_step (i : ℕ) : step (word A) i = A.advance (shell A i) := by
  have len : (word A).length=A.rim.size := by simp [word]
  have hi : i%A.rim.size<(word A).length := by rw [len]; exact Nat.mod_lt _ (by have := A.seven; omega)
  simp only [step,len,List.getElem?_eq_getElem hi,Option.getD_some]
  have := word_index A (shell A i)
  simpa only [shell_val] using this

theorem word_prefix (i : ℕ) : «prefix» (word A) i = prefixN A (zeroSector A) i := by
  induction i with
  | zero => simp [«prefix»,prefixN]
  | succ i ih => rw [«prefix»,ih,word_step]; simp [prefixN,Finset.sum_range_succ,shell]

def sourceArc (full : originalBlock A.root=interiorSites d) (hb : C.count=14) :=
  ownerArc C hb (A.ownerAt full (zeroSector A) 0)

def third (i : ℕ) : Fin n := (inward_triangle A (shell A i)).choose

def sourceSite (full : originalBlock A.root=interiorSites d) (hb : C.count=14) (inner : ℕ) (label : ℕ) : Fin n :=
  if label<14 then C.owner (sourceArc A full hb (idx14 label)) else
  if label<14+A.rim.size then A.rim.vertex (shell A (label-14)) else third A inner

theorem site_owner (full : originalBlock A.root=interiorSites d) (hb : C.count=14) (inner i : ℕ) :
    sourceSite A full hb inner (i%14)=C.owner (sourceArc A full hb (idx14 i)) := by
  simp [sourceSite,idx14,Nat.mod_lt _ (by decide : 0<14)]

theorem site_shell (full : originalBlock A.root=interiorSites d) (hb : C.count=14) (inner i : ℕ)
    (hi : i<A.rim.size) : sourceSite A full hb inner (14+i)=A.rim.vertex (shell A i) := by
  simp [sourceSite,show ¬14+i<14 by omega,show 14+i<14+A.rim.size by omega]

theorem site_third (full : originalBlock A.root=interiorSites d) (hb : C.count=14) (inner : ℕ) :
    sourceSite A full hb inner (14+A.rim.size)=third A inner := by simp [sourceSite]

def roleFace (inner : ℕ) : (r : Role) → valid (word A) inner r → VoronoiFace d
  | .ordinary i j,h => A.middleFace (shell A i) ⟨j,by simpa only [word_step] using h.2⟩
  | .join i,_ => A.rim.outsideFace (shell A i)
  | .inward i,_ => A.rim.insideFace (shell A i)

theorem triple_ne (f : VoronoiFace d) {a b c : Fin n}
    (h : f.val={a,b,c}) : a≠b ∧ a≠c ∧ b≠c := by
  have hh := f.card
  rw [h] at hh
  constructor
  · rintro rfl
    have h2 : ({a,c}:Finset (Fin n)).card≤2 := Finset.card_le_two
    simp only [Finset.insert_idem] at hh
    omega
  constructor
  · rintro rfl
    have h2 : ({a,b}:Finset (Fin n)).card≤2 := Finset.card_le_two
    have eq : ({a,b,a}:Finset (Fin n))={a,b} := by
      ext z
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [eq] at hh
    omega
  · rintro rfl
    have h2 : ({a,b}:Finset (Fin n)).card≤2 := Finset.card_le_two
    have eq : ({a,b,b}:Finset (Fin n))={a,b} := by
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self b)]
    rw [eq] at hh
    omega

include A in
theorem from_three (f : VoronoiFace d) (site : ℕ → Fin n) (t : Face)
    (vertices : f.val={site t.a,site t.b,site t.c})
    (dir : (site t.a,site t.b)∈directedEdges (positiveTriangle f) ∨
       (site t.b,site t.c)∈directedEdges (positiveTriangle f)) :
    (sides false site t).Perm (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members (directedEdges (positiveTriangle f))) := by
  obtain ⟨hab,hac,hbc⟩ := triple_ne f vertices
  have h3 : site t.c∈f.val := by rw [vertices]; simp
  apply oriented_of_edge A.diagram.normalized false site t f hab hac hbc h3
  rcases dir with h|h
  · exact h
  · have mem : site t.a∈(positiveTriangle f).vertices := by rw [positiveTriangle_vertices,vertices]; simp
    exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid A.diagram.normalized f)
      h mem hab hac).2

/-- Every accepted integer role decodes into the oriented original face on
that shell edge or at that owner fan slot. -/
theorem physical_role (full : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hb : C.count=14) (inner : ℕ) (r : Role) (ok : valid (word A) inner r) :
    (sides false (sourceSite A full hb inner) (triangle (word A) r)).Perm
        (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members (directedEdges (positiveTriangle (roleFace A inner r ok)))) := by
  have len : (word A).length=A.rim.size := by simp [word]
  have positive : 0<A.rim.size := by have := A.seven; omega
  cases r with
  | ordinary i j =>
    obtain ⟨hi,hj⟩ := ok
    rw [len] at hi
    let slot : Fin (A.advance (shell A i)) := ⟨j,by simpa only [word_step] using hj⟩
    have hh := ordinary_address A full ho hb (zeroSector A) i slot
    apply from_three A
    · simpa only [triangle,roleFace,site_owner,site_shell A full hb inner i hi,word_prefix,
        sourceArc,idx14,shell,slot] using hh.1
    · left
      simpa only [triangle,roleFace,site_owner,word_prefix,sourceArc,idx14,shell,slot] using hh.2
  | join i =>
    have hi : i<A.rim.size := by simpa only [valid,len] using ok
    have hj : (i+1)%A.rim.size<A.rim.size := Nat.mod_lt _ positive
    have hh := join_address A full ho hb (zeroSector A) i
    have joins : sector A (zeroSector A) ((i+1)%A.rim.size) = sector A (zeroSector A) (i+1) :=
      periodic_shell A (i+1)
    apply from_three A
    · simpa only [triangle,len,roleFace,site_owner,site_shell A full hb inner i hi,
        site_shell A full hb inner _ hj,word_prefix,sourceArc,idx14,shell,joins] using hh.1
    · right
      simpa only [triangle,len,roleFace,site_shell A full hb inner i hi,
        site_shell A full hb inner _ hj,shell,joins] using hh.2
  | inward i =>
    obtain ⟨hi,rfl⟩ := ok
    rw [len] at hi
    have hj : (i+1)%A.rim.size<A.rim.size := Nat.mod_lt _ positive
    have hh := (inward_triangle A (shell A i)).choose_spec
    apply from_three A
    · simpa only [triangle,len,roleFace,site_shell A full hb i i hi,site_shell A full hb i _ hj,
        periodic_shell,shell_next,site_third,third] using hh.1
    · left
      simpa only [triangle,len,roleFace,site_shell A full hb i i hi,site_shell A full hb i _ hj,
        periodic_shell,shell_next] using hh.2.2.2.2

/-- Distinct valid addresses have distinct physical triangles. Only one inward
edge is selected, since two edges on the inside can share one true triangle. -/
theorem role_injective (full : originalBlock A.root=interiorSites d) (inner : ℕ)
    (r q : Role) (hr : valid (word A) inner r) (hq : valid (word A) inner q)
    (eq : roleFace A inner r hr=roleFace A inner q hq) : r=q := by
  have len : (word A).length=A.rim.size := by simp [word]
  have inj {i j : ℕ} (hi : i<(word A).length) (hj : j<(word A).length)
      (hh : shell A i=shell A j) : i=j := by
    rw [len] at hi hj
    simpa [shell_val,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val hh
  cases r <;> cases q
  case ordinary.ordinary i u j v =>
    let u₁ : Fin (A.advance (shell A i)) := ⟨u,by simpa only [word_step] using hr.2⟩
    let v₁ : Fin (A.advance (shell A j)) := ⟨v,by simpa only [word_step] using hq.2⟩
    have e : (⟨shell A i,u₁⟩ : Σ t : Fin A.rim.size, Fin (A.advance t))=⟨shell A j,v₁⟩ :=
      A.middle_injective full eq
    have a := inj hr.1 hq.1 (congrArg Sigma.fst e)
    have b := congrArg (fun p : Σ t : Fin A.rim.size, Fin (A.advance t) => p.2.val) e
    exact congrArg₂ Role.ordinary a b
  case ordinary.join => exact (middle_ne_join A full _ _ _ eq).elim
  case ordinary.inward => exact (inward_ne_middle A full _ _ _ eq.symm).elim
  case join.ordinary => exact (middle_ne_join A full _ _ _ eq.symm).elim
  case join.join => exact congrArg _ (inj hr hq (A.rimFace_injective eq))
  case join.inward => exact (inward_ne_join A full _ _ eq.symm).elim
  case inward.ordinary => exact (inward_ne_middle A full _ _ _ eq).elim
  case inward.join => exact (inward_ne_join A full _ _ eq).elim
  case inward.inward => exact congrArg _ (hr.2.trans hq.2.symm)

end
end DiskCovering.N26.Lower.Minimality.FullRim
