module

public import DiskCovering.N30.Lower.B16.Individual.RimFlux

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual.OriginalRim
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.N30.Lower.B16.Individual.PhysicalFloor DiskCovering.N30.Lower.B16.Individual.RimFlux DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

def index {m : Nat} {c : Fin m → Point} {S : Finset (Fin m)} (P : Data c S)
    (j : ℕ) : Fin P.size :=
  ⟨j % P.size, Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 3) P.size_ge_three)⟩

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius) (hB : D.B=16)
variable {Q : Finset (Fin D.m)} (P : Data D.center Q)

def ownerIndex (j : ℕ) : Fin D.B := (⟨j%16,Nat.mod_lt _ (by decide)⟩ : Fin 16).cast hB.symm

def free (v : Site) : Point :=
  if v.val<32+P.size then D.center (P.vertex (index P (v.val-32)))
  else Classification.PhysicalRim.carrier P (index P (v.val-32-P.size))

private theorem free_at (v : Site) (hv : 32≤v.val) :
    realization D hB (free D P) v = free D P v := by
  simp only [realization,placement,originalOwners,dite_eq_right (show ¬v.val<16 by omega),
    ite_eq_right (show ¬v.val<32 by omega)]

theorem shell_at (hsize : P.size≤12) (j : ℕ) :
    realization D hB (free D P) (shell P.size j)=D.center (P.vertex (index P j)) := by
  let a := j%P.size
  have h : a<P.size := Nat.mod_lt _ (by have h:=P.size_ge_three; omega)
  have he : (shell P.size j).val=32+a := by
    change (32+a)%56=32+a
    exact Nat.mod_eq_of_lt (by omega)
  have hi : index P a=index P j := Fin.ext (Nat.mod_eq_of_lt h)
  rw [free_at D hB P (shell P.size j) (by omega),free,he,ite_eq_left (show 32+a<32+P.size by omega),
    Nat.add_sub_cancel_left,hi]

theorem face_at (hsize : P.size≤12) (j : Fin P.size) :
    realization D hB (free D P) (witness P.size j.val)=Classification.PhysicalRim.carrier P j := by
  have he : (witness P.size j.val).val=32+P.size+j.val := by
    change (32+P.size+j.val)%56=_
    exact Nat.mod_eq_of_lt (by omega)
  have hi : 32+P.size+j.val-32-P.size=j.val := by omega
  have hj : index P j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [free_at D hB P (witness P.size j.val) (by omega),free,he,ite_eq_right (show ¬32+P.size+j.val<32+P.size by omega),hi,hj]

theorem owner_at (j : ℕ) :
    realization D hB (free D P) (owner j)=D.center (D.boundary.owner (ownerIndex D hB j)) := by
  let k : Fin 16 := ⟨j%16,Nat.mod_lt _ (by decide)⟩
  have h : owner k.val=owner j := by simp [k,owner]
  rw [←h,realization_owner]
  rfl

theorem index_next (j : Fin P.size) : index P (j.val+1)=finRotate P.size j :=
  Fin.ext (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val j).symm

theorem next_owner (j : Fin 16) : ownerIndex D hB (j.val+1)=D.boundary.next (j.cast hB.symm) := by
  apply Fin.ext
  change (j.val+1)%16=(j.val+1)%D.B
  rw [hB]

/-- The matrix word is read on the actual shell. Each measured anchor has its
own saturating contact, and its stated receiver is the third vertex of an
original clipped face incident to its two consecutive owners. -/
structure Incidences (code : ℕ) : Prop where
  support : ∀ i : Fin P.size, P.support i =
    D.boundary.owner (ownerIndex D hB (prefixSum (digits P.size code) (i.val+1)))
  receiver_face : ∀ j : Fin 16, ∃ f : D.Face,
    D.boundary.owner (j.cast hB.symm)∈f.val ∧ D.boundary.owner (D.boundary.next (j.cast hB.symm))∈f.val ∧
    P.vertex (index P (receiver (digits P.size code) j.val))∈f.val

structure Marking (code : ℕ) : Prop extends Incidences D hB P code where
  active : ∀ j : Fin 16, sqDist (D.boundary.switch (j.cast hB.symm))
    (D.center (D.boundary.owner (j.cast hB.symm)))=D.rho^2

theorem contacts {code : ℕ} (hsize : P.size≤12) (M : Marking D hB P code) :
    Contacts (realization D hB (free D P)) D.rho P.size code := by
  have hv (i : Fin P.size) : index P i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have ho (j : Fin 16) : ownerIndex D hB j.val = j.cast hB.symm := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  constructor
  · intro j
    rw [realization_pin,owner_at,owner_at,ho,next_owner]
    exact ⟨M.active j,(D.boundary.switch_equidistant _).symm.trans (M.active j)⟩
  · intro i
    rw [face_at D hB P hsize,shell_at D hB P hsize,shell_at D hB P hsize,owner_at,hv,index_next,←M.support]
    exact Classification.PhysicalRim.carrier_rods D P i
  · intro j
    obtain ⟨f,h₁,h₂,h₃⟩ := M.receiver_face j
    let a := index P (receiver (digits P.size code) j.val)
    have hShell := (Finset.mem_inter.mp (P.vertex_mem a)).2
    have hs : P.vertex a∈interiorSites D.center := (Finset.mem_filter.mp hShell).1
    have hn (t : Fin D.B) : P.vertex a ≠ D.boundary.owner t := by
      intro h
      apply mem_interiorSites.mp hs
      rw [h]
      exact D.boundary.owner_boundary t
    have h := B15.PhysicalFaceCap.active_face_rod D (j.cast hB.symm) f (P.vertex a)
      h₁ h₂ h₃ (hn _) (hn _) (M.active j)
    rw [shell_at D hB P hsize,realization_pin,owner_at,owner_at,ho,next_owner]
    dsimp only [a,fourPoint,sqNorm,sqDist,B15.PhysicalFaceCap.owner] at h ⊢
    linarith only [h]

theorem cycle_eq (hsize : P.size≤12) :
    cycleFlux P.size (shell P.size) (realization D hB (free D P))=flux D P := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [shell_at D hB P hsize]
  have h : index P i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hn : index P ((i.val+1)%P.size) = finRotate P.size i := by
    apply Fin.ext
    change ((i.val + 1) % P.size) % P.size = (finRotate P.size i).val
    exact (Nat.mod_mod _ _).trans (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  rw [h,hn]

theorem excludes (hm : D.m≤30) (t : Fin 6513) (hk : (entry t).k=P.size)
    (M : Marking D hB P (entry t).code) (hc : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card+P.size≤26)
    (pay : Pays D Q (entry t).debit) : False := by
  have check := table.property (t.cast table_size.symm)
  change checkRow (entry t)=true at check
  have bounds := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have hk12 : P.size≤12 := by simpa only [←hk] using bounds.2.1
  apply exclude_fluxes D hB hm t (free D P)
  · rw [hk]
    exact contacts D hB P hk12 M
  · rw [hk,cycle_eq D hB P hk12]
    exact budget D P hc pay

/-- A zero-debit row consumes no local face set. -/
theorem excludes_zero (hm : D.m≤30) (t : Fin 6513) (hk : (entry t).k=P.size)
    (M : Marking D hB P (entry t).code) (hc : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card+P.size≤26)
    (hz : (entry t).debit=0) : False := by
  apply excludes D hB P hm t hk M hc
  rw [hz]
  exact pays_zero D Q

end
end DiskCovering.N30.Lower.B16.Individual.OriginalRim
