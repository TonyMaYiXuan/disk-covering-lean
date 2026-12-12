module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.RodResponse

@[expose] public section

namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedRod
open Root (radius_lt_upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (sqNorm)
open Rings.RingRows Rings.RingMesh Rings.RingArea
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators Fin.NatCast

def objective := Classification.UnifiedKernels.OriginalTerms.polygon (n:=88) (1/2)
  ((List.finRange 17).map fun i=>(pinNode i,pinNode (i+1)))

def direct (p : Packet) (floor : ℚ) :=
  decide (0<p.rodGrid ∧ p.rodGrid≤1024 ∧ 0<p.pinGrid ∧ p.rod.size=157 ∧ p.pin.size=17) &&
    Classification.UnifiedKernels.HermitianBudget.check upperRadiusQ floor (system p) objective

def check (p:Packet) (floor:ℚ):Bool:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.check p floor || direct p floor

theorem evaluation (z : Fin 88→Point) :
    Energy.Schur.Exact.HermitianSchur.eval z objective=
      ∑i : Fin 17,Rings.RingTariff.fee (z (pinNode i)) (z (pinNode (i+1))) := by
  rw [objective,Classification.UnifiedKernels.OriginalTerms.eval_polygon,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [Function.comp_apply,Rings.RingTariff.fee]; push_cast; ring

structure Measurements (p : Packet) (z : Fin 88→Point) : Prop where
  unit : ∀i,sqNorm (z (pinNode i))=1
  before : ∀i,sqDist (z (pinNode i)) (z (centerNode (ownerId i)))≤(upperRadiusQ:ℝ)^2
  after : ∀i,sqDist (z (pinNode i)) (z (centerNode (ownerId (i+1))))≤(upperRadiusQ:ℝ)^2
  faces : ∀i j,sqDist (z (faceNode i)) (z (centerNode (p.cells i j)))≤(upperRadiusQ:ℝ)^2

theorem direct_sound {p : Packet} {floor : ℚ} (ok : direct p floor=true) (z : Fin 88→Point)
    (A : Measurements p z) (paid : (floor:ℝ)≤∑i : Fin 17,Rings.RingTariff.fee (z (pinNode i)) (z (pinNode (i+1)))) : False := by
  apply Classification.UnifiedKernels.HermitianBudget.sound upperRadiusQ floor _ _ (Bool.and_eq_true_iff.mp ok).2 z
  · intro r hr
    have rod (a b : Fin 88) (q : ℚ) (h : sqDist (z a) (z b)≤(upperRadiusQ:ℝ)^2) :
        Classification.UnifiedKernels.HermitianBudget.Realizes upperRadiusQ z (Classification.UnifiedKernels.HermitianBudget.rodRow a b q 1) := by
      simpa [Classification.UnifiedKernels.HermitianBudget.rodRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,Classification.UnifiedKernels.HermitianBudget.Realizes,
        Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using h
    simp only [system,List.mem_append] at hr
    rcases hr with (hp|hf)|hu
    · obtain ⟨i,_,mem⟩:=List.mem_flatMap.mp hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact rod _ _ _ (A.before i)
      · exact rod _ _ _ (A.after i)
    · obtain ⟨i,_,mem⟩:=List.mem_flatMap.mp hf
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp mem
      exact rod _ _ _ (A.faces i j)
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp hu
      exact Classification.UnifiedKernels.HermitianBudget.pin_at_unit _ _ _ _ (A.unit i)
  · rwa [evaluation]

private def atPoint (z:Fin 88→Point) (i:Nat):Point:=
  if i<17 then z (pinNode (i:Fin 17)) else if i<47 then z (centerNode ((i-17:Nat):Fin 30))
  else z (faceNode ((i-47:Nat):Fin 41))

private theorem at_pin (z:Fin 88→Point) (i:Fin 17):atPoint z i.val=z (pinNode i):=by
  simp [atPoint,i.isLt]

private theorem at_site (z:Fin 88→Point) (i:Fin 30):atPoint z (17+i.val)=z (centerNode i):=by
  have high:¬17+i.val<17:=by omega
  have low:17+i.val<47:=by have h:=i.isLt;omega
  simp [atPoint,high,low]

private theorem at_face (z:Fin 88→Point) (i:Fin 41):atPoint z (47+i.val)=z (faceNode i):=by
  have high:¬47+i.val<17:=by omega
  have low:¬47+i.val<47:=by omega
  simp [atPoint,high,low]

theorem sound {p:Packet} {floor:ℚ} (ok:check p floor=true) (z:Fin 88→Point)
    (A:Measurements p z) (paid:(floor:ℝ)≤∑i:Fin 17,Rings.RingTariff.fee (z (pinNode i)) (z (pinNode (i+1)))):False:=by
  rcases Bool.or_eq_true_iff.mp ok with response|full
  · apply DiskCovering.N30.Lower.B17.MarkedEars.MarkedResponse.sound response (atPoint z)
    · intro e member
      rcases List.mem_append.mp member with exterior|inner
      · obtain ⟨i,_,h⟩:=List.mem_flatMap.mp exterior
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl
        · rw [at_pin,show 17+i.val=17+(ownerId i).val from rfl,at_site]
          exact A.before i
        · rw [at_pin,show 17+(i+1).val=17+(ownerId (i+1)).val from rfl,at_site]
          exact A.after i
      · obtain ⟨i,_,mem⟩:=List.mem_flatMap.mp inner
        obtain ⟨j,_,rfl⟩:=List.mem_map.mp mem
        rw [at_face,at_site];exact A.faces i j
    · intro i;rw [at_pin];exact A.unit i
    · simpa only [at_pin] using paid
  · exact direct_sound full z A paid

noncomputable section
variable {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k)
variable (hb : M.diagram.B=17) (p : Motion k) (inside : Fin 13→Fin M.diagram.m)
local notation "D" => M.diagram

theorem measured_by (ts : Finset (Finset (Fin 13)))
    (core : ∀t∈ts,∃f:M.diagram.Face,f.val=t.image inside)
    (shell : ∀j : Fin k,inside (shellLabel j)=P.vertex (receiver hk p j))
    (w : Code k) (net : Mesh M P hk hb p w) (packet : Packet)
    (select : Fin 41→Rings.RingRows.Row k) (good : ∀i,(select i).good w ts=true)
    (rows : ∀i j,packet.cells i j=(select i).corners w j) :
    ∃z : Fin 88→Point,Measurements packet z ∧ ∀i,z (pinNode i)=pinPoint M P hk hb p i := by
  let face (i : Fin 41):=actual_face_by M P hk hb p inside ts core shell w net (select i) (good i)
  let fs (i : Fin 41):=(face i).choose
  let z:=points M P hk hb p inside fs
  have hU : M.diagram.rho^2≤(upperRadiusQ:ℝ)^2 :=
    pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2
  refine ⟨z,⟨?_,?_,?_,?_⟩,points_pin M P hk hb p inside fs⟩
  · intro i
    rw [show z (pinNode i)=_ from points_pin M P hk hb p inside fs i,pinPoint,mirror_unit]
    exact (net.pins i).1
  · intro i
    rw [show z (pinNode i)=_ from points_pin M P hk hb p inside fs i,
      show z (centerNode (ownerId i))=_ from points_center M P hk hb p inside fs _,pinPoint,mirror_dist,outer_name]
    exact (net.pins i).2.1.trans hU
  · intro i
    rw [show z (pinNode i)=_ from points_pin M P hk hb p inside fs i,
      show z (centerNode (ownerId (i+1)))=_ from points_center M P hk hb p inside fs _,pinPoint,mirror_dist,outer_name]
    exact (net.pins i).2.2.trans hU
  · intro i j
    rw [rows,show z (faceNode i)=_ from points_face M P hk hb p inside fs _,
      show z (centerNode ((select i).corners w j))=_ from points_center M P hk hb p inside fs _,mirror_dist]
    exact (M.diagram.witness_rods (fs i) ((face i).choose_spec j)).trans hU

theorem physical_by (hm : M.diagram.m=30) (mark : ears D=1) (ts : Finset (Finset (Fin 13)))
    (core : ∀t∈ts,∃f:M.diagram.Face,f.val=t.image inside)
    (shell : ∀j : Fin k,inside (shellLabel j)=P.vertex (receiver hk p j))
    (w : Code k) (net : Mesh M P hk hb p w) (packet : Packet) (ok : check packet Ears.EarPartition.target=true)
    (select : Fin 41→Rings.RingRows.Row k) (good : ∀i,(select i).good w ts=true)
    (rows : ∀i j,packet.cells i j=(select i).corners w j) : False := by
  obtain ⟨z,A,pins⟩:=measured_by M P hk hb p inside ts core shell w net packet select good rows
  apply sound ok z A
  simp_rw [pins]
  simpa only [mark,ite_true] using Rings.RingTariff.physical M P hk hb p hm

theorem measured (ts : Finset (Finset (Fin 13)))
    (core : ts.image (Finset.image inside)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D))
    (shell : ∀j : Fin k,inside (shellLabel j)=P.vertex (receiver hk p j))
    (w : Code k) (net : Mesh M P hk hb p w) (packet : Packet)
    (select : Fin 41→Rings.RingRows.Row k) (good : ∀i,(select i).good w ts=true)
    (rows : ∀i j,packet.cells i j=(select i).corners w j) :
    ∃z : Fin 88→Point,Measurements packet z ∧ ∀i,z (pinNode i)=pinPoint M P hk hb p i := by
  apply measured_by M P hk hb p inside ts _ shell w net packet select good rows
  intro t ht
  have mem:=core ▸ Finset.mem_image_of_mem (Finset.image inside) ht
  exact ⟨⟨_,(Finset.mem_filter.mp mem).1⟩,rfl⟩

theorem physical (hm : M.diagram.m=30) (mark : ears D=1) (ts : Finset (Finset (Fin 13)))
    (core : ts.image (Finset.image inside)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D))
    (shell : ∀j : Fin k,inside (shellLabel j)=P.vertex (receiver hk p j))
    (w : Code k) (net : Mesh M P hk hb p w) (packet : Packet) (ok : check packet Ears.EarPartition.target=true)
    (select : Fin 41→Rings.RingRows.Row k) (good : ∀i,(select i).good w ts=true)
    (rows : ∀i j,packet.cells i j=(select i).corners w j) : False := by
  obtain ⟨z,A,pins⟩:=measured M P hk hb p inside ts core shell w net packet select good rows
  apply sound ok z A
  simp_rw [pins]
  simpa only [mark,ite_true] using Rings.RingTariff.physical M P hk hb p hm

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedRod
