module

public import DiskCovering.N30.Lower.B15.HighCore.MetricWord

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighCore
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open HighDeep.NeighborWord Fin.NatCast
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} (X : Frame D)

def location (perm : Fin 4→Fin 4) (x : ℕ) :=
  if x<11 then X.shell (x:Fin 11) else X.deep (perm (((x-11 : ℕ):Fin 4)))

variable {ρ : ℝ} (M : StrictModel ρ) (X : Frame M.diagram) {m : Mode} {tip : Fin 11} (H : Arrangement X m tip)

private theorem bound_bit (a : ℕ) (ha : a<11) (d : Fin 4)
    (ok : (if m=.ear ∧ a=tip.val then false else bit
      (word X m tip (((if m=.ear then compress tip a else a : ℕ):Fin m.n))) d)=true) :
    bit (mask X (a:Fin 11)) d=true := by
  split at ok
  next => cases ok
  next no =>
    have val : (a:Fin 11).val=a:=Nat.mod_eq_of_lt ha
    have safe : m=.ear → (a:Fin 11)≠tip:=fun e eqn=>no ⟨e,val ▸ congrArg Fin.val eqn⟩
    have recover:=Layout.recover m tip (a:Fin 11) safe
    rw [val] at recover
    change bit (mask X (Layout.keep m tip _)) d=true at ok
    rwa [recover] at ok

include H in
theorem physical_edge (perm : Fin 4→Fin 4) {a b : ℕ}
    (hit : adjacent m (word X m tip) tip perm a b=true) :
    VoronoiAdjacent M.diagram.center (location X perm a) (location X perm b) := by
  by_cases ha : a<11 <;> by_cases hb : b<11
  · simp only [adjacent,ha,hb,ite_true,decide_eq_true_eq] at hit
    simp only [location,ha,hb,ite_true]
    apply (Arrangement.shell X H _ _).mpr
    apply (Layout.original_shells m tip _ _).mpr
    simpa only [Fin.coe_natCast_eq_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hit
  · simp only [adjacent,ha,hb,ite_true,ite_false] at hit
    simp only [location,ha,hb,ite_true,ite_false]
    exact (shell_deep X _ _).mpr (bound_bit M X a ha _ hit)
  · simp only [adjacent,ha,hb,ite_true,ite_false] at hit
    simp only [location,ha,hb,ite_true,ite_false]
    exact (deep_shell X _ _).mpr (bound_bit M X b hb _ hit)
  · simp only [adjacent,ha,hb,ite_false] at hit
    simp only [location,ha,hb,ite_false]
    exact (H.deep_graph _ _).mpr hit

private theorem arity : ∀ (s : Fin 16) (j : Fin 22), (HighDeep.Seeds.boundFaces s j).all
    (fun f=>decide (f.length=3 ∧ f.Nodup))=true := by
  intro s
  fin_cases s <;> decide +kernel

include H in
theorem original_faces (whole : originalBlock M.root=interiorSites M.diagram.center) :
    ∃ (s : Fin 16) (j : Fin 22) (perm : Fin 4 ↪ Fin 4),
      ∀ t∈HighDeep.Seeds.boundFaces s j,∃ f : M.diagram.Face,∀ x∈t,location X perm x∈f.val := by
  let w:=word X m tip
  obtain ⟨s,j,c,inj,all⟩:=HighDeep.NeighborWord.binding m w tip (actual_word M whole X H)
  let p : Fin 4 ↪ Fin 4:=⟨HighDeep.Seeds.perm c,inj⟩
  refine ⟨s,j,p,?_⟩
  intro t ht
  obtain ⟨len,nodup⟩:=of_decide_eq_true (List.all_eq_true.mp (arity s j) t ht)
  have three : ∃ a b c,t=[a,b,c]:=⟨_,_,_,List.eq_getElem_of_length_eq_three t len⟩
  obtain ⟨a,b,c,rfl⟩:=three
  have ab : a≠b:=fun h=>(List.nodup_cons.mp nodup).1 (by simp [h])
  have ac : a≠c:=fun h=>(List.nodup_cons.mp nodup).1 (by simp [h])
  have bc : b≠c:=fun h=>(List.nodup_cons.mp (List.nodup_cons.mp nodup).2).1 (by simp [h])
  have link (u v : ℕ) (hu : u∈[a,b,c]) (hv : v∈[a,b,c]) (ne : u≠v) :=
    physical_edge M X H p (all _ ht u hu v hv ne)
  obtain ⟨f,eqn⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover
    M.diagram.prepared.private_points (link a b (by simp) (by simp) ab) (link b c (by simp) (by simp) bc)
      (link c a (by simp) (by simp) ac.symm)
  refine ⟨f,?_⟩
  intro x h
  rw [eqn]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> simp

end
end DiskCovering.N30.Lower.B15.HighCore
