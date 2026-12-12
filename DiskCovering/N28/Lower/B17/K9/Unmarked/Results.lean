module

public import DiskCovering.N28.Lower.B17.K9.Unmarked.Group00
public import DiskCovering.N28.Lower.B17.K9.Unmarked.Group01
public import DiskCovering.N28.Lower.B17.K9.Unmarked.Group02
meta import DiskCovering.N28.Lower.B17.K9.Unmarked.Group00
meta import DiskCovering.N28.Lower.B17.K9.Unmarked.Group01
meta import DiskCovering.N28.Lower.B17.K9.Unmarked.Group02

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K9.Unmarked.NineUnmarked
open DiskCovering.N28.Lower.B17.K9.NineUnmarked (Plan planCheck)
def groups := [Block000.plans, Block001.plans, Block002.plans, Block003.plans, Block004.plans, Block005.plans, Block006.plans, Block007.plans, Block008.plans, Block009.plans, Block010.plans, Block011.plans, Block012.plans, Block013.plans, Block014.plans, Block015.plans, Block016.plans, Block017.plans, Block018.plans, Block019.plans, Block020.plans, Block021.plans, Block022.plans, Block023.plans]
private theorem certificates : groups.Forall (fun ps=>ps.all planCheck=true) := by
  simp only [groups,List.forall_cons]
  exact ⟨Block000.checked, Block001.checked, Block002.checked, Block003.checked, Block004.checked, Block005.checked, Block006.checked, Block007.checked, Block008.checked, Block009.checked, Block010.checked, Block011.checked, Block012.checked, Block013.checked, Block014.checked, Block015.checked, Block016.checked, Block017.checked, Block018.checked, Block019.checked, Block020.checked, Block021.checked, Block022.checked, Block023.checked, True.intro⟩
private theorem keys : groups.flatten.map DiskCovering.N28.Lower.B17.K9.NineUnmarked.Plan.word=Shell.NineShell.Census.residual := by native_decide
theorem selected {w : Nat} (h : w∈Shell.NineShell.Census.residual) : ∃ p : Plan,p.word=w ∧ planCheck p=true := by
  rw [←keys] at h
  obtain ⟨p,hm,eq⟩:=List.mem_map.mp h
  obtain ⟨l,hl,hp⟩:=List.mem_flatten.mp hm
  exact ⟨p,eq,List.all_eq_true.mp (List.forall_iff_forall_mem.mp certificates l hl) p hp⟩
end DiskCovering.N28.Lower.B17.K9.Unmarked.NineUnmarked
