module

public import DiskCovering.N28.Lower.B17.K10.Coverage.Group00
public import DiskCovering.N28.Lower.B17.K10.Coverage.Group01
public import DiskCovering.N28.Lower.B17.K10.Coverage.Group02
public import DiskCovering.N28.Lower.B17.K10.Coverage.Group03
public import DiskCovering.N28.Lower.B17.K10.Coverage.Group04
public import DiskCovering.N28.Lower.B17.K10.Coverage.Group05
public import DiskCovering.N28.Lower.B17.K10.Coverage.Group06
public import DiskCovering.N28.Lower.B17.K10.Coverage.Group07
public import DiskCovering.N28.Lower.B17.K10.Coverage.Group08
public import DiskCovering.N28.Lower.B17.K10.Coverage.Group09
meta import DiskCovering.N28.Lower.B17.K10.Coverage.Group00
meta import DiskCovering.N28.Lower.B17.K10.Coverage.Group01
meta import DiskCovering.N28.Lower.B17.K10.Coverage.Group02
meta import DiskCovering.N28.Lower.B17.K10.Coverage.Group03
meta import DiskCovering.N28.Lower.B17.K10.Coverage.Group04
meta import DiskCovering.N28.Lower.B17.K10.Coverage.Group05
meta import DiskCovering.N28.Lower.B17.K10.Coverage.Group06
meta import DiskCovering.N28.Lower.B17.K10.Coverage.Group07
meta import DiskCovering.N28.Lower.B17.K10.Coverage.Group08
meta import DiskCovering.N28.Lower.B17.K10.Coverage.Group09

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Results
open DiskCovering.N28.Lower.B17.K10.TenCoverage (checked)
def groups := [DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block000.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block001.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block002.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block003.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block004.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block005.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block006.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block007.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block008.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block009.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block010.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block011.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block012.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block013.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block014.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block015.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block016.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block017.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block018.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block019.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block020.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block021.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block022.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block023.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block024.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block025.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block026.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block027.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block028.words, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block029.words]
private theorem all_ok : groups.Forall (fun w=>w.all checked=true) := by
  simp only [groups,List.forall_cons]
  exact ⟨DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block000.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block001.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block002.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block003.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block004.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block005.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block006.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block007.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block008.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block009.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block010.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block011.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block012.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block013.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block014.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block015.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block016.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block017.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block018.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block019.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block020.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block021.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block022.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block023.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block024.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block025.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block026.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block027.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block028.complete, DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Block029.complete, True.intro⟩
private theorem all_words : groups.flatten=Shell.TenShell.Census.residual := by native_decide
theorem paid {w : Nat} (hw : w∈Shell.TenShell.Census.residual) : checked w=true := by
  rw [←all_words] at hw
  obtain ⟨g,hg,hw⟩ := List.mem_flatten.mp hw
  exact List.all_eq_true.mp (List.forall_iff_forall_mem.mp all_ok g hg) w hw
end DiskCovering.N28.Lower.B17.K10.Coverage.TenCoverage.Results
