module

public import DiskCovering.N27.Lower.B17.RingArea.BalancedBanks
meta import DiskCovering.N27.Lower.B17.RingArea.BalancedBanks

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSourcesData

open Posterior.PathCycle

def cycles0 : List (List Step) := [
  [.path ⟨8,9,9,[]⟩, .path ⟨9,0,9,[22, 17, 0]⟩, .path ⟨0,8,0,[17, 22, 9]⟩],
  [.path ⟨8,9,9,[]⟩, .path ⟨9,0,9,[23, 17, 0]⟩, .path ⟨0,8,0,[17, 23, 9]⟩],
  [.path ⟨15,16,16,[]⟩, .path ⟨16,7,0,[17, 21, 7]⟩, .path ⟨7,15,7,[21, 17, 15]⟩],
  [.path ⟨12,3,13,[24, 20, 3]⟩, .path ⟨3,11,3,[20, 24, 11]⟩, .path ⟨11,12,12,[]⟩],
  [.path ⟨10,0,11,[24, 17, 0]⟩, .path ⟨0,1,1,[]⟩, .path ⟨1,2,2,[]⟩, .path ⟨2,9,3,[20, 22, 9]⟩, .path ⟨9,10,10,[]⟩],
  [.path ⟨7,15,7,[22, 25, 15]⟩, .path ⟨15,6,15,[25, 22, 7]⟩, .path ⟨6,7,7,[]⟩],
  [.path ⟨5,13,5,[21, 25, 13]⟩, .path ⟨13,4,13,[25, 21, 5]⟩, .path ⟨4,5,5,[]⟩],
  [.path ⟨13,4,13,[24, 21, 5]⟩, .path ⟨4,5,5,[]⟩, .path ⟨5,13,5,[21, 24, 13]⟩],
  [.path ⟨2,3,3,[]⟩, .path ⟨3,11,3,[20, 23, 11]⟩, .path ⟨11,2,11,[23, 20, 3]⟩],
  [.path ⟨8,9,9,[]⟩, .path ⟨9,0,9,[22, 18, 0]⟩, .path ⟨0,8,0,[18, 22, 9]⟩],
  [.path ⟨8,9,9,[]⟩, .path ⟨9,0,9,[23, 18, 0]⟩, .path ⟨0,8,0,[18, 23, 9]⟩],
  [.path ⟨10,16,11,[24, 17, 0]⟩, .path ⟨16,7,0,[18, 21, 7]⟩, .path ⟨7,8,8,[]⟩, .path ⟨8,9,9,[]⟩, .path ⟨9,10,10,[]⟩],
  [.path ⟨12,3,13,[24, 19, 3]⟩, .path ⟨3,11,3,[19, 24, 11]⟩, .path ⟨11,12,12,[]⟩],
  [.path ⟨9,0,9,[22, 19, 1]⟩, .path ⟨0,1,1,[]⟩, .path ⟨1,9,1,[19, 22, 9]⟩],
  [.path ⟨3,11,3,[19, 23, 11]⟩, .path ⟨11,2,11,[23, 19, 3]⟩, .path ⟨2,3,3,[]⟩],
  [.path ⟨10,0,11,[24, 18, 0]⟩, .path ⟨0,1,1,[]⟩, .path ⟨1,2,2,[]⟩, .path ⟨2,9,3,[20, 22, 9]⟩, .path ⟨9,10,10,[]⟩]]

def cycles1 : List (List Step) := [
  [.path ⟨16,6,0,[18, 21, 7]⟩, .path ⟨6,13,7,[22, 24, 13]⟩, .path ⟨13,14,14,[]⟩, .path ⟨14,15,15,[]⟩, .path ⟨15,16,16,[]⟩],
  [.path ⟨8,9,9,[]⟩, .path ⟨9,10,10,[]⟩, .path ⟨10,0,11,[24, 17, 0]⟩, .path ⟨0,7,1,[19, 21, 7]⟩, .path ⟨7,8,8,[]⟩],
  [.path ⟨10,0,11,[24, 18, 0]⟩, .path ⟨0,7,1,[19, 21, 7]⟩, .path ⟨7,8,8,[]⟩, .path ⟨8,9,9,[]⟩, .path ⟨9,10,10,[]⟩],
  [.path ⟨5,6,6,[]⟩, .path ⟨6,13,7,[22, 24, 13]⟩, .path ⟨13,14,14,[]⟩, .path ⟨14,5,15,[17, 20, 5]⟩],
  [.path ⟨3,4,4,[]⟩, .path ⟨4,10,5,[21, 23, 11]⟩, .path ⟨10,1,11,[24, 18, 1]⟩, .path ⟨1,2,2,[]⟩, .path ⟨2,3,3,[]⟩],
  [.path ⟨14,4,15,[17, 20, 5]⟩, .path ⟨4,11,5,[21, 23, 11]⟩, .path ⟨11,12,12,[]⟩, .path ⟨12,13,13,[]⟩, .path ⟨13,14,14,[]⟩],
  [.path ⟨10,16,11,[24, 18, 0]⟩, .path ⟨16,7,0,[18, 21, 7]⟩, .path ⟨7,8,8,[]⟩, .path ⟨8,9,9,[]⟩, .path ⟨9,10,10,[]⟩],
  [.path ⟨7,8,8,[]⟩, .path ⟨8,15,9,[23, 25, 15]⟩, .path ⟨15,16,16,[]⟩, .path ⟨16,7,0,[18, 21, 7]⟩],
  [.path ⟨15,16,16,[]⟩, .path ⟨16,0,0,[]⟩, .path ⟨0,7,1,[19, 21, 7]⟩, .path ⟨7,8,8,[]⟩, .path ⟨8,15,9,[23, 25, 15]⟩],
  [.path ⟨14,5,15,[25, 20, 5]⟩, .path ⟨5,13,5,[20, 25, 13]⟩, .path ⟨13,14,14,[]⟩],
  [.path ⟨12,3,13,[25, 19, 3]⟩, .path ⟨3,4,4,[]⟩, .path ⟨4,11,5,[21, 23, 11]⟩, .path ⟨11,12,12,[]⟩],
  [.path ⟨14,5,15,[17, 20, 5]⟩, .path ⟨5,6,6,[]⟩, .path ⟨6,7,7,[]⟩, .path ⟨7,8,8,[]⟩, .path ⟨8,14,9,[23, 25, 15]⟩],
  [.path ⟨9,10,10,[]⟩, .path ⟨10,11,11,[]⟩, .path ⟨11,12,12,[]⟩, .path ⟨12,2,13,[25, 19, 3]⟩, .path ⟨2,9,3,[20, 22, 9]⟩],
  [.path ⟨4,5,5,[]⟩, .path ⟨5,6,6,[]⟩, .path ⟨6,12,7,[22, 24, 13]⟩, .path ⟨12,3,13,[25, 19, 3]⟩, .path ⟨3,4,4,[]⟩],
  [.path ⟨10,11,11,[]⟩, .path ⟨11,12,12,[]⟩, .path ⟨12,2,13,[25, 19, 3]⟩, .path ⟨2,9,3,[20, 22, 9]⟩, .path ⟨9,10,10,[]⟩],
  [.path ⟨14,1,15,[0, 1]⟩, .path ⟨1,2,2,[]⟩, .path ⟨2,5,3,[5]⟩, .path ⟨5,6,6,[]⟩, .path ⟨6,9,7,[9]⟩, .path ⟨9,10,10,[]⟩, .path ⟨10,13,11,[13]⟩, .path ⟨13,14,14,[]⟩]]

def cycles2 : List (List Step) := [
  [.path ⟨4,5,5,[]⟩, .path ⟨5,6,6,[]⟩, .path ⟨6,7,7,[]⟩, .path ⟨7,8,8,[]⟩, .path ⟨8,13,9,[11, 13]⟩, .path ⟨13,14,14,[]⟩, .path ⟨14,0,15,[0]⟩, .path ⟨0,3,1,[3]⟩, .path ⟨3,4,4,[]⟩],
  [.path ⟨3,4,4,[]⟩, .path ⟨4,5,5,[]⟩, .path ⟨5,6,6,[]⟩, .path ⟨6,9,7,[9]⟩, .path ⟨9,10,10,[]⟩, .path ⟨10,15,11,[13, 15]⟩, .path ⟨15,16,16,[]⟩, .path ⟨16,0,0,[]⟩, .path ⟨0,3,1,[3]⟩],
  [.path ⟨4,7,5,[7]⟩, .path ⟨7,8,8,[]⟩, .path ⟨8,9,9,[]⟩, .path ⟨9,10,10,[]⟩, .path ⟨10,13,11,[13]⟩, .path ⟨13,14,14,[]⟩, .path ⟨14,0,15,[0]⟩, .path ⟨0,3,1,[3]⟩, .path ⟨3,4,4,[]⟩],
  [.path ⟨3,4,4,[]⟩, .path ⟨4,5,5,[]⟩, .path ⟨5,6,6,[]⟩, .path ⟨6,11,7,[9, 11]⟩, .path ⟨11,12,12,[]⟩, .path ⟨12,15,13,[15]⟩, .path ⟨15,16,16,[]⟩, .path ⟨16,0,0,[]⟩, .path ⟨0,3,1,[3]⟩],
  [.path ⟨2,5,3,[5]⟩, .path ⟨5,6,6,[]⟩, .path ⟨6,7,7,[]⟩, .path ⟨7,8,8,[]⟩, .path ⟨8,11,9,[11]⟩, .path ⟨11,12,12,[]⟩, .path ⟨12,0,13,[15, 0]⟩, .path ⟨0,1,1,[]⟩, .path ⟨1,2,2,[]⟩],
  [.path ⟨2,3,3,[]⟩, .path ⟨3,4,4,[]⟩, .path ⟨4,7,5,[7]⟩, .path ⟨7,8,8,[]⟩, .path ⟨8,11,9,[11]⟩, .path ⟨11,12,12,[]⟩, .path ⟨12,0,13,[15, 0]⟩, .path ⟨0,1,1,[]⟩, .path ⟨1,2,2,[]⟩],
  [.path ⟨4,9,5,[7, 9]⟩, .path ⟨9,10,10,[]⟩, .path ⟨10,11,11,[]⟩, .path ⟨11,12,12,[]⟩, .path ⟨12,13,13,[]⟩, .path ⟨13,14,14,[]⟩, .path ⟨14,0,15,[0]⟩, .path ⟨0,3,1,[3]⟩, .path ⟨3,4,4,[]⟩],
  [.path ⟨3,4,4,[]⟩, .path ⟨4,9,5,[7, 9]⟩, .path ⟨9,10,10,[]⟩, .path ⟨10,13,11,[13]⟩, .path ⟨13,14,14,[]⟩, .path ⟨14,15,15,[]⟩, .path ⟨15,16,16,[]⟩, .path ⟨16,0,0,[]⟩, .path ⟨0,3,1,[3]⟩],
  [.path ⟨4,5,5,[]⟩, .path ⟨5,6,6,[]⟩, .path ⟨6,9,7,[9]⟩, .path ⟨9,10,10,[]⟩, .path ⟨10,13,11,[13]⟩, .path ⟨13,14,14,[]⟩, .path ⟨14,0,15,[0]⟩, .path ⟨0,3,1,[3]⟩, .path ⟨3,4,4,[]⟩],
  [.path ⟨13,14,14,[]⟩, .path ⟨14,0,15,[0]⟩, .path ⟨0,5,1,[3, 5]⟩, .path ⟨5,6,6,[]⟩, .path ⟨6,11,7,[9, 11]⟩, .path ⟨11,12,12,[]⟩, .path ⟨12,13,13,[]⟩],
  [.path ⟨4,7,5,[7]⟩, .path ⟨7,8,8,[]⟩, .path ⟨8,11,9,[11]⟩, .path ⟨11,12,12,[]⟩, .path ⟨12,13,13,[]⟩, .path ⟨13,14,14,[]⟩, .path ⟨14,0,15,[0]⟩, .path ⟨0,3,1,[3]⟩, .path ⟨3,4,4,[]⟩],
  [.path ⟨5,6,6,[]⟩, .path ⟨6,9,7,[9]⟩, .path ⟨9,10,10,[]⟩, .path ⟨10,13,11,[13]⟩, .path ⟨13,14,14,[]⟩, .path ⟨14,15,15,[]⟩, .path ⟨15,16,16,[]⟩, .path ⟨16,0,0,[]⟩, .path ⟨0,5,1,[3, 5]⟩],
  [.path ⟨1,2,2,[]⟩, .path ⟨2,5,3,[5]⟩, .path ⟨5,6,6,[]⟩, .path ⟨6,9,7,[9]⟩, .path ⟨9,10,10,[]⟩, .path ⟨10,15,11,[13, 15]⟩, .path ⟨15,16,16,[]⟩, .path ⟨16,0,0,[]⟩, .path ⟨0,1,1,[]⟩],
  [.path ⟨3,4,4,[]⟩, .path ⟨4,7,5,[7]⟩, .path ⟨7,8,8,[]⟩, .path ⟨8,13,9,[11, 13]⟩, .path ⟨13,14,14,[]⟩, .path ⟨14,15,15,[]⟩, .path ⟨15,16,16,[]⟩, .path ⟨16,0,0,[]⟩, .path ⟨0,3,1,[3]⟩],
  [.path ⟨1,2,2,[]⟩, .path ⟨2,5,3,[5]⟩, .path ⟨5,6,6,[]⟩, .path ⟨6,11,7,[9, 11]⟩, .path ⟨11,12,12,[]⟩, .path ⟨12,15,13,[15]⟩, .path ⟨15,16,16,[]⟩, .path ⟨16,0,0,[]⟩, .path ⟨0,1,1,[]⟩],
  [.path ⟨16,3,0,[1, 3]⟩, .path ⟨3,4,4,[]⟩, .path ⟨4,7,5,[7]⟩, .path ⟨7,8,8,[]⟩, .path ⟨8,11,9,[11]⟩, .path ⟨11,12,12,[]⟩, .path ⟨12,15,13,[15]⟩, .path ⟨15,16,16,[]⟩]]

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSourcesData
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSourcesCheck

open Posterior.PathCycle
open DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSourcesData

theorem checked0 : cycles0.all certified=true := by native_decide

theorem checked1 : cycles1.all certified=true := by native_decide

theorem checked2 : cycles2.all certified=true := by native_decide

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSourcesCheck
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSources

open DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSourcesData DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSourcesCheck

def cycles : Array DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.E := (DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.packets cycles0 checked0 ++ DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.packets cycles1 checked1 ++ DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced.packets cycles2 checked2).toArray

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.BalancedSources
end
