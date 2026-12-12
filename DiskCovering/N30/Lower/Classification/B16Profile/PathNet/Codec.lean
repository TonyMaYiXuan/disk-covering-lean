module

public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Separation

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
open scoped BigOperators

def mode (k : ℕ) : Fin 3 := ⟨(k/59049)%3,Nat.mod_lt _ (by decide)⟩
def word (k : ℕ) (i : Fin 10) : Fin 3 := ⟨(k/3^i.val)%3,Nat.mod_lt _ (by decide)⟩
def source (k : ℕ) : Network := edge (mode k) (word k)
def key (s : Fin 3) (t : Word) := s.val*59049+∑ i,(t i).val*3^i.val

theorem decode (s : Fin 3) (t : Word) : key s t<177147 ∧ mode (key s t)=s ∧ word (key s t)=t := by
  have h (i : Fin 10) := (t i).isLt
  have b0:=h 0; have b1:=h 1; have b2:=h 2; have b3:=h 3; have b4:=h 4
  have b5:=h 5; have b6:=h 6; have b7:=h 7; have b8:=h 8; have b9:=h 9
  have bs:=s.isLt
  constructor
  · norm_num [key,Fin.sum_univ_succ]; omega
  constructor
  · apply Fin.ext
    norm_num [mode,key,Fin.sum_univ_succ]; omega
  · funext i; apply Fin.ext; fin_cases i <;> norm_num [word,key,Fin.sum_univ_succ] <;> omega

structure Record where
  k : ℕ
  data : Packet
def acceptRecord (r : Record) := decide (Accept (source r.k) r.data)
abbrev SourceBlock := {rs : List Record // rs.all acceptRecord=true}


end DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
