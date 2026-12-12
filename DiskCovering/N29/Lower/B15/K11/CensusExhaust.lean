module

public import DiskCovering.N29.Lower.B15.K11.CensusLookup

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus

instance requiredDecidable (s : Complex) : Decidable (required s) := by
  unfold required Flag
  letI : Decidable (∀ e ∈ Catalog.skeleton s, atEdge s e = quota e) :=
    @Finset.decidableDforallFinset Face (Catalog.skeleton s)
      (fun e _ => atEdge s e = quota e) (fun _ _ => inferInstance)
  infer_instance
def search (s : Complex) (remaining : ℕ) : Bool :=
  match remaining with
  | 0 => !decide (required s) || located s
  | n+1=> !fits s || (branches s).all (fun f=>search (insert f s) n)

theorem search_sound {s g : Complex} (good : required g) (sub : s⊆g) (remaining : ℕ)
    (size : s.card+remaining=g.card) (run : search s remaining=true) : Matches g := by
  induction remaining generalizing s with
  | zero =>
    have same : s=g := Finset.eq_of_subset_of_card_le sub (by omega)
    subst g
    exact located_sound (by simpa [search,good] using run)
  | succ n ih =>
    have all : (branches s).all (fun f=>search (insert f s) n)=true := by simpa [search,always_fits good sub] using run
    obtain ⟨t,hit,m⟩:=has_branch good sub (by omega)
    obtain ⟨gm,sm⟩:=Finset.mem_sdiff.mp m
    exact ih (Finset.insert_subset_iff.mpr ⟨gm,sub⟩) (by rw [Finset.card_insert_of_notMem sm];omega)
      (List.all_eq_true.mp all t hit)

theorem all_original {g : Complex} (good : required g) (done : search ∅ 15=true) : Matches g :=
  search_sound good (Finset.empty_subset _) 15 (by simp [good.1]) done

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
