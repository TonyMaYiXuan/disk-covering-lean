module

public import DiskCovering.N29.Lower.B17.Bridge.Blocks.Block000
public import DiskCovering.N29.Lower.B17.Bridge.Blocks.Block001
public import DiskCovering.N29.Lower.B17.Bridge.Blocks.Block005
public import DiskCovering.N29.Lower.B17.Bridge.Blocks.Block010

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Certified
open Blocks.Classification.SeventeenBridgeCorner.Dynamics.Certified (row000 row001 row002 row003 row004 row005 row006 row007 row008 row009 row010 row011 row012 row013 row014 row015 row016 row017 row018 row019 row020 row021 row022 row023 row024 row025 row026 row027 row028 row029 row030 row031 row032 row033 row034 row035 row036 row037 row038 row039 row040 row041 row042 row043 row044 row045 row046 row047 row048 row049 row050 row051 row052 row053 row054 row055 row056 row057 row058 row059 row060 row061 row062 row063 row064 row065 row066 row067 row068 row069 row070 row071 row072 row073 row074 row075 row076 row077 row078 row079 row080 row081 row082 row083 row084 row085 row086 row087 row088 row089 row090 row091 row092 row093 row094 row095 row096 row097 row098 row099)

private theorem all_rows (x : Cell) : row x=true := by
  fin_cases x
  · exact row000
  · exact row001
  · exact row002
  · exact row003
  · exact row004
  · exact row005
  · exact row006
  · exact row007
  · exact row008
  · exact row009
  · exact row010
  · exact row011
  · exact row012
  · exact row013
  · exact row014
  · exact row015
  · exact row016
  · exact row017
  · exact row018
  · exact row019
  · exact row020
  · exact row021
  · exact row022
  · exact row023
  · exact row024
  · exact row025
  · exact row026
  · exact row027
  · exact row028
  · exact row029
  · exact row030
  · exact row031
  · exact row032
  · exact row033
  · exact row034
  · exact row035
  · exact row036
  · exact row037
  · exact row038
  · exact row039
  · exact row040
  · exact row041
  · exact row042
  · exact row043
  · exact row044
  · exact row045
  · exact row046
  · exact row047
  · exact row048
  · exact row049
  · exact row050
  · exact row051
  · exact row052
  · exact row053
  · exact row054
  · exact row055
  · exact row056
  · exact row057
  · exact row058
  · exact row059
  · exact row060
  · exact row061
  · exact row062
  · exact row063
  · exact row064
  · exact row065
  · exact row066
  · exact row067
  · exact row068
  · exact row069
  · exact row070
  · exact row071
  · exact row072
  · exact row073
  · exact row074
  · exact row075
  · exact row076
  · exact row077
  · exact row078
  · exact row079
  · exact row080
  · exact row081
  · exact row082
  · exact row083
  · exact row084
  · exact row085
  · exact row086
  · exact row087
  · exact row088
  · exact row089
  · exact row090
  · exact row091
  · exact row092
  · exact row093
  · exact row094
  · exact row095
  · exact row096
  · exact row097
  · exact row098
  · exact row099

theorem all_entries (three : Bool) : DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.allEntries (witness three) (span three) depth=true := by
  apply (DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.allEntries_spec _ _ _).mpr
  intro x y
  let pair {i j : Cell} (h : j≤ i) :=
    Bool.and_eq_true_iff.mp (((row_spec i).mp (all_rows i)) j h)
  by_cases h : y≤x
  · obtain ⟨steps, jump⟩ := pair h
    exact ⟨fun b => ⟨ordinary_swap b x y, by
        simpa only [DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.orderedEntry, ite_eq_left h, witness] using (of_decide_eq_true steps) b⟩,
      by simpa only [DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.orderedEntry, ite_eq_left h, witness] using (of_decide_eq_true jump) three⟩
  · obtain ⟨steps, jump⟩ := pair (le_of_not_ge h)
    refine ⟨fun b => ⟨ordinary_swap b x y, ?_⟩, ?_⟩
    · change DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.orderedEntry _ false x y (ordinary b x y) depth=true
      rw [DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.orderedEntry, ite_eq_right h, ordinary_swap b x y]
      exact (of_decide_eq_true steps) b
    · change DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.orderedEntry _ true x y (virtualFee three x y) depth=true
      rw [DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.orderedEntry, ite_eq_right h, virtual_swap three x y]
      exact (of_decide_eq_true jump) three

theorem six_witnesses (t : Fin 6) (lo : 2≤t.val) (hi : t.val≤3) (e : Fin 3) :
    ∃ A : Tables, ∃ f : ℕ, DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells.gate A t e f=true := by
  have h : t=span false ∨ t=span true := by
    change t=(2:Fin 6) ∨ t=(3:Fin 6)
    rcases (show t.val=2 ∨ t.val=3 by omega) with h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases h with rfl|rfl
  · exact ⟨witness false,depth,Bool.and_eq_true_iff.mpr ⟨dynamic false e,all_entries false⟩⟩
  · exact ⟨witness true,depth,Bool.and_eq_true_iff.mpr ⟨dynamic true e,all_entries true⟩⟩

end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Certified
