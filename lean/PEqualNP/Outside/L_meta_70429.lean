import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70429

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.and, [18, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029890 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70429

theorem PEqualNP.Outside.L_meta_70429 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029890 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70429.witness, PEqualNP.Outside.L_meta_70429.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70429.witness_represents⟩
