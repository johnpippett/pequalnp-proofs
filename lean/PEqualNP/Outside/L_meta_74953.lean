import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74953

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [9, 0]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.and, [14, 9]⟩, ⟨GateOp.and, [13, 7]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [17, 6]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.and, [11, 20]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.not, [26]⟩], 27⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30268911 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74953

theorem PEqualNP.Outside.L_meta_74953 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30268911 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74953.witness, PEqualNP.Outside.L_meta_74953.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74953.witness_represents⟩
