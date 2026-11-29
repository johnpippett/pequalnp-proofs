import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73405

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [0, 0]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [16, 12]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.or, [17, 21]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.or, [19, 23]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [24, 22]⟩], 26⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689987 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73405

theorem PEqualNP.Outside.L_meta_73405 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689987 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73405.witness, PEqualNP.Outside.L_meta_73405.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73405.witness_represents⟩
