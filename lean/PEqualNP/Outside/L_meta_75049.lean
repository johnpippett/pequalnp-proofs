import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75049

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [11, 3]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [17, 4]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [19, 20]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873635 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75049

theorem PEqualNP.Outside.L_meta_75049 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873635 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75049.witness, PEqualNP.Outside.L_meta_75049.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75049.witness_represents⟩
