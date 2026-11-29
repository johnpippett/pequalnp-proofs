import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70489

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.and, [17, 15]⟩, ⟨GateOp.and, [12, 12]⟩, ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.and, [11, 21]⟩, ⟨GateOp.or, [22, 23]⟩, ⟨GateOp.or, [13, 24]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096453 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70489

theorem PEqualNP.Outside.L_meta_70489 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096453 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70489.witness, PEqualNP.Outside.L_meta_70489.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70489.witness_represents⟩
