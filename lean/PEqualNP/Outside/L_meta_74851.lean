import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74851

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 9]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [6, 14]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [11, 2]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [5, 19]⟩, ⟨GateOp.and, [20, 17]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [1, 21]⟩, ⟨GateOp.and, [16, 24]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [15, 25]⟩, ⟨GateOp.or, [26, 27]⟩], 28⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106211 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74851

theorem PEqualNP.Outside.L_meta_74851 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106211 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74851.witness, PEqualNP.Outside.L_meta_74851.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74851.witness_represents⟩
