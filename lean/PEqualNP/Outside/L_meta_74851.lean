import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74851

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [9]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [13, 5]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [10, 1]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.not, [21]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [15, 22]⟩, ⟨GateOp.not, [23]⟩, ⟨GateOp.or, [3, 24]⟩, ⟨GateOp.and, [25, 26]⟩, ⟨GateOp.not, [27]⟩], 28⟩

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
