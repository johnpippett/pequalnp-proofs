import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74818

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [9, 1]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.and, [3, 1]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [2, 18]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [7, 20]⟩, ⟨GateOp.or, [21, 6]⟩, ⟨GateOp.and, [16, 22]⟩, ⟨GateOp.or, [23, 0]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.and, [24, 5]⟩, ⟨GateOp.or, [19, 23]⟩, ⟨GateOp.or, [27, 17]⟩, ⟨GateOp.not, [28]⟩], 29⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26988014 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74818

theorem PEqualNP.Outside.L_meta_74818 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26988014 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74818.witness, PEqualNP.Outside.L_meta_74818.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74818.witness_represents⟩
