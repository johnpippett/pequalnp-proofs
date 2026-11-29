import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75070

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [10, 7]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.and, [12, 8]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [4, 17]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.or, [20, 5]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32943331 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75070

theorem PEqualNP.Outside.L_meta_75070 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32943331 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75070.witness, PEqualNP.Outside.L_meta_75070.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75070.witness_represents⟩
