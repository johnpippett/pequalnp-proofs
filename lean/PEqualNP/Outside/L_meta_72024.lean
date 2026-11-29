import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72024

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [5, 2]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [18, 7]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [13, 19]⟩, ⟨GateOp.and, [17, 12]⟩, ⟨GateOp.or, [22, 21]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21579279 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72024

theorem PEqualNP.Outside.L_meta_72024 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21579279 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72024.witness, PEqualNP.Outside.L_meta_72024.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72024.witness_represents⟩
