import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74734

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [12, 4]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [4, 18]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.and, [16, 22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983651 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74734

theorem PEqualNP.Outside.L_meta_74734 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983651 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74734.witness, PEqualNP.Outside.L_meta_74734.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74734.witness_represents⟩
