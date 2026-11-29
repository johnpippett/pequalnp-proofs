import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74917

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.and, [1, 15]⟩, ⟨GateOp.and, [17, 12]⟩, ⟨GateOp.or, [13, 20]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [21, 14]⟩, ⟨GateOp.not, [23]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081057 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74917

theorem PEqualNP.Outside.L_meta_74917 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081057 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74917.witness, PEqualNP.Outside.L_meta_74917.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74917.witness_represents⟩
