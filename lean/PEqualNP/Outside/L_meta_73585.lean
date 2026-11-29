import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73585

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.and, [9, 15]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [14, 14]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.not, [21]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.or, [6, 25]⟩, ⟨GateOp.or, [27, 17]⟩, ⟨GateOp.and, [28, 24]⟩], 29⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755661 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73585

theorem PEqualNP.Outside.L_meta_73585 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755661 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73585.witness, PEqualNP.Outside.L_meta_73585.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73585.witness_represents⟩
