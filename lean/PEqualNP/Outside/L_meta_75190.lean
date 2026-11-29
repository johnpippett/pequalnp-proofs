import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75190

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [12, 0]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [18, 21]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33142055 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75190

theorem PEqualNP.Outside.L_meta_75190 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33142055 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75190.witness, PEqualNP.Outside.L_meta_75190.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75190.witness_represents⟩
