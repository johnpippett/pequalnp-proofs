import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73441

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.and, [12, 7]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [7, 15]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [14, 20]⟩, ⟨GateOp.or, [18, 23]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [24, 21]⟩, ⟨GateOp.not, [26]⟩], 27⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690026 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73441

theorem PEqualNP.Outside.L_meta_73441 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690026 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73441.witness, PEqualNP.Outside.L_meta_73441.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73441.witness_represents⟩
