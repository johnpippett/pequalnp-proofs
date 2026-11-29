import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73453

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [8]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.and, [16, 10]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [21, 19]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690147 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73453

theorem PEqualNP.Outside.L_meta_73453 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690147 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73453.witness, PEqualNP.Outside.L_meta_73453.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73453.witness_represents⟩
