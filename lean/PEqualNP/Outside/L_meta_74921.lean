import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74921

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 6]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [18, 10]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.and, [21, 4]⟩, ⟨GateOp.or, [23, 19]⟩, ⟨GateOp.or, [24, 15]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081061 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74921

theorem PEqualNP.Outside.L_meta_74921 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081061 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74921.witness, PEqualNP.Outside.L_meta_74921.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74921.witness_represents⟩
