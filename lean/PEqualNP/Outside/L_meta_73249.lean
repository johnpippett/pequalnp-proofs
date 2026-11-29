import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73249

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [11, 1]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.and, [20, 16]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [22, 23]⟩, ⟨GateOp.and, [2, 17]⟩, ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.not, [26]⟩], 27⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621417 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73249

theorem PEqualNP.Outside.L_meta_73249 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621417 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73249.witness, PEqualNP.Outside.L_meta_73249.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73249.witness_represents⟩
