import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73807

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [12, 18]⟩, ⟨GateOp.or, [9, 19]⟩, ⟨GateOp.or, [20, 15]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.and, [11, 3]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.not, [24]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [25, 22]⟩], 27⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922575 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73807

theorem PEqualNP.Outside.L_meta_73807 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922575 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73807.witness, PEqualNP.Outside.L_meta_73807.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73807.witness_represents⟩
