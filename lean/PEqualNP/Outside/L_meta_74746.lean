import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74746

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [13, 5]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [12, 2]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.and, [25, 16]⟩], 27⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983747 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74746

theorem PEqualNP.Outside.L_meta_74746 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983747 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74746.witness, PEqualNP.Outside.L_meta_74746.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74746.witness_represents⟩
