import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70018

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [2, 2]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [10, 7]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.and, [12, 5]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673826 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70018

theorem PEqualNP.Outside.L_meta_70018 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673826 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70018.witness, PEqualNP.Outside.L_meta_70018.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70018.witness_represents⟩
