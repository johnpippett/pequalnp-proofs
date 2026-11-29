import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71674

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430311 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71674

theorem PEqualNP.Outside.L_meta_71674 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430311 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71674.witness, PEqualNP.Outside.L_meta_71674.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71674.witness_represents⟩
