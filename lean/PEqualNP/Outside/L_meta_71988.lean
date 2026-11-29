import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71988

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.and, [19, 14]⟩, ⟨GateOp.or, [21, 18]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563471 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71988

theorem PEqualNP.Outside.L_meta_71988 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563471 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71988.witness, PEqualNP.Outside.L_meta_71988.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71988.witness_represents⟩
