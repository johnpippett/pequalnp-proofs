import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74722

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [15, 9]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.not, [22]⟩, ⟨GateOp.or, [16, 10]⟩, ⟨GateOp.and, [19, 20]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958447 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74722

theorem PEqualNP.Outside.L_meta_74722 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958447 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74722.witness, PEqualNP.Outside.L_meta_74722.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74722.witness_represents⟩
