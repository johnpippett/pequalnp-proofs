import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74779

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.and, [7, 7]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [12, 12]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.or, [10, 16]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.or, [18, 3]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [11, 22]⟩, ⟨GateOp.or, [19, 23]⟩, ⟨GateOp.not, [24]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983881 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74779

theorem PEqualNP.Outside.L_meta_74779 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983881 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74779.witness, PEqualNP.Outside.L_meta_74779.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74779.witness_represents⟩
