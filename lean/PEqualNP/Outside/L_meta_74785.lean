import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74785

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [5, 1]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.and, [1, 15]⟩, ⟨GateOp.and, [5, 2]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [11, 18]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [21, 19]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983886 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74785

theorem PEqualNP.Outside.L_meta_74785 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983886 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74785.witness, PEqualNP.Outside.L_meta_74785.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74785.witness_represents⟩
