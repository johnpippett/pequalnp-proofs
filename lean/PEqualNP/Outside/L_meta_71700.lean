import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71700

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [10, 7]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [18, 2]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.and, [20, 19]⟩, ⟨GateOp.or, [15, 22]⟩, ⟨GateOp.or, [23, 21]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494629 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71700

theorem PEqualNP.Outside.L_meta_71700 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494629 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71700.witness, PEqualNP.Outside.L_meta_71700.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71700.witness_represents⟩
