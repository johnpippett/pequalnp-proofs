import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70471

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [17, 22]⟩, ⟨GateOp.or, [23, 20]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065765 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70471

theorem PEqualNP.Outside.L_meta_70471 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065765 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70471.witness, PEqualNP.Outside.L_meta_70471.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70471.witness_represents⟩
