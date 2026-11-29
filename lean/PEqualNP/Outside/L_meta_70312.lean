import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70312

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 8]⟩, ⟨GateOp.and, [10, 5]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.and, [6, 6]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.and, [21, 22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999298 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70312

theorem PEqualNP.Outside.L_meta_70312 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999298 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70312.witness, PEqualNP.Outside.L_meta_70312.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70312.witness_represents⟩
