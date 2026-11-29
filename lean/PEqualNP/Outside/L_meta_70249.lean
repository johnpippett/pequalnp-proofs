import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70249

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836647 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70249

theorem PEqualNP.Outside.L_meta_70249 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836647 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70249.witness, PEqualNP.Outside.L_meta_70249.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70249.witness_represents⟩
