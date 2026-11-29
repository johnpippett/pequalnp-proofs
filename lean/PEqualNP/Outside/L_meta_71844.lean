import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71844

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.and, [4, 11]⟩, ⟨GateOp.and, [19, 10]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [19, 20]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497902 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71844

theorem PEqualNP.Outside.L_meta_71844 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497902 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71844.witness, PEqualNP.Outside.L_meta_71844.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71844.witness_represents⟩
