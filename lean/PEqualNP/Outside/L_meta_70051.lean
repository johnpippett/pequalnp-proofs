import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70051

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.and, [18, 16]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706721 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70051

theorem PEqualNP.Outside.L_meta_70051 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706721 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70051.witness, PEqualNP.Outside.L_meta_70051.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70051.witness_represents⟩
