import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71776

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [9, 14]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495719 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71776

theorem PEqualNP.Outside.L_meta_71776 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495719 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71776.witness, PEqualNP.Outside.L_meta_71776.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71776.witness_represents⟩
