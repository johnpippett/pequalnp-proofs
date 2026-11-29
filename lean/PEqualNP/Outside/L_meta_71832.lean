import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71832

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [19, 17]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497870 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71832

theorem PEqualNP.Outside.L_meta_71832 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497870 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71832.witness, PEqualNP.Outside.L_meta_71832.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71832.witness_represents⟩
