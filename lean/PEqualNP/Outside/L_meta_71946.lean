import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71946

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [7, 5]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.and, [6, 14]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.not, [21]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [23, 22]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561324 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71946

theorem PEqualNP.Outside.L_meta_71946 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561324 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71946.witness, PEqualNP.Outside.L_meta_71946.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71946.witness_represents⟩
