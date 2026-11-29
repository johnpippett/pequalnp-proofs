import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71808

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [5, 2]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.or, [22, 13]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495822 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71808

theorem PEqualNP.Outside.L_meta_71808 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495822 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71808.witness, PEqualNP.Outside.L_meta_71808.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71808.witness_represents⟩
